#!/usr/bin/env bash
# Prepare the pinned, reusable graph in a disposable workspace. No caller
# BUILD or repository rule is evaluated by the replay generator.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
infra=$(realpath "${LEAN_BAZEL_PARANOID_ROOT:?Set to the pinned lean-bazel-paranoid checkout}")
mode=${LEAN_BAZEL_MODE:-sandbox}
worker_prefix=""
if [[ "$mode" == worker ]]; then
  # Worker image and compiler prefix must be pinned together; audits use the
  # verified host toolchain. The worker has not been patched for paranoid replay.
  [[ "${1:-}" == fast || "${1:-}" == worker-smoke ]] || exit 2
  worker_prefix=${LEAN_WORKER_PREFIX:?Set the immutable worker image Lean prefix}
fi
prefix=${LEAN_PREFIX:-$(lean --print-prefix)}
test "$("$prefix/bin/lean" --githash)" = 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
test "$(cat "$root/lean-toolchain")" = leanprover/lean4:v4.36.0
export PATH="$prefix/bin:$PATH"
scratch=${LEAN_BAZEL_SCRATCH:-$(mktemp -d "${TMPDIR:-/tmp}/paper-bazel.XXXXXXXX")}
mkdir -p "$scratch"
scratch=$(realpath "$scratch")
test ! -e "$scratch/ws"
python3 -I "$infra/ci/lean-paranoid/graph.py" "$root" formalized-papers "" "$scratch/ws" "$prefix" "$mode" "$worker_prefix"
cd "$scratch/ws"
bazel=( "${BAZEL:-bazel}" --batch --nosystem_rc --nohome_rc --noworkspace_rc --output_user_root="$scratch/output" )
build=( --incompatible_autoload_externally= --jobs="${BAZEL_JOBS:-2}" )
if [[ "$mode" == worker ]]; then
  image=${IFRL_BUILDBUDDY_IMAGE:?An immutable worker image with the exact Lean prefix is required}
  [[ "$image" =~ @sha256:[0-9a-f]{64}$ ]]
  bazel+=( --bazelrc="$infra/bazel/buildbuddy.bazelrc" )
  # An explicit caller-provided rc may hold the remote header. Never read it
  # in this script, copy it into the workspace, or include it in action env.
  auth_rc=${BUILDBUDDY_RC:?Set the caller-provided BuildBuddy authorization rc}
  test -s "$auth_rc"
  bazel+=( --bazelrc="$auth_rc" )
  build+=( --config=buildbuddy --remote_default_exec_properties="container-image=docker://$image"
    --jobs="${BAZEL_REMOTE_JOBS:-80}" --strategy=RunfilesTree=local
    --remote_upload_local_results=false )
else
  build+=( --spawn_strategy=local --shell_executable="$(command -v bash)" )
fi
case "${1:-}" in
  fast)
    "${bazel[@]}" build "${build[@]}" //:proofs //:checks
    "${bazel[@]}" test "${build[@]}" --test_strategy=local --test_output=errors --local_test_jobs="${BAZEL_JOBS:-2}" //:audit
    # Standalone package configuration and linter settings are different from
    # the root package. Build each first-party paper in its own Bazel graph,
    # then invoke the pinned PaperLib tools on its actual artifacts.
    mkdir "$scratch/standalone" "$scratch/standalone-artifacts"
    while IFS= read -r -d '' manifest; do
      paper=${manifest%/*}
      ws="$scratch/standalone/$paper"
      mkdir -p "$(dirname "$ws")"
      python3 -I "$infra/ci/lean-paranoid/graph.py" "$root/$paper" formalized-paper "" "$ws" "$prefix" "$mode" "$worker_prefix"
      (
        cd "$ws"
        "${bazel[@]}" build "${build[@]}" //:proofs
      )
      python3 -I "$infra/ci/lean-paranoid/artifacts.py" "$ws" "$scratch/standalone-artifacts/$paper"
    done < <(git -C "$root" ls-files -z -- '*/formalization.yaml')
    cd "$root"
    lean --run checks/CI.lean paperlib-bazel "$scratch/standalone-artifacts"
    ;;
  worker-smoke)
    [[ "$mode" == worker ]] || exit 2
    # One real source target, with cache reads disabled, establishes that
    # the remote executor can invoke the exact pinned toolchain.
    "${bazel[@]}" build "${build[@]}" --noremote_accept_cached \
      --execution_log_json_file="$scratch/worker-smoke.json" //:King1976.Basic
    # SpawnExec.runner reports what actually happened, not its strategy.
    # Bazel emits successive JSON objects, rather than a JSON array.
    python3 - "$scratch/worker-smoke.json" <<'CHECK'
import json
import pathlib
import sys

data = pathlib.Path(sys.argv[1]).read_text()
decoder = json.JSONDecoder()
records = []
while data.strip():
    record, length = decoder.raw_decode(data.lstrip())
    records.append(record)
    data = data.lstrip()[length:]
spawns = [record for record in records if record.get("mnemonic") == "LeanModule"]
if len(spawns) != 1 or any(
    record.get("runner") != "remote" or record.get("cacheHit", False)
    or record.get("exitCode", 0) or record.get("status", "")
    for record in spawns
):
    raise SystemExit("Expected one successful uncached remote LeanModule action")
print("Verified one uncached remote LeanModule action")
CHECK
    ;;
  paranoid)
    "${bazel[@]}" build "${build[@]}" //:replay
    GITHUB_SHA="${GITHUB_SHA:-$(git -C "$root" rev-parse HEAD)}" TARGET="${TARGET:-.}" \
      python3 -I "$infra/ci/lean-paranoid/verdict.py" bazel bazel-bin
    ;;
  *) echo "Usage: $0 fast|paranoid|worker-smoke" >&2; exit 2 ;;
esac
