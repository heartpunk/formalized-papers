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
    --remote_upload_local_results=false
    --remote_cache_compression --experimental_remote_cache_chunking
    --noslim_profile --experimental_profile_include_target_label
    --experimental_profile_include_primary_output )
else
  build+=( --spawn_strategy=local --shell_executable="$(command -v bash)" )
fi

# Keep diagnostics outside the checkout. Never publish raw gRPC logs.
# Compact execution logs go only to the private BuildBuddy BES; CI removes
# its local copies on exit. Local diagnosis is kept for seven days.
run_bazel() (
  command=$1
  shift
  diagnostics=()
  if [[ "$mode" == worker ]]; then
    umask 077
    if [[ "${CI:-}" == true ]]; then
      logs=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/paper-bazel-logs.XXXXXXXX")
      trap 'rm -f "$logs/bazel-remote-grpc.log" "$logs/execution_log.binpb.zst" "$logs/worker-smoke.json"; rmdir "$logs"' EXIT
    else
      log_root="${XDG_CACHE_HOME:-$HOME/.cache}/formalized-papers/remote-diagnostics"
      install -d -m 700 "$log_root"
      find "$log_root" -mindepth 2 -maxdepth 2 -path "$log_root/invocation.*/*" -type f -mtime +7 \
        \( -name bazel-remote-grpc.log -o -name execution_log.binpb.zst -o -name execution_log.json -o -name worker-smoke.json \) -delete
      find "$log_root" -mindepth 1 -maxdepth 1 -type d -name 'invocation.*' -empty -delete
      logs=$(mktemp -d "$log_root/invocation.XXXXXXXX")
      echo "Private remote diagnostics: $logs"
    fi
    diagnostics+=( --remote_grpc_log="$logs/bazel-remote-grpc.log" )
    # Bazel 9.2 publishes compact execution logs to BEP; this is the
    # private BuildBuddy organization. JSON is mutually exclusive and
    # remains necessary for the smoke's actual execution verdict.
    # Developers can explicitly keep compact logs local by disabling BES.
    if [[ "${worker_smoke:-false}" == true ]]; then
      diagnostics+=( --execution_log_json_file="$logs/worker-smoke.json" )
    elif [[ "${LEAN_BAZEL_PRIVATE_LOGS:-false}" == true ]]; then
      [[ "${CI:-}" != true ]] || { echo "Compact logs are local-only"; exit 2; }
      diagnostics+=( --bes_backend= --bes_results_url=
        --experimental_build_event_upload_strategy=local
        --execution_log_compact_file="$logs/execution_log.binpb.zst" )
    else
      diagnostics+=( --execution_log_compact_file="$logs/execution_log.binpb.zst" )
    fi
  fi
  "${bazel[@]}" "$command" "${build[@]}" "${diagnostics[@]}" "$@"
  if [[ "${worker_smoke:-false}" == true ]]; then
    # SpawnExec.runner reports what actually happened, not its strategy.
    # Bazel emits successive JSON objects, rather than a JSON array.
    python3 - "$logs/worker-smoke.json" <<'CHECK'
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
  fi
)

case "${1:-}" in
  fast)
    run_bazel build //:proofs //:checks
    run_bazel test --test_strategy=standalone --strategy=TestRunner=local --test_output=errors --local_test_jobs="${BAZEL_JOBS:-2}" //:audit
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
        run_bazel build //:proofs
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
    worker_smoke=true run_bazel build --noremote_accept_cached //:King1976.Basic
    ;;
  paranoid)
    run_bazel build //:replay
    GITHUB_SHA="${GITHUB_SHA:-$(git -C "$root" rev-parse HEAD)}" TARGET="${TARGET:-.}" \
      python3 -I "$infra/ci/lean-paranoid/verdict.py" bazel bazel-bin
    ;;
  *) echo "Usage: $0 fast|paranoid|worker-smoke" >&2; exit 2 ;;
esac
