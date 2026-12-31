#!/usr/bin/env bash
# Prepare the pinned, reusable graph in a disposable workspace. No caller
# BUILD or repository rule is evaluated by the replay generator.
set -euo pipefail
if [[ "${GITHUB_ACTIONS:-}" == true ]]; then
  # Keep compiler and checker diagnostics out of the runner's command parser.
  resume_token=$(cat /proc/sys/kernel/random/uuid)
  printf '::stop-commands::%s\n' "$resume_token"
  trap 'printf "\n::%s::\n" "$resume_token"' EXIT
fi
root=$(cd "$(dirname "$0")/.." && pwd)
infra=$(realpath "${LEAN_BAZEL_PARANOID_ROOT:?Set to the pinned lean-bazel-paranoid checkout}")
mode=${LEAN_BAZEL_MODE:-sandbox}
task=${1:-}
case "$task" in
  ci|fast|lint|rocq|paranoid|worker-smoke) ;;
  *) echo "Usage: $0 ci|fast|lint|rocq|paranoid|worker-smoke" >&2; exit 2 ;;
esac
worker_prefix=""
patched=""
force=${VALIDATE_UNCACHED_REMOTE:-false}
if [[ "$mode" == worker ]]; then
  worker_prefix=${LEAN_WORKER_PREFIX:?Set the immutable worker image Lean prefix}
  if [[ "$task" == ci || "$task" == paranoid ]]; then
    patched=${PATCHED_NANODA:?Supply the verified portable patched Nanoda}
    test -x "$patched"
  fi
fi
prefix=${LEAN_PREFIX:-$(lean --print-prefix)}
test "$("$prefix/bin/lean" --githash)" = 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
test "$(cat "$root/lean-toolchain")" = leanprover/lean4:v4.36.0
export PATH="$prefix/bin:$PATH"
scratch=${LEAN_BAZEL_SCRATCH:-$(mktemp -d "${TMPDIR:-/tmp}/paper-bazel.XXXXXXXX")}
mkdir -p "$scratch"
scratch=$(realpath "$scratch")
test ! -e "$scratch/ws"
paper_tools=""
if [[ "$task" == ci || "$task" == fast || "$task" == lint ]]; then
  paper_tools="$scratch/dependencies"
  python3 -I "$root/checks/paper_graph.py" fetch "$root" "$paper_tools"
fi
python3 -I "$infra/ci/lean-paranoid/graph.py" "$root" formalized-papers-ci "" "$scratch/ws" "$prefix" "$mode" "$worker_prefix" "$patched" "$paper_tools"
cd "$scratch/ws"
bazel=( "${BAZEL:-bazel}" --batch --nosystem_rc --nohome_rc --noworkspace_rc --output_user_root="$scratch/output" )
build=( --incompatible_autoload_externally= --jobs="${BAZEL_JOBS:-2}" --keep_going
  --local_resources=cpu="${BAZEL_JOBS:-2}" )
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
    --jobs="${BAZEL_REMOTE_JOBS:-80}" --strategy=RunfilesTree=local --shell_executable=/bin/bash
    --strategy=PaperMetadata=local
    --strategy=RocqComparison=local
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
  diagnostics=()
  if [[ "$mode" == worker || "$task" == ci ]]; then
    umask 077
    if [[ "${CI:-}" == true ]]; then
      logs=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/paper-bazel-logs.XXXXXXXX")
      trap 'rm -f "$logs/bazel-remote-grpc.log" "$logs/execution_log.binpb.zst" "$logs/execution.json"; rmdir "$logs"' EXIT
    else
      log_root="${XDG_CACHE_HOME:-$HOME/.cache}/formalized-papers/remote-diagnostics"
      install -d -m 700 "$log_root"
      find "$log_root" -mindepth 2 -maxdepth 2 -path "$log_root/invocation.*/*" -type f -mtime +7 \
        \( -name bazel-remote-grpc.log -o -name execution_log.binpb.zst -o -name execution_log.json -o -name execution.json \) -delete
      find "$log_root" -mindepth 1 -maxdepth 1 -type d -name 'invocation.*' -empty -delete
      logs=$(mktemp -d "$log_root/invocation.XXXXXXXX")
      echo "Private remote diagnostics: $logs"
    fi
    if [[ "$mode" == worker ]]; then diagnostics+=( --remote_grpc_log="$logs/bazel-remote-grpc.log" ); fi
    # Developers can keep diagnostics local by disabling BES independently
    # of which execution log the selected verdict needs.
    if [[ "${LEAN_BAZEL_PRIVATE_LOGS:-false}" == true ]]; then
      [[ "${CI:-}" != true ]] || { echo "Private log mode is local-only"; exit 2; }
      diagnostics+=( --bes_backend= --bes_results_url=
        --experimental_build_event_upload_strategy=local )
    fi
    if [[ "$task" == ci || "$task" == paranoid || "$task" == worker-smoke ]]; then
      diagnostics+=( --execution_log_json_file="$logs/execution.json" )
    else
      diagnostics+=( --execution_log_compact_file="$logs/execution_log.binpb.zst" )
    fi
  fi
  status=0
  "${bazel[@]}" build "${build[@]}" "${diagnostics[@]}" "$@" || status=$?
  if [[ "$task" == ci || "$task" == paranoid ]]; then
    # Only proof dependencies feed replay. A failed independent linter must
    # neither cancel the checkers nor create a false negative for a valid replay.
    if [[ "$mode" == worker ]]; then
      python3 -I "$infra/ci/lean-paranoid/remote_verdict.py" "$logs/execution.json" "$patched" "$worker_prefix" "$force" replay
      if [[ "$force" == true ]]; then
        bash "$infra/ci/lean-paranoid/native-parity.sh" "$prefix" "$scratch"
      fi
    fi
    GITHUB_SHA="${GITHUB_SHA:-$(git -C "$root" rev-parse HEAD)}" TARGET=. \
      python3 -I "$infra/ci/lean-paranoid/verdict.py" bazel bazel-bin > "$scratch/receipt"
    cat "$scratch/receipt"
    if [[ -n "${GITHUB_OUTPUT:-}" ]]; then cat "$scratch/receipt" >> "$GITHUB_OUTPUT"; fi
  fi
  if (( status != 0 )); then exit "$status"; fi
  if [[ "$task" == ci ]]; then
    python3 -I "$infra/ci/lean-paranoid/remote_verdict.py" "$logs/execution.json" "$patched" "$worker_prefix" "$force" ci
  elif [[ "$task" == worker-smoke ]]; then
    # SpawnExec.runner reports what actually happened, not its strategy.
    # Bazel emits successive JSON objects, rather than a JSON array.
    python3 - "$logs/execution.json" <<'CHECK'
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

if [[ "$task" == ci || "$task" == fast || "$task" == lint ]]; then
  python3 -I "$root/checks/paper_graph.py" attach "$root" "$paper_tools"
fi
if [[ "$task" == ci || "$task" == rocq ]]; then
    # Nix provisions only the pinned third-party checker, utilities and
    # sources. The selected Lean export and all Rocq compilation below
    # are actual Bazel actions with declared inputs and outputs.
    tools=$(nix build --no-write-lock-file --no-link --print-out-paths "$root#rocq-tools")
    exporter=$(nix build --no-write-lock-file --no-link --print-out-paths "$root#lean-exporter-source")
    ictac=$(nix build --no-write-lock-file --no-link --print-out-paths "$root#ictac-upstream-source")
    tcs=$(nix build --no-write-lock-file --no-link --print-out-paths "$root#tcs-upstream-source")
    for dependency in "$tools" "$exporter" "$ictac" "$tcs"; do
      [[ "$dependency" =~ ^/nix/store/[a-z0-9]{32}-[^/]+$ ]]
      test -d "$dependency"
    done
    # Fail closed if a comparison source was added without a matching
    # compilation plan in verify.sh/compile.sh.
    diff -u <(printf '%s\n' checks/ICTAC/{Auxiliary,Compare,Compat,Port}.v checks/TCS/{Auxiliary,Compare,Port}.v) \
      <(git -C "$root" ls-files '*.v')
    mkdir -p checks/rocq-exporter checks/ICTAC checks/TCS upstream/ICTAC upstream/TCS
    cp "$exporter/"{Main,Export}.lean checks/rocq-exporter/
    cp "$ictac/"*.v upstream/ICTAC/
    cp "$tcs/"*.v upstream/TCS/
    for paper in ICTAC TCS; do
      cp "$root/checks/$paper/"{*.v,export,compile.sh,inventory.sh} "checks/$paper/"
    done
    cp "$root/checks/"{rocq.bzl,rocq-action.sh,verify.sh} checks/
    {
      printf '%s\n' 'load("//:checks/rocq.bzl", "rocq_comparison")'
      cat BUILD.bazel
    } > BUILD.rocq
    mv BUILD.rocq BUILD.bazel
    remote=False
    if [[ "$mode" == worker ]]; then remote=True; fi
    printf '%s\n' 'import Main' > run-export.lean
    cat >> BUILD.bazel <<TARGETS
lean_module(name="Export", module_name="Export", src="checks/rocq-exporter/Export.lean",
    package_name="lean4export", legacy=True, worker=$remote)
lean_module(name="Main", module_name="Main", src="checks/rocq-exporter/Main.lean",
    package_name="lean4export", legacy=True, worker=$remote, transitive_imports=True, deps=[":Export"])
TARGETS
    for paper in ICTAC TCS; do
      cat >> BUILD.bazel <<TARGETS
lean_check_action(
    name = "${paper}_selected_export",
    kind = "LeanSelectedExport",
    src = "run-export.lean",
    check_args = ["$paper"],
    declarations = "checks/$paper/export",
    deps = [":$paper", ":Main"],
)
rocq_comparison(
    name = "${paper}_comparison",
    paper = "$paper",
    export = ":${paper}_selected_export",
    sources = glob(["checks/$paper/*.v", "checks/$paper/*.sh", "checks/$paper/export"]),
    upstream = glob(["upstream/$paper/*.v"]),
    verify = "checks/verify.sh",
    script = "checks/rocq-action.sh",
    tools = "$tools",
    lean = "$prefix/bin/lean",
)
TARGETS
    done
    printf '%s\n' 'filegroup(name="rocq", srcs=[":ICTAC_comparison", ":TCS_comparison"])' >> BUILD.bazel
fi

# Exactly one invocation, one target configuration, even for uncached validation.
lint=( //:lint //:paper_lint //:metadata )
fast=( //:proofs //:checks //:reports //:axioms //:paper_audit "${lint[@]}" )
case "$task" in
  ci) targets=( "${fast[@]}" //:rocq //:replay ) ;;
  fast) targets=( "${fast[@]}" ) ;;
  lint) targets=( "${lint[@]}" ) ;;
  rocq) targets=( //:rocq ) ;;
  paranoid) targets=( //:replay ) ;;
  worker-smoke)
    [[ "$mode" == worker ]] || exit 2
    targets=( --noremote_accept_cached //:King1976.Basic )
    ;;
esac
if [[ "$force" == true ]]; then
  [[ "$mode" == worker && ( "$task" == ci || "$task" == paranoid ) ]] || exit 2
  targets+=( --noremote_accept_cached //:portable )
fi
run_bazel "${targets[@]}"
