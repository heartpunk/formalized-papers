#!/usr/bin/env bash
# Arguments are the authors' repository and the lean4export repository.
set -euo pipefail
src=$(realpath "$1")
exporter=$(realpath "$2")
root=$(pwd)
work=$(mktemp -d)
echo "Receipt $work"
mkdir "$work/upstream"
chmod 755 "$work"
git -C "$src" archive 4d2136d9920bfe9f0a1a11bb9dd15b3efbb05136 | tar -C "$work/upstream" -xf -
git -C "$exporter" archive c9f8373f8a37a65c0ed9bfd20480a3d7481a163e Main.lean Export.lean | tar -C "$work" -xf -
lean --version | grep '4.36.0'
lake build ICTAC
export LEAN_PATH="$root/.lake/build/lib/lean:$work"
cd "$work"
lean -o Export.olean Export.lean
readarray -t declarations < "$root/checks/ICTAC/export"
lean --run Main.lean ICTAC -- "${declarations[@]}" > Lean4.out
# Importer v0.0.1 registers these two primitives under their Lean 3 names.
sed -e 's/ #NS 0 Quot$/ #NS 0 quot/' -e 's/ #NS 0 Eq$/ #NS 0 eq/' Lean4.out > Port.out
test -s Port.out
source "$root/checks/ICTAC/inventory.sh"
git hash-object Port.out
engine=(docker)
if [[ ${USE_SUDO:-0} == 1 ]]; then engine=(sudo -n docker); fi
image=$("${engine[@]}" image inspect lf-lean:papers-2c0d52e --format '{{.Id}}')
echo "$image"
opts=()
if [[ -n ${CGROUP_PARENT:-} ]]; then opts+=(--cgroup-parent "$CGROUP_PARENT"); fi
"${engine[@]}" run --rm --cpus 2 --memory 3g --memory-swap 3g --pids-limit 128 --cap-drop ALL --network none \
  "${opts[@]}" -v "$work:/input:ro" -v "$root/checks/ICTAC:/checks:ro" -w /tmp/test \
  "$image" bash -ec '
  set -o pipefail
  eval "$(opam env)"
  cp -r /input/upstream /input/Port.out /input/Audit.v /checks/*.v .
  rocq c Port.v
  for f in Expr Syntax Maps Limits BigStep; do rocq c -w -deprecated -Q upstream BigStepSymbEx upstream/$f.v; done
  rocq c Compat.v
  rocq c -w -deprecated -Q upstream BigStepSymbEx -require-import Compat upstream/SmallStep.v
  rocq c -w -deprecated -Q upstream BigStepSymbEx upstream/Correspondence.v
  rocq c -w -deprecated -Q upstream BigStepSymbEx upstream/Direct.v
  rocq c -w -deprecated -Q upstream BigStepSymbEx upstream/BigStepExamples.v
  rocq c -Q upstream BigStepSymbEx Compare.v
  rocq c -Q upstream BigStepSymbEx Auxiliary.v
  rocq c -Q upstream BigStepSymbEx Audit.v | tee /tmp/comparisons.log
  if grep -E "^(.*\.)?(BAnd_assoc|Prg_assoc) :" /tmp/comparisons.log; then exit 1; fi
  cat /sys/fs/cgroup/memory.events
  ' 2>&1 | tee rocq.log
if grep -E '^(Skipped|Skipping|Error:)' rocq.log; then exit 1; fi

# Require a reported import for each requested Lean declaration.
awk '/^line [0-9]+: / {print $3}' rocq.log > imported
for name in "${declarations[@]}"; do
  if ! grep -Fxq "$name" imported; then
    echo "Missing import $name" >&2
    exit 1
  fi
done
printf 'Verified %s requested imports.\n' "${#declarations[@]}"
