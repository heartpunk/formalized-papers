#!/usr/bin/env bash
# The Docker and sandboxed Nix checks run the same commands in a fresh directory.
set -euo pipefail
export LC_ALL=C
(cd "$1"; sha256sum --check SHA256SUMS)
cp -r --no-preserve=mode "$1"/{upstream,Port.out,*.v} .
rocq --version
rocq c Port.v 2>&1 | tee import.log
if grep -E '^(Skipped|Skipping|Error:)' import.log; then exit 1; fi
awk '/^line [0-9]+: / {print $3}' import.log > imported
readarray -t declarations < "$1/export"
for name in "${declarations[@]}"; do
  if ! grep -Fxq "$name" imported; then
    echo "Missing import $name" >&2
    exit 1
  fi
done
source "$1/compile.sh"
rocq c -Q upstream BigStepSymbEx Compare.v
rocq c -Q upstream BigStepSymbEx Auxiliary.v
rocq c -Q upstream BigStepSymbEx Audit.v 2>&1 | tee comparisons.log
if grep -E '^(.*\.)?(BAnd_assoc|Prg_assoc) :' comparisons.log; then exit 1; fi
awk '/^checked_/ {print $1}' comparisons.log | sort > audited
diff -u "$1/comparisons" audited
printf 'Verified %s requested imports.\n' "${#declarations[@]}"
