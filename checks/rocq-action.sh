#!/usr/bin/env bash
# Construct and check exactly the pinned paper comparison inside one Bazel action.
set -euo pipefail
export LC_ALL=C
root=$PWD
receipt=$1
export_file=$2
paper=$3
tools=$4
lean=$5
export PATH="$tools/bin"
receipt=$(realpath -m "$receipt")
input=$(mktemp -d)
trap 'rm -rf "$input"' EXIT
mkdir -p "$input/upstream" "$receipt"
"$lean" --version > "$input/version"
grep -Fq 'version 4.36.0,' "$input/version"
cp "$export_file" "$input/Lean4.out"
cp "$root/upstream/$paper/"*.v "$input/upstream/"
cp "$root/checks/$paper/"{*.v,export,compile.sh} "$root/checks/verify.sh" "$input/"
(
  cd "$input"
  # Importer 0.0.1 registers these primitives under the Lean 3 names.
  sed -e 's/ #NS 0 Quot$/ #NS 0 quot/' -e 's/ #NS 0 Eq$/ #NS 0 eq/' Lean4.out > Port.out
  test -s Port.out
  source "$root/checks/$paper/inventory.sh"
  sha256sum Lean4.out Port.out > SHA256SUMS
)
cp -r --no-preserve=mode "$input"/. "$receipt/"
(
  cd "$receipt"
  bash "$input/verify.sh" "$input" > rocq.log 2>&1 || {
    tail -60 rocq.log >&2
    exit 1
  }
  tail -1 rocq.log
)
