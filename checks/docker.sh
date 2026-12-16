# The flake supplies the immutable input, the Docker archive and its Nix-derived tag.
set -euo pipefail
engine=(docker)
if [[ ${USE_SUDO:-0} == 1 ]]; then engine=(sudo -n docker); fi
opts=()
if [[ -n ${CGROUP_PARENT:-} ]]; then opts+=(--cgroup-parent "$CGROUP_PARENT"); fi
work=$(mktemp -d)
echo "Receipt $work"
cp -r "$input"/. "$work/"
"${engine[@]}" load -i "$archive"
image=$("${engine[@]}" image inspect "$tag" --format '{{.Id}}')
printf '%s\n' "$archive" "$image" "$input" | tee "$work/provenance"
"${engine[@]}" run --rm --pull never --cpus 2 --memory 3g --memory-swap 3g \
  --pids-limit 128 --cap-drop ALL --network none "${opts[@]}" \
  -v "$input:/input:ro" "$image" bash /input/verify.sh /input \
  > "$work/rocq.log" 2>&1 || { tail -60 "$work/rocq.log" >&2; exit 1; }
tail -1 "$work/rocq.log"
