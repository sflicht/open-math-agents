#!/usr/bin/env bash
# Run from any directory with Lake and the project's pinned Mathlib available.
set -euo pipefail
if (( $# < 3 )); then
  echo 'usage: check_official.sh REPO FORMAL_CONJECTURES_CHECKOUT REPO_RELATIVE_LEAN_FILE...' >&2
  exit 2
fi
repo=$(realpath "$1")
export OMA_FC
OMA_FC=$(realpath "$2")
shift 2
cd "$repo"
pin=$(python3 -c 'import json; print(json.load(open("data/catalog.json"))["meta"]["upstreamCommit"])')
actual=$(git -C "$OMA_FC" rev-parse HEAD)
[[ "$actual" == "$pin" ]] || { echo "Wrong formal-conjectures revision: expected $pin, got $actual" >&2; exit 2; }
for candidate in "$@"; do
  case "$candidate" in
    proofs/*.lean|reductions/*.lean) ;;
    *) echo "Expected a checkout-relative proof or reduction file: $candidate" >&2; exit 2 ;;
  esac
  [[ -f "$candidate" ]] || { echo "Missing $candidate" >&2; exit 2; }
  bash tools/check.sh "$candidate"
done
