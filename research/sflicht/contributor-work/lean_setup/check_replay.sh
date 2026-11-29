#!/usr/bin/env bash
# Check an extracted declaration replay and audit the printed theorem(s).
set -euo pipefail
if (( $# < 2 )); then
  echo 'usage: check_replay.sh FORMAL_CONJECTURES_CHECKOUT REPLAY_FILE...' >&2
  exit 2
fi
fc=$(realpath "$1")
shift
for item in "$@"; do
  replay=$(realpath "$item")
  imports=$(awk '/^import Mathlib([.]|$)/ {print $2}' "$replay" | sort -u)
  if [[ -z "$imports" ]] || ! grep -q '^#print axioms ' "$replay"; then
    echo "Expected Mathlib imports and an explicit axiom audit in $replay" >&2
    exit 2
  fi
  mapfile -t targets <<< "$imports"
  (cd "$fc" && lake build "${targets[@]}")
  log=$(mktemp)
  if (cd "$fc" && lake env lean "$replay") >"$log" 2>&1; then
    cat "$log"
  else
    cat "$log" >&2
    rm -f "$log"
    exit 1
  fi
  python3 - "$replay" "$log" <<'PY'
import re
import sys
from pathlib import Path
source = Path(sys.argv[1]).read_text()
output = Path(sys.argv[2]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in re.findall(r"^#print axioms (\S+)", source, flags=re.M):
    suffix = r"(?:[^']*\.)?" if "." not in name else ""
    target = "'" + suffix + re.escape(name) + "'"
    if re.search(target + r" does not depend on any axioms", output):
        continue
    found = re.search(target + r" depends on axioms:\s*\[([^\]]*)\]", output)
    if not found:
        raise SystemExit(f"Missing axiom report for {name}")
    bad = {a.strip() for a in found.group(1).split(",") if a.strip()} - allowed
    if bad:
        raise SystemExit(f"{name} used unapproved axioms: {sorted(bad)}")
PY
  rm -f "$log"
done
