#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
python3 -B "$here/replay.py"
node "$here/independent.mjs"

# The module uses Lean's pinned standard library only. Build the identical
# sources as a standalone Lake library so a clean clone needs no mathlib cache.
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cp "$root/lean/lean-toolchain" "$scratch/lean-toolchain"
mkdir -p "$scratch/Conjectures"
cp -R "$root/lean/Conjectures/GrozSkyline" "$root/lean/Conjectures/GrozSkyline.lean" "$scratch/Conjectures/"
cat > "$scratch/lakefile.toml" <<'LAKE'
name = "skyline"
[[lean_lib]]
name = "Conjectures"
LAKE
cd "$scratch"
export LEAN_NUM_THREADS=1
lake build +Conjectures.GrozSkyline
cat > Check.lean <<'LEAN'
import Conjectures.GrozSkyline
example : SkylineAudit.NoiselessUpperBound := SkylineAudit.noiseless_upper_bound
#print axioms SkylineAudit.noiseless_upper_bound
LEAN
lake env lean Check.lean | tee axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
s=Path('axioms.txt').read_text()
m=re.search(r"'SkylineAudit\.noiseless_upper_bound' depends on axioms:\s*\[([^\]]*)\]",s)
if not m or set(m[1].split(', ')) - {'propext','Quot.sound','Classical.choice'}:
    raise SystemExit('Unexpected axiom report: '+s)
PY
if command -v leanchecker >/dev/null; then
  for unit in Foundations Cost Oracle Mask Schedule Charges Ranks Program Statement Proof; do
    lake env leanchecker "Conjectures.GrozSkyline.$unit"
  done
fi
echo 'Noiseless skyline: at most 64 n d (1 + floor(log2 h)) raw comparisons for h >= 1.'
