#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
entry=$PWD
python3 -B potentials.py
python3 -B certificate_data.py
boundary_rows=$(mktemp)
trap 'rm -f -- "$boundary_rows"' EXIT
python3 -B layers.py --boundaries > "$boundary_rows"
node replay.js "$boundary_rows"
python3 -B layers.py

cd "$entry/../../lean"
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]]; then
  lake exe cache get
fi
python3 - <<'PY'
import json, subprocess
from pathlib import Path
for package in json.loads(Path('lake-manifest.json').read_text())['packages']:
    location = Path('.lake/packages') / package['name']
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=location, text=True).strip()
    if revision != package['rev']:
        raise SystemExit(f"Dependency revision mismatch in {location}")
PY
export LEAN_NUM_THREADS=1
lake build +Conjectures.GridBroadcasting
audit=$(lake env lean --stdin <<'LEAN'
import Conjectures.GridBroadcasting
example : GridBroadcasting.Conjecture := GridBroadcasting.conjecture_true
example : GridBroadcasting.ConjectureAnyBoundary := GridBroadcasting.conjecture_any_boundary
example (f : Bool → Bool) (p : ℝ) (hp : 0 < p) (hq : p < 1/2) (g : GridBroadcasting.Gate) :
    Filter.Tendsto ((GridBroadcasting.Ends.mk f f).tv p g) Filter.atTop (nhds 0) :=
  GridBroadcasting.conjecture_any_boundary ⟨f, f⟩ p hp hq g
#print axioms GridBroadcasting.identityBoundary_iff
example : GridBroadcasting.NandConjecture := GridBroadcasting.nand_conjecture
#print axioms GridBroadcasting.conjecture_true
#print axioms GridBroadcasting.nand_conjecture
#print axioms GridBroadcasting.conjecture_any_boundary
LEAN
)
printf '%s\n' "$audit"
python3 - "$audit" <<'PY'
import re, sys
expected = {'GridBroadcasting.conjecture_true', 'GridBroadcasting.nand_conjecture',
            'GridBroadcasting.conjecture_any_boundary', 'GridBroadcasting.identityBoundary_iff'}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", sys.argv[1])
if {name for name, _ in reports} != expected or any(
    set(map(str.strip, axioms.split(','))) - allowed for _, axioms in reports
):
    raise SystemExit('Unexpected axiom audit')
PY
lake env leanchecker -v Conjectures.GridBroadcasting
echo 'Whole-layer total variation tends to 0 for all 16 interior gates, all 16 ordered boundary-rule pairs and every 0 < δ < 1/2.'
echo 'The optimal decoding error tends to 1/2.'
