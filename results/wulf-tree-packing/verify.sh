#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
cd "$here/../../lean"
deps=${PROOFS_LEAN_PACKAGES:-"$PWD/.lake/packages"}
if [[ ! -e "$deps/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean" ]]; then
  lake exe cache get
fi
python3 - "$deps" <<'PY'
import json, subprocess, sys
from pathlib import Path
for pkg in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    cwd = Path(sys.argv[1]) / pkg["name"]
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=cwd, text=True).strip() != pkg["rev"]:
        raise SystemExit(f"Dependency mismatch in {cwd}")
PY
python3 -B "$here/replay.py"
node "$here/independent.mjs"
lake build +Conjectures.WulfTreePacking
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cat >"$scratch/Audit.lean" <<'LEAN'
import Conjectures.WulfTreePacking
example : Wulf.BoundedGap := Wulf.bounded_gap
example : Wulf.SharpUpper := Wulf.sharp_upper
#print axioms Wulf.bounded_gap
#print axioms Wulf.sharp_upper
#print axioms Wulf.triangle_schedule
#print axioms Wulf.independent_arcs_proved
LEAN
lake env lean "$scratch/Audit.lean" | tee "$scratch/axioms"
python3 - "$scratch/axioms" <<'PYTHON'
import re, sys
from pathlib import Path
rows = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", Path(sys.argv[1]).read_text())
if len(rows) != 4 or any(set(map(str.strip, row.split(","))) -
                         {"propext", "Classical.choice", "Quot.sound"} for row in rows):
    raise SystemExit("Unexpected axiom audit")
PYTHON
if command -v leanchecker >/dev/null; then
  for module in Statement Circular Bridge Graphic Dual Push Orbit Proof Triangle Fan Shortened Direct; do
    lake env leanchecker "Conjectures.WulfTreePacking.$module"
  done
fi
echo "Wulf's integrality gap is bounded by 2."
