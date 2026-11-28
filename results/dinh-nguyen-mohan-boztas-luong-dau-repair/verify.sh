#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../.." && pwd)
if [[ ${1:-} != --under-lock ]]; then
  exec "$here/locked.sh" bash "$here/verify.sh" --under-lock
fi
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
python3 -B "$here/reference.py"
node "$here/independent.mjs"
c++ -O2 -std=c++20 "$here/lowrate.cpp" -o "$scratch/lowrate"
"$scratch/lowrate"
python3 -B "$here/two_parity_five.py"
c++ -O2 -std=c++20 "$here/two_parity_exhaust.cpp" -o "$scratch/two_parity"
"$scratch/two_parity"

cd "$root/lean"
if [[ -n ${PROOFS_LEAN_PACKAGES:-} && ! -e .lake/packages ]]; then
  mkdir -p .lake
  ln -s -- "$(realpath -- "$PROOFS_LEAN_PACKAGES")" .lake/packages
fi
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]]; then
  lake exe cache get
fi
python3 - <<'PY'
import json
import subprocess
from pathlib import Path
for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    path = Path(".lake/packages") / package["name"]
    actual = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    if actual != package["rev"]:
        raise SystemExit(f"Revision mismatch for {path}: {actual}")
PY

parts=(Statement Extrema RowSums FieldFacts Lower SixLower CutSet Upper Sanity Examples Proof)
modules=()
for part in "${parts[@]}"; do modules+=("Conjectures.DinhRepair.$part"); done
modules+=(Conjectures.DinhRepair)
for mod in "${modules[@]}"; do
  lake -q build "+$mod"
done
cat > "$scratch/Axioms.lean" <<'LEAN'
import Conjectures.DinhRepair
example : ¬ DinhRepair.Conjecture := DinhRepair.conjecture_false
#print axioms DinhRepair.conjecture_false
#print axioms DinhRepair.six_optima
#print axioms DinhRepair.sixteen_optima
#print axioms DinhRepair.every_local_bit
#print axioms DinhRepair.degree_one_trace
#print axioms DinhRepair.valid_iff_downloads
#print axioms DinhRepair.TableII.tableII_reconstructed
LEAN
lake env lean "$scratch/Axioms.lean" | tee "$scratch/axioms"
python3 - "$scratch/axioms" <<'PY'
import re
import sys
from pathlib import Path
content = Path(sys.argv[1]).read_text()
found = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", content)
assert len(found) + content.count("does not depend on any axioms") == 7, content
for ax in found:
    assert set(a.strip() for a in ax.split(",")) <= {"propext","Classical.choice","Quot.sound"}, ax
PY
if command -v leanchecker >/dev/null; then
  # The umbrella contains only imports. A prefix query for its name would
  # also queue every individual module concurrently in leanchecker.
  for part in "${parts[@]}"; do
    lake env leanchecker -v "Conjectures.DinhRepair.$part"
  done
fi
echo 'Exact worst-erasure bandwidths (subfield, ISA-L)'
echo '(6,2)    11 bits, 10 bits'
echo '(16,2)   10 bits, 9 bits'
