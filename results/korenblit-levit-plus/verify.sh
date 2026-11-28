#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(cd -- "$here/../.." && pwd)
python3 -B "$here/replay.py"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$root/lean"
if [[ -n ${PROOFS_LEAN_PACKAGES:-} && ! -e .lake/packages ]]; then
  mkdir -p .lake
  ln -s -- "$(realpath -- "$PROOFS_LEAN_PACKAGES")" .lake/packages
fi
lake build +Conjectures.KorenblitLevit
cat > "$scratch/Axioms.lean" <<'LEAN'
import Conjectures.KorenblitLevit
open KorenblitLevit.Expr
example : BooleanConjecture := boolean_minimum
example : GraphConjecture := graph_minimum
#print axioms KorenblitLevit.Expr.boolean_minimum
#print axioms KorenblitLevit.Expr.graph_minimum
LEAN
lake env lean "$scratch/Axioms.lean" | tee "$scratch/audit"
python3 - "$scratch/audit" <<'PY'
from pathlib import Path
import re
import sys
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"'KorenblitLevit\.Expr\.(\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
assert {name for name, _ in reports} == {"graph_minimum","boolean_minimum"}, text
for _, axioms in reports:
    assert {a.strip() for a in axioms.split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"}, axioms
PY
if command -v leanchecker >/dev/null; then
  lake env leanchecker Conjectures.KorenblitLevit
fi
