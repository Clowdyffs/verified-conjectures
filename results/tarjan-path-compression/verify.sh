#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 "$here/replay.py"
cd "$here/../../lean"
lake build +Conjectures.TarjanCompression
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cat > "$work/Audit.lean" <<'LEAN'
import Conjectures.TarjanCompression
example : DirectCompression.Resolution := DirectCompression.resolution
#print axioms DirectCompression.resolution
#print axioms DirectCompression.direct
#print axioms DirectCompression.inverseBound
#print axioms DirectCompression.examples
#print axioms DirectCompression.singleLeaf
LEAN
lake env lean "$work/Audit.lean" | tee "$work/axioms"
python3 - "$work/axioms" <<'PY'
import re, sys
text=open(sys.argv[1]).read()
lines=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",text)
assert len(lines)+text.count("does not depend on any axioms")==5, text
for line in lines:
    assert set(line.split(", ")) <= {"propext","Classical.choice","Quot.sound"}, line
PY
if command -v leanchecker >/dev/null; then
  for mod in Statement Proof; do
    lake env leanchecker "Conjectures.TarjanCompression.$mod"
  done
fi
