#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B "$here/generate.py" > "$tmp/rows"
python3 - "$tmp/rows" "$root/lean/Conjectures/PupyrevThreshold/Data.lean" <<'PY'
import pathlib, re, sys
actual = pathlib.Path(sys.argv[1]).read_text().splitlines()
chunks = re.findall(r"^private def rows(\d+) : List Nat := \[([\d,]+)\]$", pathlib.Path(sys.argv[2]).read_text(), re.M)
assert [int(i) for i, _ in chunks] == list(range(0, 16384, 64))
assert len(actual) == 16384
assert actual == [x for _, chunk in chunks for x in chunk.split(",")]
PY
c++ -std=c++17 -O2 "$here/independent.cpp" -o "$tmp/replay"
"$tmp/replay"
cd "$root/lean"
export LEAN_NUM_THREADS=1
lake build +Conjectures.PupyrevThreshold
cat > "$tmp/Axioms.lean" <<'LEAN'
import Conjectures.PupyrevThreshold
example : ¬ PupyrevThreshold.Conjecture := PupyrevThreshold.conjecture_false
#print axioms PupyrevThreshold.conjecture_false
LEAN
lake env lean "$tmp/Axioms.lean" | tee "$tmp/axioms"
python3 - "$tmp/axioms" <<'PY'
import pathlib, re, sys
s = pathlib.Path(sys.argv[1]).read_text().strip()
if s != "'PupyrevThreshold.conjecture_false' does not depend on any axioms":
    m = re.fullmatch(r"'PupyrevThreshold.conjecture_false' depends on axioms:\s*\[([^\]]*)\]", s)
    assert m and set(x.strip() for x in m[1].split(",")) <= {"propext","Classical.choice","Quot.sound"}, s
PY
if command -v leanchecker >/dev/null; then
  for part in Statement Certificate Data Proof; do
    lake env leanchecker "Conjectures.PupyrevThreshold.$part"
  done
fi
