#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../.." && pwd)
python3 -B "$here/replay.py"
node "$here/independent.mjs"
cd "$root/lean"
if [[ -n ${PROOFS_LEAN_PACKAGES:-} && ! -e .lake/packages ]]; then
  mkdir -p .lake
  ln -s -- "$(realpath -- "$PROOFS_LEAN_PACKAGES")" .lake/packages
fi
lake build +Conjectures.MestrePupyrev
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cat > "$tmp/Check.lean" <<'LEAN'
import Conjectures.MestrePupyrev
example : ¬ MestrePupyrev.Conjecture := MestrePupyrev.conjecture_false
#print axioms MestrePupyrev.conjecture_false
LEAN
lake env lean "$tmp/Check.lean" | tee "$tmp/axioms"
python3 - "$tmp/axioms" <<'PY'
import re
import sys
from pathlib import Path
report = Path(sys.argv[1]).read_text().strip()
match = re.fullmatch(r"'MestrePupyrev\.conjecture_false' depends on axioms: \[([^\]]*)\]", report)
assert match and set(map(str.strip, match[1].split(","))) <= {"propext", "Classical.choice", "Quot.sound"}, report
PY
if lake env sh -c 'command -v leanchecker' >/dev/null; then
  lake env leanchecker -v Conjectures.MestrePupyrev.Statement
  lake env leanchecker -v Conjectures.MestrePupyrev.Proof
fi
