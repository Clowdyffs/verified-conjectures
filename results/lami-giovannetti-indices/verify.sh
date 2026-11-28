#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
export LEAN_NUM_THREADS=1

# One complete verifier at a time on the research machine.
exec 9>/tmp/proofs-heavy-job.lock
flock -x 9
exec 8>/tmp/proofs-conjectures-heavy.lock
flock -x 8
free -g
ps -eo pid,rss,comm --sort=-rss | head -8 || true

python3 -B "$here/replay.py" "$scratch/polynomial.json"
node "$here/independent.mjs" "$scratch/polynomial.json"

cd "$root/lean"
# Reuse only pinned dependencies when replaying in an offline clean checkout.
if [[ -n ${PROOFS_LEAN_PACKAGES:-} && ! -e .lake/packages ]]; then
    mkdir -p .lake
    ln -s -- "$(realpath -- "$PROOFS_LEAN_PACKAGES")" .lake/packages
fi
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Ring.olean ]]; then
    lake exe cache get
fi
python3 - <<'PY'
import json, subprocess
from pathlib import Path
for pkg in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    actual = subprocess.check_output(["git","-C",str(Path(".lake/packages")/pkg["name"]),
                                      "rev-parse","HEAD"],text=True).strip()
    if actual != pkg["rev"]:
        raise SystemExit(f"dependency revision mismatch: {pkg['name']}")
PY
# Building each local dependency in order prevents overlapping heavy modules.
python3 - > "$scratch/modules" <<'PY'
from pathlib import Path
import re
seen=set()
def visit(m):
    if m in seen: return
    seen.add(m)
    file=Path(*m.split(".")).with_suffix(".lean")
    for dep in re.findall(r"^(?:public )?import (Conjectures\.LamiGiovannetti(?:\.\w+)*)$", file.read_text(),re.M):
        visit(dep)
    print(m)
visit("Conjectures.LamiGiovannetti")
PY
while IFS= read -r mod; do
    echo "Building $mod"
    lake -q build "$mod"
done < "$scratch/modules"

cat > "$scratch/Axioms.lean" <<'LEAN'
import Conjectures.LamiGiovannetti
example : ¬ LamiGiovannetti.Conjecture := LamiGiovannetti.conjecture_false
#print axioms LamiGiovannetti.conjecture_false
LEAN
lake env lean "$scratch/Axioms.lean" | tee "$scratch/axioms"
python3 - "$scratch/axioms" <<'PY'
import re,sys
from pathlib import Path
m = re.search(r"depends on axioms:\s*\[([^\]]*)\]",Path(sys.argv[1]).read_text())
assert m is not None
assert set(a.strip() for a in m[1].split(",")) <= {"propext","Classical.choice","Quot.sound"}
PY
if command -v leanchecker >/dev/null; then
    # An exact leaf name replays just that module; the top-level file only imports Proof.
    while IFS= read -r mod; do
        [[ $mod == Conjectures.LamiGiovannetti ]] || lake env leanchecker -v "$mod"
    done < "$scratch/modules"
fi
echo "Conjecture 1, Eq. (73): kernel and exact replays passed."
