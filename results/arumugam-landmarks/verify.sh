#!/usr/bin/env bash
set -euo pipefail
entry=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$entry/../.." && pwd)
python3 -B "$entry/replay.py"
cd "$root/lean"
if [[ -n ${PROOFS_LEAN_PACKAGES:-} && ! -e .lake/packages ]]; then
  mkdir -p .lake
  ln -s -- "$(realpath -- "$PROOFS_LEAN_PACKAGES")" .lake/packages
fi
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]]; then
  lake exe cache get Mathlib.Tactic Mathlib.Combinatorics.SimpleGraph.Basic Mathlib.Data.ZMod.Basic
fi
python3 - <<'CHECK'
import json, pathlib, subprocess
for dep in json.loads(pathlib.Path("lake-manifest.json").read_text())["packages"]:
    root = pathlib.Path(".lake/packages") / dep["name"]
    head = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
    if head != dep["rev"]:
        raise SystemExit(f"Pinned dependency mismatch: {dep['name']}")
CHECK
lake build +Conjectures.ArumugamLandmarks
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cat >"$work/Audit.lean" <<'LEAN'
import Conjectures.ArumugamLandmarks
example : Landmark.ProblemTwo := Landmark.problem_two
#print axioms Landmark.problem_two
LEAN
lake env lean "$work/Audit.lean" | tee "$work/axioms"
python3 - "$work/axioms" <<'PY'
import pathlib, re, sys
s = pathlib.Path(sys.argv[1]).read_text()
m = re.search(r"'Landmark\.problem_two' depends on axioms:\s*\[([^]]*)\]", s)
if not m or not set(m[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
    sys.exit(f"Unexpected axiom report: {s}")
PY
if command -v leanchecker >/dev/null; then
  for part in Statement Cubic Proof; do lake env leanchecker -v "Conjectures.ArumugamLandmarks.$part"; done
fi
