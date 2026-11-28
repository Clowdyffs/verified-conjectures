#!/usr/bin/env bash
set -eu -o pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(cd -- "$here/../.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
python3 "$here/replay.py" "$scratch/vectors" | tee "$scratch/first"
node "$here/brute.mjs" "$scratch/vectors" | tee "$scratch/second"
cmp "$scratch/first" "$scratch/second"
grep -Fx '7839 chain families; 4220 have a legal shuffle' "$scratch/first" >/dev/null

# This result imports Std only. Rebuild the exact shared-package sources as
# a minimal offline Lake package with the collection's pinned toolchain.
mkdir -p "$scratch/lean/Conjectures"
cp -R "$root/lean/Conjectures/AmarilliPapermanShuffle" "$scratch/lean/Conjectures/"
cp "$root/lean/Conjectures/AmarilliPapermanShuffle.lean" "$scratch/lean/Conjectures/"
cp "$root/lean/lean-toolchain" "$scratch/lean/"
cd "$scratch/lean"
cat > lakefile.toml <<'TOML'
name = "shuffle_replay"
[[lean_lib]]
name = "Conjectures"
TOML
lake build +Conjectures.AmarilliPapermanShuffle
cat > Audit.lean <<'LEAN'
import Conjectures.AmarilliPapermanShuffle
example : PairShuffle.Conjecture := PairShuffle.tractability
#print axioms PairShuffle.tractability
#print axioms PairShuffle.Tape.decides
#print axioms PairShuffle.machine_correct
#print axioms PairShuffle.scan_bounded
#print axioms PairShuffle.token_count
LEAN
lake env lean Audit.lean | tee "$scratch/audit"
python3 - "$scratch/audit" <<'PY'
import re, sys
names = ["tractability", "Tape.decides", "machine_correct", "scan_bounded", "token_count"]
lines = open(sys.argv[1]).read().splitlines()
assert len(names) == len(lines), lines
for name,line in zip(names, lines, strict=True):
    m = re.fullmatch(r"'PairShuffle\.([\w.]+)' depends on axioms: \[([^\]]+)\]",line)
    assert m and m[1] == name, line
    assert set(m[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}, line
PY
for mod in TapeMachine Statement Proof Tape; do lake env leanchecker "Conjectures.AmarilliPapermanShuffle.$mod"; done
echo 'Kernel checked the one-pass counter certificate and the two-tape decision bound of 6m+6 transitions.'
