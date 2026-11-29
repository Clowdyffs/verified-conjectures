#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 full_boundary.py > "$work/python"
node full-replay.mjs > "$work/js"
sed -n '1,3p' "$work/python" > "$work/counts"
diff -u "$work/counts" "$work/js"
cat "$work/counts"
cd ../../lean
export LEAN_NUM_THREADS=1
mod=Conjectures.AyyerLinussonRavichandran
for side in Same Cross; do
    lake build "$mod.FullCertificate.$side.S0"
done
lake build "$mod"
cat > "$work/axioms.lean" <<'LEAN'
import Conjectures.AyyerLinussonRavichandran
#print axioms ArborealBunkbed.ordinary_false_at_one_over_64
#print axioms ArborealBunkbed.ordinary_false
LEAN
lake env lean "$work/axioms.lean" | tee "$work/axioms"
for theorem in ordinary_false_at_one_over_64 ordinary_false; do
    grep -Fx "'ArborealBunkbed.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/axioms"
done
# Check each module separately. The prefix form schedules all submodules together.
if lake env bash -c 'command -v leanchecker >/dev/null'; then
    lake env bash -euo pipefail -c '
        root="Conjectures/${1#Conjectures.}"
        while IFS= read -r src; do
            name="${src%.lean}"
            leanchecker -v "${name//\//.}"
        done < <(find "$root" -name "*.lean" -type f | LC_ALL=C sort)
    ' _ "$mod"
elif command -v lean4checker >/dev/null; then
    lake env lean4checker "$mod"
fi
