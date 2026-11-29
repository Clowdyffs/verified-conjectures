#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 replay.py
node independent.mjs
cd ../../lean
export LEAN_NUM_THREADS=1
module=Conjectures.AyyerLinussonRavichandranAlternate
for part in AltCertificate.Same AltCertificate.SameRaw AltCertificate.Cross AltCertificate.CrossRaw; do
    lake build "$module.$part"
done
lake build "$module"
check=$(mktemp --suffix=.lean)
trap 'rm -f "$check"' EXIT
echo "import $module" > "$check"
echo '#print axioms ArborealBunkbed.alternate_false' >> "$check"
axioms=$(lake env lean "$check")
echo "$axioms"
[[ $axioms == *"'ArborealBunkbed.alternate_false' depends on axioms: [propext, Classical.choice, Quot.sound]"* ]]
# Check each module separately. The prefix form schedules all submodules together.
if lake env bash -c 'command -v leanchecker >/dev/null'; then
    lake env bash -euo pipefail -c '
        root="Conjectures/${1#Conjectures.}"
        while IFS= read -r src; do
            name="${src%.lean}"
            leanchecker -v "${name//\//.}"
        done < <(find "$root" -name "*.lean" -type f | LC_ALL=C sort)
    ' _ "$module"
elif command -v lean4checker >/dev/null; then
    lake env lean4checker "$module"
fi
