#!/usr/bin/env bash
# Run via lake env bash .../analytic/replay.sh in the pinned biology checkout.
set -euo pipefail
d=$(cd -- "$(dirname -- "$0")" && pwd)
c=$(cd -- "$d/../cert" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lean --version | grep -F 'version 4.33.1'
export LEAN_PATH="$out:${LEAN_PATH:-}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
for mod in HHNewton HHRows HHBound HHSpectral HHShooting HHFoldGeometry HHFoldSpectrum HHFoldReturn HHFoldDynamics HHFoldCriterion HHFoldOrbits HHFoldFlights HHStart HHCombined HHFoldPhysical HHFoldSmooth HHFoldClassification HHFoldArcSmooth HHFoldMicrosteps HHFoldJetBase HHFoldJetData HHFoldJetChain HHFoldJets HHFoldMixed HHFoldVoltage; do
    case "$mod" in
        HHFold*) src="$d" ;;
        *) src="$c" ;;
    esac
    printf 'Checking %s\n' "$mod"
    lean --root="$src" -o "$out/$mod.olean" "$src/$mod.lean"
done
cat > "$out/Final.lean" <<'LEAN'
import HHFoldVoltage
example : HHFold.Validation → HHFold.Target := HHFold.classify
example {A : HHShooting.Arcs} {R : HHBound.Linear} :
    HHShooting.ArcBounds A R → HHFold.Target := HHShooting.classify_arcs
#print axioms HHJet.voltageZero
#print axioms HHJet.local_jets
#print axioms HHJet.spectrum
#print axioms HHFold.classify
#print axioms HHShooting.classify_arcs
LEAN
lean --root="$out" "$out/Final.lean" | tee "$out/test.log"
grep -Fqx "'HHFold.classify' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/test.log"
grep -Fqx "'HHShooting.classify_arcs' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/test.log"
for theorem in HHJet.voltageZero HHJet.local_jets HHJet.spectrum; do
    grep -Fqx "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/test.log"
done
printf '%s\n' 'PASS conditional ODE fold classification, Lean 4.33.1'
