# A Lean proof of the local Hodgkin–Huxley fold of cycles

[Problem](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/problems/hodgkin-huxley-fold-of-cycles.json) · [Statement](analytic/HHFoldClassification.lean) · [Final theorem](flow/entry/HHComplete.lean) · [Proof guide](flow/README.md) · [Axioms](axioms.txt)

The target is the nondegenerate saddle-node of periodic orbits of the space-clamped 1952 equations with leak reversal 10.613 mV. The proof uses AkiRA-COM-FP’s [48-arc construction in #176](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/176) and the calculation in [#269](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/269) at [d61b77f](https://github.com/bigdog69-lab/left-to-solve-biology/tree/d61b77ffe1453ab471ed62745f45f6ea967c1d70/evidence/hodgkin-huxley-fold-of-cycles/bigdog69-lab-2). This Lean companion is by bigdog69-lab with OpenAI Codex.

## Result

`HHRun.fold : HHFold.Target` has no input hypotheses. The [critical current](cert/HHBound.lean), in µA/cm², lies strictly between

```text
6.260321274513722572174476265528493568277810
6.260321274513722572174476265528493568281342
```

The [physical equations and firing orbit](analytic/HHFoldOrbits.lean) use the rising 20 mV section. The [return-map criterion](analytic/HHFoldCriterion.lean) gives a simple neutral section multiplier, negative quadratic coefficient and positive parameter coefficient when the right eigenvector has h component 1 and the left eigenfunctional takes value 1 on it. The [branch theorem](analytic/HHFoldPhysical.lean) and [intrinsic count](analytic/HHFoldClassification.lean) give the following local picture.

| Current near the fold | Firing orbits near the critical section state |
| --- | --- |
| Below | None |
| At the critical current | One, with a simple +1 multiplier of the section map |
| Above | Two, the higher-h branch linearly stable and the lower-h branch of saddle type |

Here h is the sodium inactivation gate on the section. Stability refers to the three multipliers of the fixed-current return map. The solutions have least positive periods and the two branches are distinct even up to time shift. The count is local and concerns orbits with a single rising section state. It leaves open the global continuation to the Hopf point, distant cycles, cycles with several different rising section states, and chaos at other currents.

## Reproduce the proof

Use Linux with Python 3.12, Lean 4.33.1, the [biology project toolchain](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5) and its [Mathlib cache](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Run the commands below from the fork checkout root. On a fresh checkout first run `lake exe cache get` to populate the Mathlib cache. The proof is computationally substantial. Budget several hours, multiple GB of free disk in addition to the Mathlib cache, and ample RAM. Use fewer workers on a memory-constrained machine.

```sh
set -eu
pkg="$PWD/verification/hh-fold-lean"
work="$(mktemp -d)"
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
curl -fL 'https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/d61b77ffe1453ab471ed62745f45f6ea967c1d70/evidence/hodgkin-huxley-fold-of-cycles/bigdog69-lab-2/run.py' -o "$work/run.py"
echo "d0e0b5199a6638626799c7fdf316fa3b79fe7e08b3fa9673f723615ce6988278  $work/run.py" | sha256sum -c -
python3 -I -B "$pkg/flow/make_proof.py" "$work/run.py" "$work/generated"
(cd "$work/generated" && sha256sum --quiet -c "$pkg/flow/generated.sha256")
lake env python3 -I "$pkg/flow/replay.py" "$work/build" --generated "$work/generated" --jobs 4
cat "$work/build/HHComplete.log"
```

The generator executes the hash-pinned local calculation to obtain proposed integers. Lean checks the proposals. The final proof uses kernel reduction for concrete arithmetic. It does not depend on Python, a native evaluator axiom, or a trusted numerical oracle. The [generated manifest](flow/generated.sha256) commits to every generated file. [Four sample files](flow/entry) are verbatim modules for inspection. Supplying `--generated` selects the complete proof. Omitting it runs the smaller, conditional development through the first steps only.

See the [verification record](flow/verification.md) for the local build and the distinction between this repository and upstream review.
