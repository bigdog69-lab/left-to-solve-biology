# Verification record for the local fold

The build used Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and the [pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) on x86-64 Linux. The [entry module](entry/HHComplete.lean) gives the following Lean output when imported and queried.

```text
HHRun.fold : HHFold.Target
'HHRun.fold' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [target](../analytic/HHFoldClassification.lean) is a proposition about the Hodgkin–Huxley equations. It has no numerical or regularity premises. The return-map criterion and physical branch statements occur inside that proposition. In particular, the earlier [shooting theorem](../cert/HHFinal.lean) takes four local inputs. This build supplies all four.

## Local checks

| Part of the dependency tree | Modules | Check |
| --- | ---: | --- |
| Analysis, shooting, flow and verified arithmetic | 445 | Lean compilation and a separate rebuild from the distributed sources |
| 128-bit variation steps | 345 | Kernel-checked enclosures and links to the variation tables |
| 192-bit center steps | 690 | Kernel-checked enclosures and links to the center tables |
| Assembly of arcs | 48 | Step counts and proofs for every index on each arc |
| Final theorem | 1 | All 48 arc proofs, the target type and the axiom list |
| **Total** | **1,529** | **Full dependency tree** |

This was a staged, resumable build. The supporting rebuild included 33 additional modules for intermediate checks, for a total of 478. Of the 445 supporting modules used by the main proof, 442 rebuilt byte for byte. For the three with different binary files, we loaded both versions with Lean and compared all imports, declaration names and constant records. Every declaration matched, including 36 in `HHDyadicAlg`, 16 in `HHJetSteps` and 23 in `HHMeshChain`. We recompiled the final theorem against the rebuilt support and existing step and arc proofs. A separate import checked `example : HHFold.Target := HHRun.fold`. Lean's `leanchecker HHComplete` replayed the declarations of the final module against its imports. This last test covers the final module only.

Every one of the 1,035 step proofs reported the same three standard axioms as the final theorem. The [generator](make_proof.py) reproduced all 1,084 generated sources against [their SHA-256 hashes](generated.sha256) using the [pinned numerical input](https://github.com/bigdog69-lab/left-to-solve-biology/blob/d61b77ffe1453ab471ed62745f45f6ea967c1d70/evidence/hodgkin-huxley-fold-of-cycles/bigdog69-lab-2/run.py). The [transcription check](reproduce.py) also matched the stored integration data. Python proposes data and renders Lean source. It supplies no axiom.

## Independent replay

Use the [full build commands](../README.md) to check all dependencies from source in one fresh directory. With that build complete, the following commands inspect the final theorem. Run them from the repository root with the same `work` variable.

```sh
cat > "$work/Inspect.lean" <<'LEAN'
import HHComplete
#check HHRun.fold
#print HHFold.Target
#print axioms HHRun.fold
example : HHFold.Target := HHRun.fold
LEAN
lake env sh -c 'LEAN_PATH="$1/build:$LEAN_PATH" lean -j1 -s 16384 "$1/Inspect.lean"' sh "$work"
```

## Upstream scope

[Left to Solve](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/problems/hodgkin-huxley-fold-of-cycles.json) lists this problem under certified computation. This package accompanies [#269](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/269). It does not change the submitted calculation or its runtime. The theorem establishes the local fold only. The separate extensions discussed in that pull request have no Lean verification claim here. Upstream review is a separate decision.
