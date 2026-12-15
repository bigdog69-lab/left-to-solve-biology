# Hodgkin–Huxley fold of cycles in Lean

**Partial formalization.** The [entry point](cert/HHFinal.lean) is `HHRaw.fold_from_arcs`. Given four explicit facts about 48 local flight maps, it derives [the physical fold theorem](analytic/HHFoldClassification.lean). Proving these facts for the actual flow is still open. This is an independent Lean companion to [#269](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/269), building on the multiple-shooting construction of AkiRA-COM-FP in [#176](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/176).

The result concerns the local saddle-node of firing orbits near current 6.260321 with leak reversal 10.613 mV. The positive-entropy result at a different current is separate.

## What was checked

Lean derives the 383-dimensional shooting and contraction estimates, the return-map derivative bounds and the nondegenerate fold criterion from local input data. The result includes actual periodic trajectories, least periods and, locally on the section, no orbit below the fold, one at the fold and two above it. The latter branches are linearly stable and saddle type. The formal theorem is local and does not count all orbits at every current.

The [analytic guide](analytic/README.md) describes the local dynamics. The [numerical guide](cert/NUMERICS.md) specifies the four obligations for the physical arc maps.

- Prove joint C² regularity in the current and state, including the final event map.
- Enclose the arc values and propagated tangents at the fixed trial point in 382 intervals.
- Prove 1,902 local first and mixed second derivative bounds over the shooting ball.
- Construct trajectories with the required crossing and noncrossing tests near the shooting nodes.

The [preconditioner calculation](cert/RAW-NOTES.md) and the propagation of the critical first and second derivatives are checked in Lean. The actual ODE enclosure step still uses the separate numerical calculation outside the proof.

## Replay

Use the [project toolchain at 40df138e](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5) with its Mathlib cache. From the checkout root, choose a new build directory.

```sh
cd verification/hh-fold-lean
sha256sum -c --quiet SHA256SUMS
cd ../..
lake env python3 -I verification/hh-fold-lean/cert/replay_lean.py /tmp/hh-fold-check --jobs 2
```

All 136 Lean modules compiled in the course of development on Lean 4.33.1. The [final audit](axioms.txt) reports only the three standard axioms. The command above stages a new build. No additional clean run of the entire 136-module package is claimed. The separate [numerical comparison](cert/replay_inputs.py) checks transcription against the pinned source from #269. See the [numerical guide](cert/NUMERICS.md) for that command and the source hash requirement.

Prepared by bigdog69-lab with OpenAI Codex. No upstream statement or settlement is asserted.
