# From the physical equations to the shooting theorem

The last step is [HHRun.fold](entry/HHComplete.lean). It supplies 48 independent node proofs to [HHBatch.close](HHVerifiedBatch.lean). The [first node](entry/HHNode0.lean) illustrates the indexing. Each node checks the actual number of records in the two meshes. There are 345 derivative steps and 690 center half steps.

## Proof structure

| Component | Lean entry points | What the proof checks |
| --- | --- | --- |
| Physical trajectories | [HHGlobal](HHGlobal.lean), [HHWindow](HHWindow.lean), [HHActual](HHActual.lean) | Existence for positive durations, physical neighborhoods of all nodes and the canonical arcs |
| Dependence on initial conditions | [HHPath](HHPath.lean), [HHVolterra](HHVolterra.lean), [HHFlow](HHFlow.lean) | The integral equation and smooth dependence on state, current and time |
| Variations | [HHJetFlow](HHJetFlow.lean), [HHEventJets](HHEventJets.lean), [HHJetOutput](HHJetOutput.lean) | First derivatives, mixed derivatives and time-of-arrival corrections |
| Local propagation | [HHEnclose](HHEnclose.lean), [HHEncloseBox](HHEncloseBox.lean), [HHJetLists](HHJetLists.lean) | Taylor enclosure with a remainder on the whole tube, continuation within the tube, synchronized clocks and links |
| Nonlinear coefficients | [HHRateWitness](HHRateWitness.lean), [HHFactorProof](HHFactorProof.lean), [HHEnclosePhysical](HHEnclosePhysical.lean), [HHMixedCheck](HHMixedCheck.lean) | Six gate-rate expansions, including removable singularities, scalar substitution with derivatives and the four differential equations |
| Integer verification | [HHBatchPacked](HHBatchPacked.lean), [HHBatchVector](HHBatchVector.lean), [HHBatchWide](HHBatchWide.lean) | Packed products, directed rounding and integer recurrence checks |
| First return | [HHMeshBounds](HHMeshBounds.lean), [HHProjection](HHProjection.lean), [HHEventTimes](HHEventTimes.lean), [HHEventFinish](HHEventFinish.lean) | The state component of the mixed calculation controls the physical mesh. Rising and noncrossing tests isolate the required return |
| Full shooting proof | [HHFinishAssembly](HHFinishAssembly.lean), [HHBranch](HHBranch.lean), [HHFinal](../cert/HHFinal.lean) | The arc hypotheses for the 383-dimensional contraction and nondegenerate fold theorem |

The [analytic guide](../analytic/README.md) explains the fold criterion. The [shooting guide](../cert/NUMERICS.md) describes the residual and derivative boxes. The two earlier packages expose conditional theorems. The generated proof supplies their physical inputs.

## Reading a typical step

The [192-bit center example](entry/HHRun192K0N0.lean) checks 35 Taylor orders and the degree-36 remainder. The [128-bit variation example](entry/HHRun128K0N0.lean) checks 24 orders and the degree-25 remainder. There are four state coordinates. The center carries one tangent. Each mixed calculation carries the state, a coordinate direction, the transported tangent and the mixed variation. At the initial section the voltage is fixed, so there are four active input directions there and five on the other arcs.

Coefficients for the initial box and the remainder tube have separate witnesses. The two checks may require different numbers of subdivisions in voltage. Across both precisions there are 2,070 such tables. Every step also links its output to the exact packed data consumed by the trajectory proof.

Integer packing uses 480-bit digits. Each multiply or weighted sum has a proof that the carried values fit the assigned space. In 391 center remainder tables, high derivatives of rate coefficients require more than 230 bits. [HHWideWeights](HHWideWeights.lean) allows 239 bits for those weights by bounding the number of terms. The result is still the same dyadic recurrence at the same precision.

## Additional checks

Use `--source-list` with the replay command to print its dependency closure. Use `--entry HHNode0` with `--generated` for one complete node, or name individual generated modules to check selected steps. Each invocation takes a new destination.

To audit how the integers were transcribed, use the same `pkg` and `work` variables as in the [root instructions](../README.md).

```sh
python3 -I -B "$pkg/cert/replay_inputs.py" "$work/run.py"
python3 -I -B "$pkg/flow/reproduce.py" "$work/run.py" "$pkg/flow"
```

These are provenance checks. They do not add any assumption to the Lean theorem.
