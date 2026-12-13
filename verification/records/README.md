# Verification records · 13 December 2026

These are local contributor runs. Reproduce them using the [commands at the repository root](../../README.md). The runner reads the sources and verifies their hashes. It never uses the recorded verdicts to decide success. The guard generates fresh audit markers and temporary filenames on every run.

| Formal claim | Statement guard | Proof guard |
| --- | --- | --- |
| CTLN growth | [Verdict](ctln-stable-support-growth.statement.json) | [Verdict](ctln-stable-support-growth.proof.json) |
| Hodgkin–Huxley entropy | [Verdict](hodgkin-huxley-positive-entropy.statement.json) | [Verdict](hodgkin-huxley-positive-entropy.proof.json) |
| CTLN small networks | [Verdict](ctln-target-free-clique-smallest-counterexample.statement.json) | [Verdict](ctln-target-free-clique-smallest-counterexample.proof.json) |
| AND-net | [Verdict](and-net-attractive-cycle-local-negative-cycle.statement.json) | [Verdict](and-net-attractive-cycle-local-negative-cycle.proof.json) |

## Scope of these records

The four statement verdicts and three single-file proof verdicts record direct runs of the pinned project guard on the same files used by the core command. The [small CTLN](https://github.com/bigdog69-lab/left-to-solve-biology/tree/5ae3a629da7df03100aa9029b7bd3a4d5214310d) and [AND-net](https://github.com/bigdog69-lab/left-to-solve-biology/tree/f2c3007e62814a30151e64c81d61eb58f2d5c5a0) statements match the heads of #418 and #424 byte for byte. The [growth proposal](https://github.com/bigdog69-lab/left-to-solve-biology/tree/9dd613993782c5b1e714251c2ac7abd9d097c293/ctln-growth/proposed) is unchanged.

The entropy proof verdict comes from a separate [integration log](entropy-integration.log). That run used 1,792 previously built objects, compiled the proposed statement and rebuilt and kernel-replayed the four dependent modules. It resumed after moving cached objects to disk. The [published hashes](../integration.sha256) identify the exact statement, proof and adapted modules. The catalogue description was subsequently clarified and validated separately. The unchanged guard uses the file’s existence and the Lean type for its proof check.

The earlier [source build](../../hh-entropy-review/logs/build.log), [Round 12 replay](../../hh-entropy-review/logs/kernel.log) and [arithmetic checks](../../hh-entropy-review/logs/audit12.log) are included for context. The last round added 847 modules to 950 inherited ones. An independent full check requires the `entropy` command. It builds the original source tree from scratch, then checks the proposed integration. No independent review or upstream approval is implied.

The [evidence test](../../tests/test_biology_evidence.py) uses an isolated directory for its missing-statement check and also tests the case where the statement exists. This keeps both checks independent of which problem sorts first. The guard, catalogue validator, evidence checker, toolchain and workflows are unchanged.
