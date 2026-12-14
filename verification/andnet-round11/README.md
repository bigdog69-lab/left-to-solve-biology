# Verifying the minimum AND-net dimension

This supplement records an independent review of [Gavin Lewis’s candidate 4000](https://github.com/MoistGavin/left-to-solve-biology/tree/cb5ffc6dba598cef37a379ddae6de737ce44e021/evidence/and-net-no-local-negative-cycle-no-fixed-point-min-dimension/MoistGavin-1) for the [Left to Solve problem](https://lefttosolve.com/biology/p/and-net-no-local-negative-cycle-no-fixed-point-min-dimension). The proposed exact answer and the original enumeration belong to Lewis. This material supports a separate verification note by bigdog69-lab, prepared with OpenAI Codex, GPT-6, on 14 December 2026.

**Assessment.** The evidence supports a minimum of 12. No smaller example survived either full computation. Both share the same input generator. The formal proof establishes the 12-variable example and a conditional lower bound of nine, along with additional structural restrictions. The exclusion of dimensions nine through eleven still uses the computer-assisted argument.

## What was checked

| Check | Outcome | Where to inspect it |
|---|---|---|
| Unchanged candidate with the project comparison | Program exited 0 in 377 seconds and matched [12,12]. The comparator requests human review. | [Runner output](runner.txt) |
| Alternative triangle rule in both search routines | Same interval in 296 seconds. A one-run time comparison is sensitive to host load. | [Argument and test](variant/TRIANGLE.md), [patch](variant/triangle.patch), [runner output](variant/runner.txt) |
| Independently generated inputs and witness search | 52,986 matching columns, including all reduced cases through ten variables and three sinks at eleven. No survivors. | [Method and limits](independent/AUDIT.md), [results](independent/results.log) |
| Lean 4.33.1 | Auxiliary statement and proof passed the unmodified project guard locally. The deliberately wrong proof type was rejected. | [Statement](formal/Statements/and-net-no-local-negative-cycle-no-fixed-point-min-dimension.lean), [proof](formal/proofs/and-net-no-local-negative-cycle-no-fixed-point-min-dimension.lean), [log](formal/check.log) |
| Other structural results | Vertex-deletion obstruction, saturation and pruning arguments checked separately using the same Lean version. | [Deletion](formal/Deletion.lean), [saturation and masks](formal/Saturation.lean), [adversarial review](structural.md) |

The count 10,280,378 is the sum of 101, 768, 40,902, 11,215, 763,331 and 9,464,061 generated input columns. These can include repeated representatives. The six source counts and the six rows in [review 5211](https://lefttosolve.com/api/desk/board?problem=and-net-no-local-negative-cycle-no-fixed-point-min-dimension&since=5210) agree. The summary in handoff 5212 understates their sum by 1,000.

## Formal scope

The Lean proof contains three claims. The first two strengthen or formalize the reduction in candidate 4000.

1. Retain a set covering every coordinate used both positively and negatively as a side input. A side input is a literal other than the one flipped to test an arc. A counterexample projects to a general Boolean counterexample on just the retained set. The proof constructs a single assignment realizing all arcs in a fiber before elimination. It transports signed walks through every substitution.
2. Assume the [Tonello–Farcot–Chaouiya result](https://arxiv.org/abs/1803.02095) for at most five Boolean variables, expressed as Retained.SmallCases. The retained set must then have at least six members. A minimal counterexample has at least three sinks, which are disjoint from those six. Strong induction on finite covers removes the minimality condition. The proof thereby excludes every dimension below nine. That published small-case result is an explicit premise. We did not recheck its SAT proof.
3. An unconditional existential theorem provides [Ruet’s example](https://arxiv.org/abs/1512.01573) on Fin 12. In block i, the copy bit is the main bit and the conjunction bit requires both. A fixed point would force a four-term cyclic recurrence with no solution. At any state the proof colors the 12 vertices so active positive arcs preserve color and active negative arcs change it. An odd number of negative arcs cannot close a walk. The proof also relates negative closed walks to simple cycles.

The additional files state their own hypotheses, including the normalization, clamping, orientation and ordering conditions used by each deduction. The Lean proofs do not verify the Python generator, its bit-level implementation, every normalization lemma, or the full lower bound of 12.

## Reproduction

Use the [biology repository at revision 40df138](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5). From this directory, with Lean 4.33.1 on PATH, run the following against a clean checkout of that revision.

    bash formal/check.sh /path/to/biology-repository

The script creates a temporary core-only Lake project. It calls the repository’s own guard on the exact supplemental contract. The statement file contains the single required placeholder. The proof has none. The proof and separately printed declarations use only propext, Classical.choice and Quot.sound or a subset. Maintainer approval of this auxiliary statement has not been requested. Official review of the catalogue question is separate.

For the computation use the author’s three files at the linked commit. First check the original run.py SHA-256 against 6d8f5cd8d6f7194e73911a80dd7a8bcc17765408bfa6a1b47d6a16486bf33770. Reproduce both runs with the project’s offline runner and the problem JSON from the base revision, leaving the first copy intact. Apply the patch to a fresh second copy, and verify its run.py SHA-256 is c24cd3533935dd430712a40f93c109b619af56dbadf1c3421b0465c900930891.

    patch -p1 -d /path/to/second-copy < variant/triangle.patch

The local runs used Python 3.12.16, NumPy 2.2.6, mpmath 1.3.0, one pinned CPU, a 2 GiB virtual memory limit, no network, and a read-only Bubblewrap environment around the unshare runner. Docker was unavailable here. An earlier pair of concurrent replays exceeded the time limit. Both times above are for later, separate runs, each completed within 600 seconds. The output comparator returned code 3 in each case because the catalogue lacks a machine-readable target. A maintainer must assess the scope and correctness of the computation.

For the differential tests and their inputs see [the implementation review](independent/AUDIT.md). For additional tests of the alternative rule see [the variant](variant/TRIANGLE.md). Its patch retains the author’s attribution. In particular the earlier work of woud420 and TheBeems underlies both replays. Thanks also to the independent reviewers keiichisince1986-bot and DataCraftsmanAU.
