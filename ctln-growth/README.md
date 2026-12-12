# Exponentially many stable supports in a CTLN

For every positive drive, every $0<\varepsilon<1$ and $0<\delta/\varepsilon\le 23/10$, the number of stable supports in an explicit family has lower exponential rate at least

$$
(3^{22}+3^6)^{1/66}>3^{1/3}.
$$

The three standard CTLN parameters are covered by taking drive one, $\varepsilon=1/4$ and $\delta=1/2$. The right-hand side is the classical growth rate of the maximum number of target-free cliques, by [Curto, Geneson and Morrison, Theorem 1.10](https://arxiv.org/pdf/1909.02947). The formal proof establishes the strict numerical comparison directly. No maximality or priority claim is made.

## Check the proof

[CTLNGrowth.lean](CTLNGrowth.lean) is the complete standalone proof. It imports only Mathlib. Run `lake env lean CTLNGrowth.lean` from a Mathlib environment with the file in the working directory. The source SHA-256 is `8dab545964ba04a4afa13c30b881d5c7d0953db30095a45b35a149ca968bd981`.

Lean Web, with Lean 4.33.0 and Mathlib, accepted the complete source under strict implicit settings on 12 December 2026. Each of the six printed axiom lists contained only `propext`, `Classical.choice` and `Quot.sound`. The proof contains no placeholders or custom axioms. The project's 4.33.1 environment still needs independent replay.

## What the theorems say

* `CTLN.capacity` exhibits a set of $(3^{22}+3^6)^k$ distinct supports on the same $66k$-neuron network and proves stability of every member.
* `CTLN.growth` and `CTLN.family_card` exhibit a family on each $n\ge66$ with $(3^{22}+3^6)^{\lfloor n/66\rfloor}$ members and prove the strict lower growth bound using the limit inferior. This version pads the last incomplete block by isolated, strictly inactive neurons.
* `CTLN.Stable` is the definition to audit. It uses explicit fixed-point equations and exclusion of closed-right-half-plane eigenmodes on the active set. The theorem uses coordinates for this particular construction. It does not rely on a general-purpose CTLN library.
* The other counting lemmas cover more economical use of leftover positions. The formal growth theorem uses only the isolated-vertex convention. The separate exhaustive upper count for these networks at standard weights and the general construction for unrestricted ratios are mathematical arguments in the accompanying evidence submission.

## Mapping the code to the network

Take the M22 graph in [woud420's order-22 construction](https://github.com/woud420/left-to-solve-biology/tree/e61ae83d35a25f09bb9a921ae0a125dd096e09e5/evidence/ctln-target-free-clique-smallest-counterexample/woud420-30), also in [#343](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/343). In `CTLN.src`, each row lists the six missing inputs. Use all 22 positions or the target-free clique at indices 4, 5, 11, 12, 18, 19. Join the blocks by adding all cross-block arcs in both directions. Replace each position by three mutually unconnected vertices with the same external arcs, as in [#268](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/268). Choose one representative at each selected position.

A support is a predicate on block, position and clone. Its active coordinates have an injective position map within each block. Thus there is no missing link between active representatives of the same position. The table `absent_re` suffices for the active Jacobian. For inactive clone rows `miss` also records the missing input from the chosen representative. An input row starts with the weak interaction everywhere, subtracts the missing-arc penalty and corrects the diagonal where applicable. `pad_inactive` handles the all-missing row. These are strict, local stability assertions for the stated supports.

The spectral proof uses a seventh-degree identity modulo the uniform direction. Lean computes the identity on the 22 basis vectors with `decide +kernel` and proves the extension to all complex vectors. A polynomial half-plane bound and a rank-one coupling lemma then give stability in physical time.

## Proposed separate contract

The [proposed](proposed) directory is for maintainer review. Its problem ID is provisional. The existing smallest-counterexample contract is a certified computation. These files propose a separate theorem about stable-support growth.

* [Problem](proposed/problems/ctln-stable-support-growth.json)
* [Standalone statement](proposed/Statements/ctln-stable-support-growth.lean)
* [Proof](proposed/proofs/ctln-stable-support-growth.lean)

The statement template uses the project's required single placeholder. The matching proof uses the type of that statement only. The project format checker and both static guard checks passed on the proposed files. The combined statement, proof and type comparison compiled in Lean Web 4.33.0. The statement emitted the expected placeholder warning and the proof reported only the standard three axioms. The separate-module check with the pinned project checker remains pending.
