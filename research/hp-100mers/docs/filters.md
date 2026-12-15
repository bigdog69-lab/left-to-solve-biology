# S100a candidate filters, independent soundness audit

## Scope

For a 100-site self-avoiding unit-step walk on the square lattice with the S100a sequence, let H be its set of hydrophobic sites. If the supplied rows represent H, then both `af::pass` and `m6::passA` must return true. This one-sided claim permits false positives. It applies to the following frozen sources, identified by SHA-256.

| Source | SHA-256 |
|---|---|
| `a05/filterA.h` | `c6bafac5b639edbf9cb29c3fddccb20314dcce5b26f6b723eeef6120ed8c5acb` |
| `a06/motif.h` | `031535dea2ebfb080fae6bd7018ff67c833ed76b778dbcad03c6aebb5f2a22d5` |

The argument assumes 1 to 22 rows, each an integer in 0 through 2047, with one bit per column and no omitted intervening rows. It concerns only these two predicates. Establishing that the candidate generator covers all necessary H boards, justifying any symmetry pruning, and auditing the search after these predicates are separate tasks.

## Sequence and roles

Use one-based indices and the sequence

```
PPPPPPHPHHPPPPPHHHPHHHHHPHHPPPPHHPPHHPHHHHHPHHHHHHHHHHPHHPHHHHHHHPPPPPPPPPPPHHHHHHHPPHPHHHPPPPPPHPHH
```

Call the central P of each HPH a Q. All other P sites are ordinary. The ordinary P runs are 1–6, 11–15, 28–31, 34–35, 66–76, 84–85 and 91–96. Each ordinary P bonded along the chain to H has a second chain neighbor that is an ordinary P. No H has two Q chain neighbors. The following partition can be checked directly by reading the sequence.

| Role | Indices | Odd | Even |
|---|---|---:|---:|
| H with both Q and ordinary P neighbors | 7, 86, 97 | 2 | 1 |
| H with Q and H neighbors | 9, 18, 20, 24, 26, 37, 39, 43, 45, 54, 56, 57, 59, 88, 99 | 8 | 7 |
| H with ordinary P and H neighbors | 10, 16, 27, 32, 33, 36, 65, 77, 83, 90 | 5 | 5 |
| H with two H neighbors | 17, 21, 22, 23, 40, 41, 42, 46, 47, 48, 49, 50, 51, 52, 53, 60, 61, 62, 63, 64, 78, 79, 80, 81, 82, 89 | 13 | 13 |
| Terminal H with one H neighbor | 100 | 0 | 1 |
| Q | 8, 19, 25, 38, 44, 55, 58, 87, 98 | 4 | 5 |

The two last H roles are called plain H below. The checkerboard colors alternate along the walk. The odd color has 28 H and the even color has 27 H. Both functions select the color with 28 H for odd indices. In `af` the variable `E` is the **odd** color. In `m6` the variables `O` and `E` are odd and even, respectively.

## Board operations

The masked 32-bit loads read up to 16 rows each. For more than 16 rows the low load mask truncates to 16 ones, and the second load fills the remainder. All shift counts stay below 32. Narrowing to 16 bits and shifting left by two places H in columns 2 through 12. Each vector contains 32 rows. Vertical permutations implement neighboring rows modulo 32. Representing negative row numbers modulo 32 leaves the upper and lower fringes disjoint. The ten or more unused rows prevent spurious contact between the two ends of H.

All H-neighbor counts and the non-H sites with at least two H neighbors lie within one step of H. For ordinary P tests only the first two positions away from an H are needed. Both positions fit within the two-column margin and the row padding, with horizontal shifts confined to each 16-bit row. Every P explicitly retained in the final domain iteration is part of an HPPH segment, hence adjacent to H. The masks therefore include the actual supporting sites even when a P lies outside the H bounding box. The alternating bit pattern alternates horizontally and between rows, including across the wrap.

The OR of the four translates is the set of sites with at least one neighboring member. The expressions for `two` and `three` respectively require membership in at least two or three translates. The expression `near(A) & near(B) & two(A|B)` includes every center with two distinct neighbors, one in A and the other in B, even if A and B overlap. The same observation applies to `adj` and `both`. Mask counts are popcounts summed over all 512 bits.

## Shared necessities

Let I be the H sites surrounded by H on all four sides. Write B for the remaining H boundary. Every site in I is plain. Exactly 13 odd and 14 even indices are plain. The number of plain boundary sites is therefore

```
sa = 13 − number of odd sites in I
sb = 14 − number of even sites in I
```

Every Q occupies a distinct site of X, the non-H sites with at least two H neighbors. More generally, if a candidate set contains all true Q sites and has exactly the required number on a color, every candidate on that color is forced. A forced Q of H-degree two consumes both H neighbors as chain neighbors, so neither H can take a role lacking a Q bond.

For any candidate set containing all true Q sites, consider its sites of H-degree exactly two. An H touching two or more of these sites requires at least one of them to be unused as Q, since there is no QHQ along the chain. A single unused degree-two candidate covers at most two such conflicts, both on the opposite color. Thus on either color the number of conflicting H sites is at most twice the number of surplus opposite-color candidates.

## First predicate, by BF_NEED number

### Checks 0–5, boundary budgets and available bonds

An H in `R` has H-degree three. It can have a P chain neighbor only at its unique non-H neighbor. Group the R sites by this neighbor. A group of size r has at least max(0, r − 2) plain members, since even a Q can bond to at most two H. The groups are disjoint. A triple contributes one required plain H and a quadruple contributes two, exactly the sum of the `triple` and `quad` indicators. Subtract these requirements from the opposite-color plain budgets to obtain `da` and `db`. A negative remainder is impossible.

If the remainder on a color is zero, every group there realizes its minimum number of plain members. Its non-H neighbor must bond to exactly min(r, 2) group members. Thus an H of degree at most two cannot use such a position as its ordinary P when r is at least one, nor as its Q when r is at least two. These are precisely the exclusions in `plow` and `qlow`. The mask `N` still contains all H with Q bonds, ten odd and eight even. The X counts, degree-two conflict bound, and mask `forced` follow from the shared necessities.

The complement `free` excludes H and forced Q. Each actual ordinary P bonded to H belongs to `free & near(free)`. Every H with both kinds of P has H-degree at most two, belongs to N, and has an allowed ordinary P. Hence `U` covers 7, 86, 97. The mask `must` contains H neighbors of forced degree-two Q sites. Removing those from the ordinary-P-only mask `P` is justified. Its degree-three branch needs an ordinary P and its lower-degree branch additionally respects `plow`. The five odd and five even ordinary-P-only H indices survive.

### Checks 6–13, H pairs and two-P bridges

All actual plain H belong to `plain`, because I is included and a plain boundary site requires positive slack on its color and cannot belong to `must`. The pair 56, 57 is covered by `D = N & near(N)`.

Consider `W`, the boundary H outside U and away from I. Directly from the sequence every such H is in at least one of these groups.

- A plain boundary H.
- An H with a plain H chain neighbor. That neighbor must be on the boundary because W is away from I.
- One of 9, 10, 26, 27, 32, 33, 36, 37, 56, 57.

The last group contributes at most five of either color. Each opposite-color plain boundary site has at most two chain neighbors. This proves the upper bounds 5 + sa + 2sb and 5 + sb + 2sa. Removing D also removes 56 and 57 from the possible last group, reducing both constants to four.

The following smaller roles follow by taking one chain step.

| Mask | Required indices |
|---|---|
| `NP` | 9, 26, 37 |
| `PN` | 10, 27, 36 |
| `PP` | 32, 33 |
| `low` | 18, 20, 24, 39, 43, 45, 54, 59, 88, 99 |
| `P & near(plain)` | 16, 65, 77, 83, 90 |

These roles, U, D and plain cover all H. U, D, NP and low cover every Q-bonded H. The ordinary P pairs 84–85 and 34–35 are in `gap`, with each adjacent to another gap member. Their endpoints 83 and 86, 33 and 36 therefore lie in `end` with the indicated colors and H roles.

### Checks 14–22, Q positions and role refinement

The first predicate groups Q sites into five masks. Each true center has distinct neighbors of the indicated types.

| Mask | Q indices | Neighbor masks |
|---|---|---|
| `Q8` | 8 | U, NP |
| `Q19` | 19, 44 | low, low |
| `Q25` | 25, 38 | low, NP |
| `Q55` | 55, 58 | low, D |
| `Q87` | 87, 98 | low, U |

Each two-index row has one Q of each color. Counting the union gives at least four odd and five even sites. Intersecting U, low, NP and D with neighbors of their indicated Q masks preserves their true indices as `solo`, `LQ`, `OQ` and `DQ`. Both 56 and 57 survive the additional mutual adjacency test. LQ has at least five of each color and OQ at least two odd and one even. Their union with solo and DQ, called `via`, contains every H bonded to Q. Applying the forced degree-two rule again to the refined Q union places all of `force` inside via.

Removing force from P preserves the ordinary-P-only H roles. The groups `o1`, `o2`, `o3` cover 10, 27, 36 by association with OQ, then 32, 33 by mutual adjacency, then 16, 65, 77, 83, 90 by association with plain H. The color counts and the union test now follow directly.

### Checks 23–27, longer sequence fragments

The operation `hp2(x,y)` retains every x endpoint joined to a y endpoint by two ordinary P sites. Both intermediate sites lie in `f1`. The remaining expressions follow the actual numbered fragments below, taking unions of candidates and requiring the indicated consecutive adjacencies.

| Check | Fragment and supported roles |
|---|---|
| 23 | 83–90 follows o3, P, P, solo, Q87, LQ, plain, o3. H89 has distinct H88 and H90 neighbors. |
| 24 | 32–38 follows o2, o2, P, P, o1, OQ, Q25. Restricting the bridge in both directions retains H33 and H36. |
| 25 | 16–27 follows o3, plain, LQ, Q19, LQ, three plain H, LQ, Q25, OQ, o1. The center H22 sees distinct H21 and H23. |
| 26 | 36–44 follows o1, OQ, Q25, LQ, three plain H, LQ, Q19. H41 sees distinct H40 and H42. |
| 27 | The pairs of actual positions (9, 37), (36, 10), (27, 33) each require two distinct sites. H9 is adjacent to Q8, H26 to Q25, H27 to H26, and H10 to H9. |

Here P in the fragment table means an ordinary polar residue. The numbered Q masks in this predicate can cover more than one Q index, as listed above. Every parity restriction agrees with the displayed indices. A test that allows a candidate to use inconsistent supporting paths may retain extra boards, which is safe for this one-sided claim.

## Second predicate, m6::passA

### Candidate roles and repeated Q refinement

Start each pass with the invariant that X contains every actual Q site. The initial set follows from the two H neighbors of each Q. On each color, a deficit makes placement impossible and equality forces all candidates there. The mask `omit` retains every H without a Q bond after removing H neighbors of forced degree-two centers. In this predicate `P` is the complement of H and the required Q sites. The mask `ext` contains every H adjacent along the chain to an ordinary P, because a second ordinary P follows in that direction.

The following masks contain the indicated actual roles.

| Mask | Required role |
|---|---|
| `S` | H with two different P bonds, hence H-degree at most two, adjacent to X and supported by ext |
| `F` | H with a Q bond and an H bond |
| `R` | H with an ordinary P bond and an H bond |
| `U` | Plain H with two H bonds |
| `T` | Even terminal H100 with an H bond |

A boundary plain H can occur only where the plain count exceeds the interior count on that color. This justifies the factor `I | sl` for U and T. Juxtaposed letters indicate an adjacency requirement in the written order. For example `FUR` covers an F next to a U which is next to an R. The mask `bridgeS` covers H86 through P85, P84 and H83 in RU. The mask `bridgeR` covers H36 through P35, P34 and H33 in RR.

Each row below explains one Q test. The central Q has the color of its index. Its two actual neighbors are distinct, which validates `both` or `two`.

| Center | First neighbor and support | Second neighbor and support |
|---|---|---|
| 8 | H7 in S | H9 in FR through H10 |
| 19 | H18 in FUR through H17 and H16 | H20 in FU through H21 |
| 25 | H24 in FU through H23 | H26 in FR through H27 |
| 38 | H37 in F next to H36 in bridgeR | H39 in FU through H40 |
| 44 | H43 in FU through H42 | H45 in FU through H46 |
| 55 | H54 in FU through H53 | H56 in FF through H57 |
| 58 | H57 in FF through H56 | H59 in FU through H60 |
| 87 | H86 in bridgeS | H88 in FUR through H89 and H90 |
| 98 | H97 in S | H99 in F adjacent to H100 in T |

Thus each individual mask is nonempty. Every tested union of two, three, four or five Q masks contains at least that many sites by injectivity. Replacing X by the union `usable` preserves the invariant. Stopping the refinement after at most three passes can leave extra candidates. The degree-two conflict bound applies to the final usable set for the same reason as in the first predicate.

### H refinement

The mask `solos` covers H86 by the supported Q87 bridge and H7, H97 by Q8 or Q98. The mask `flank` covers each H with a Q and an H chain neighbor as follows.

| Term | H indices |
|---|---|
| `f9`, `f26`, `f37` | 9, 26, 37 respectively |
| `ff` | 56, 57 |
| `fu` | 18, 20, 24, 39, 43, 45, 54, 59, 88 |
| `f99` | 99 |

The mask `regular` covers the ten ordinary-P-only H indices. The first term covers H10, H27, H36, the RR pair covers H32, H33 and RU covers H16, H65, H77, H83, H90. These masks together with U and T cover all H. The lower bounds for the unions follow from the role table. The Q-bonded H count is 10 odd and 8 even, the ordinary-P-bonded H count is 7 odd and 6 even, and the combined count is 15 odd and 13 even. Also H9 and H37 are distinct, two odd H belong to solos, and H32 and H33 require RR.

### Domain filtering

The retained intervals are 7–10, 16–27, 32–65, 77–90 and 97–100. Their 68 indices consist of the 55 H, all nine Q, and ordinary P34, P35, P84, P85. The domain assignments cover every retained index exactly once before the checkerboard restriction. Every actual site belongs to the initial domain for its chain index, including the four explicit P sites. The omitted ordinary P stretches impose no further tests here.

Assume each current domain contains its actual site. Each forward or backward neighbor intersection preserves that site, since the actual adjacent residue remains in its own domain. At an internal index, its two chain neighbors occupy two distinct positions, so the test against `two` of their union also preserves the center.

The remaining operations preserve the same invariant.

- A domain containing a single site forces that position. Two singletons at the same site violate injectivity. The union of singleton sites may be removed from all other nonsingleton domains.
- The masks `once` and `twice` collect sites supported by at least one and at least two distinct domains, respectively. Each H site must be occupied by one of the retained indices. An uncovered H site is impossible.
- Each H site outside `twice` must be used by its sole supporting index. Two such H sites in one domain are impossible. One such site forces the domain to that site.

The loop may stop early or after four rounds. This only limits the strength of propagation. Every rejected case contradicts the existence of an actual walk by the invariant.

## Reproducibility and limits

An independent positive-control harness, `check_filters.cpp`, recomputed injectivity and contacts for 22,788 walk records, including the 48-contact witness. It tested all eight square symmetries and all horizontal translations fitting the 11-column envelope, discarding representations exceeding 22 rows. Both frozen predicates accepted all 51,772 distinct resulting row vectors. The included walk sample has repeated records. This is a regression check in addition to the reasoning above.

The code requires a compiler and processor supporting the AVX-512 operations used by the headers. For parallel runs keep the optional `BF_RECORD` instrumentation disabled. Its shared diagnostic counters have unsynchronized increments. The ordinary predicate builds do not write to these counters.

No false rejection was found in these two predicates under the stated assumptions. This audit supplies neither an exhaustive coverage certificate nor a formal Lean verification of the benchmark.
