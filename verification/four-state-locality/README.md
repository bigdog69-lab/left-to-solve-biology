# Four-state perfect phylogeny

This package supports the proposed answer **f(4) = 5** for complete, unordered characters on a common finite set of taxa. It combines a Lean 4 proof of the reduction with exhaustive finite computations. The status is a computer-assisted argument for mathematical review. Two explicit finite results remain outside the Lean kernel.

The [Left to Solve problem](https://lefttosolve.com/biology/p/perfect-phylogeny-local-obstructions-four-states) asks both whether the threshold exists and what it is. Its registered numerical contract scores larger minimal obstructions. This package addresses the upper bound and independently checks the known sharp example. It makes no claim to an improved numerical lower bound.

## Verification map

The source is [FourStatePhylogeny.lean](FourStatePhylogeny.lean). Search for the declaration names in the table. The namespace is `Bio.perfect_phylogeny_local_obstructions_four_states`.

| Declaration | What Lean checks |
| --- | --- |
| `sharp` | The explicit six-taxon grid has compatible four-column subfamilies but is incompatible as a whole. |
| `compatible_iff_tree` | Pairwise noncrossing separating cuts and a common tree with connected extensions of all characters are equivalent. |
| `bounded_iff` | Five-locality for arbitrary finite trees is equivalent to the bounded test on 6 through 9 columns and at most twice as many taxa as columns. This equivalence has no computational hypotheses. |
| `eight_full` | The eight-taxon input implies that every column of every minimal five-column obstruction has four observed states. |
| `seven_bound` | With that full-arity property, a first failure on seven columns has at most twelve taxa. |
| `four_state_threshold` | Assuming `EightTest` and `TwelveTest`, five is sufficient and every sufficient threshold is at least five. |
| `Cover.eight_iff`, `Cover.twelve_iff` | Failure of the respective tests is equivalent to the existence of specified minimal covers. |
| `Binary.compute_spec`, `Binary.search_iff` | An executable Lean reference implementation computes the minimal rejection sets, then tests covers in a given pool. |
| `threshold_from_covers` | The two absence-of-cover statements imply the exact tree threshold. |

All reported kernel dependencies are among `propext`, `Classical.choice` and `Quot.sound`. Neither test is postulated as an axiom. They are arguments of the conditional theorem. The bundled finite outputs do not get imported into Lean. The reference code in Lean is suitable for small examples. The full runs use Python and C++17.

## Why the model matches

We represent a rooted tree by the laminar family of its descendant taxon sets, with the entire set at the root and singleton taxa as leaves. Every nonroot cluster has a unique least strict superset as parent. The strict increase toward the root precludes cycles and gives connectivity. `ConnectedClass` requires a common ancestor and both paths to it to have the designated label. This is exactly path connectivity for a nonempty class. Unobserved states are allowed. Taxa originally placed at internal vertices can be moved to new leaves carrying copies of their labels. Pruning unused leaves and suppressing unary segments preserves connectivity.

In one direction, the largest cluster of each colour in a connected extension contains all its leaves. For different colours these clusters are disjoint or nested. In the nested case the inner cluster excludes the other colour's leaves by path connectivity. In the other direction, orient the separating cuts away from an anchor taxon. The resulting clusters are laminar. Fill the disjoint state hulls and then enlarge assigned regions along paths until every vertex has a label. The Lean proof of `compatible_iff_tree` includes this last extension step.

## Reduction

Suppose some five-local family is incompatible. Among the finite choices minimize the number of columns, the number of taxa and then the sum of observed arities. Rows and labels may change during minimization. The resulting table is called a first failure. The bounded conclusion concerns existence of a small counterexample. It does not assert that every original table contains that smaller matrix as a submatrix.

Each column must have two nonsingleton states. For a taxon x join the taxa in every state avoiding x. This graph must be connected, since otherwise one can glue displays of its separate components at x. If x has a mate in every column, deleting any column disconnects the graph by the fork argument. Counting those essential colours forces at least two mates per column. A leaf of a spanning tree can now be removed while keeping connectivity and a mate in every column, contradicting the fork argument on that proper restriction. Thus every taxon needs a singleton occurrence. With k columns this gives at most 2k taxa.

A prescribed singleton merger can work after at most four distinct omissions of other columns. A fixed nontrivial split can be exposed after at most five omissions. The latter uses two smaller marked tables, projecting displays to either side of the split and joining compatible marked displays. For k at least ten, each column therefore needs at least three nonsingleton states. The blocked-state argument uses the four-state bound to prevent a state hull from meeting two state hulls that it misses in taxa. The unblocked argument starts at a minimal nonsingleton class, forces two disjoint crossing states and then a recurrent nontrivial split. Both cases give contradictions. This proves the unconditional finite reduction.

For the sharper bound, a minimal five-column obstruction with a deficient column reduces to eight taxa. If there were more, the other four columns could cover at most eight singleton positions. A remaining private singleton in the deficient column can be completed consistently across all proper tests, contradicting minimality. This is where the first finite test enters. Full arity sharpens the merger bound to three. At eight or nine columns there can be at most one singleton per column, hence at most nine taxa. At six columns the general count gives twelve.

### The seven-column case

The remaining argument uses placement constraints and singleton counts. Suppose there are at least thirteen taxa. Every column has a singleton and at most one has just one. At least twelve taxa occur as singletons exactly once. Choose two such taxa x and y isolated in the same column i. If the exceptional column exists and one of its classes misses at most five taxa, choose both inside that class. This is possible because in that case all thirteen singleton positions are private and at least eight are in the class.

Let A and B be the other states of i. With i and any two further columns retained, each singleton can individually occur on either side of a separating cut of A and B. There are at least four omissions retaining the three columns, while any fixed merger is allowed in at most three. This assertion does not prescribe both placements simultaneously.

Connectivity after avoiding y gives a column for each orientation. Either the states through x and y are distinct and each reaches just one side, or x and y form a pair and another state reaches both sides. Some column distinguishes x and y. In the latter configuration compare against such a distinguishing column. In the former compare columns forcing opposite directions for x.

The key counting step is `traces_meet`. For either supplier, take its two relevant nonsingleton states. At least one supplier has two singletons, so its chosen states miss at most two taxa. If the two unions do not meet outside x and y, the other union has at most four taxa. In that other column there must then be a state missing at most five taxa and avoiding x and y, contradicting the pivot choice. At a common taxon the two required separators would realize all four corners, or one singleton would be forced to a single side. The case split appears in `Pivot.opposite`, `Pivot.along` and `seven_bound`. This reduces the remaining size to twelve without the seven-column rank argument in earlier computer-assisted proposals.

## From a table to a search

Choose a pivot in a column-minimal obstruction. Its deletion has a binary reference display that rejects the pivot. Among characters on that reference display use only those of rank at least the pivot's. For the small check all ranks are equal. For the large check rank counts displaying binary trees. Any minimum-rank pivot works. Renaming states leaves the observed partition unchanged, and relabelling taxa commutes with taking displays.

A binary edge rejects a character exactly when it divides two distinct states. For each pivot-displaying tree take the set of eligible reference columns that it rejects. A minimal obstruction with the pivot removed must hit every one of these sets, each selected column having a private hit. Conversely such a minimal hitting set plus the pivot is an obstruction. The search needs only inclusion-minimal rejection sets. The recursion forms the union of the two child rejections and the incoming edge rejection. A subset stays a subset after every such union. The dual implementation retains inclusion-maximal accepted sets.

The formalization includes binary refinement, the child recurrence, the minimal-cover criterion, preservation of private witnesses, and the reference algorithm. The finite enumeration of representatives, optimized machine code, and its execution are external. The C++ solver lists unordered partitions, removing equivalent state names. A minimal cover cannot include two identical rejection signatures, because neither would have a private witness. Trivial columns never contribute. Thus the partition representation and signature compression preserve the required existence test.

## Finite results

| Test | Exact requirement | Local replay |
| --- | --- | --- |
| EightTest | On eight taxa, five columns with every four compatible and all five incompatible cannot have a deficient first column. | Python checked 11 distinguished-leaf shapes and 11,154 rejected pivots, with a maximum of 54 minimal rejection sets. C++ checked four unrooted shapes and ran 511 nontrivial dual searches. No witness. |
| TwelveTest | On twelve taxa and nine columns, compatibility of every subset of size at most five implies compatibility of the whole. | C++ checked all 37 unrooted shapes, 2,203,493 pivot orbits and 1,916,109 nontrivial cover instances. No minimal cover of size at least five. |

The larger solver searches a stronger range than the five to eight nonpivot columns required by the theorem. Its 37 shape orbits represent 654,729,075 labelled unrooted binary trees. The two cover searches share the preceding enumeration. A separate triangulation program agreed with all 4,736 sampled projection decisions, of which 2,615 were compatible. Those samples are a cross-check. Complete coverage depends on the exhaustive solver. All result fields matched the pinned reference. The optional nine-taxon run also excluded all 73,002 pivot cases over 23 distinguished-leaf shapes.

## Reproduce

Use the [biology checkout at 40df138e](https://github.com/lefttosolve-bio/left-to-solve-biology/tree/40df138ebc9826807c54e5fa3d291dab0bddc7f5) with its dependencies available. It pins Lean 4.33.1 and Mathlib 0df444a3. Run the scripts from this folder.

```bash
bash check-lean.sh /path/to/left-to-solve-biology
python3 -I replay.py --fetch --jobs 4
```

The Lean script builds the single source file in a temporary directory with both implicit-variable options off and warnings treated as errors. It then checks the grid with each of its five possible pivots. The Python script requires Python 3.10 or later and a C++17 compiler. It checks source hashes before running the solvers in a temporary directory. Set the job count to match available resources. Use `--extra` to repeat the nine-leaf checks. Use `--audit` to compare the archived results only. The offline package includes the pinned solver inputs, so it can omit `--fetch`. On GitHub the public package retrieves them from the original contributors using the pinned commits below.

## Sources and credit

- [Habib and To](https://arxiv.org/abs/1105.1109) and [Shutters, Vakati and Fernández-Baca](https://arxiv.org/abs/1205.5779) give the sharpness construction.
- [Wu and Peng](https://doi.org/10.5281/zenodo.24711093) developed the finite-search approach.
- [Jerry1-cell, revision 6 of PR 312](https://github.com/Jerry1-cell/left-to-solve-biology/blob/b67880c07282cfcc116ee66990d2d7070c4daf87/notes/perfect-phylogeny-local-obstructions-four-states/Jerry1-cell-1.md) supplies the main structural ideas, including the large-case argument and placement analysis. The singleton coverage lemma is also credited to npnelson, desk note 2400.
- [ururk, PR 336](https://github.com/ururk/left-to-solve-biology/blob/ec358b20d31422079567710fba68eeebcf33f932/notes/perfect-phylogeny-local-obstructions-four-states/ururk-1.md) supplies the computer-assisted reduction strategy and the Python search, comparison and cross-check scripts. [npnelson, PR 551](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/551) gives a related reduction.
- [retiredrats, pinned solver and reference outputs](https://github.com/retiredrats/left-to-solve-biology/tree/fd18fec2e7eec4db77a4c2b685c00d1553b1c4c1/notes/perfect-phylogeny-local-obstructions-four-states/retiredrats-finite-frontiers) supplies the C++ solver, shape generation and independent checks.

OpenAI Codex assisted bigdog69-lab with the Lean formalization, the direct seven-column reduction above, the replay wrapper and this synthesis. This contribution builds on existing proposed solutions. Priority for the conjectured value or its first proposed proof is not claimed.
