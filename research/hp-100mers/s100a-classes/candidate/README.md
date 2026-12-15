# Why the new screens preserve a valid walk

The [program](run.py) enumerates the same halves and pairs as the [previous version](../../s100a-lookup/candidate/run.py). The [earlier argument](../../s100a-lookup/candidate/README.md) covers the decomposition, pairing, symmetries and earlier screens through its links. Here the changes begin with the screening of assembled boards. All surviving boards still pass to general refinement and then, if necessary, to exact placement with the whole word. See the [test results](../README.md) for the limits of the computation.

Positions are numbered from one. The two parities of chain positions give the two colors of the square grid. A Q is an isolated P between two H letters. An N is an H next to a Q in the chain. Among the remaining H positions, those next to a longer P run are R. The rest are called plain. This assigns H7, H86 and H97 to N. A domain is a set of cells where the corresponding position might occur. Every necessary test must keep the actual cell of each position of any feasible walk.

## Reserving cells for H17 and H89

There are thirteen odd plain H positions. Two of them, H17 and H89, lie between an R and an N. Thus their sites must belong to the mask `mid` of possible odd plain sites with two distinct neighboring supports, one for each role. The relaxed neighbor shifts may include extra sites. A site in the mask `I` of odd H with four H neighbors can only be plain, because no neighboring vacancy is available for a P.

- If exactly eleven sites of `I` lie outside `mid`, they account for every remaining odd plain position. Restrict those eleven positions to those eleven sites.
- If exactly two sites belong to `mid`, H17 and H89 must use both of them. Remove them from the other odd plain domains.

The two special positions keep the original mask. The reduced mask for the other eleven is used for H21, H23, H41, H47, H49, H51, H53, H61, H63, H79 and H81. Every even plain position that asks for two neighbors in this reduced mask has two neighbors on this list. They are H22, H48, H50, H52, H62 and H80. This is why narrowing the shared mask is safe before computing their supports.

## Five even endpoints

There are five even R positions and eight even N positions. The program obtains a joint upper bound on their possible sites before propagating the entire word.

| R position | Necessary connections used to obtain its domain |
| --- | --- |
| 16 | Follow Q19 through H18 and H17 to H16. |
| 90 | Reach H97 from Q98, then cross six ordinary P positions to H90. |
| 10 | Reach H10 via H9 from Q8 and across five P positions from H16. |
| 32 | Reach H27 through H26 from Q25, then cross four P positions. |
| 36 | Continue from H32 through H33 and two P positions. |

Each H step also intersects its earlier role mask. When exactly eight even sites or ten odd sites can neighbor the relevant Q choices, the corresponding N positions use them all. They are unavailable for R positions of that color.

The helper `span` starts with the first P neighbor and an outside state for boundary exits. Each intervening P step alternates the color and applies the same interior and exterior update as the existing packed sweep. The last step enters the target H mask. The two-P bridge uses the same update. The [segment check](../validation/check_spans.py) also tries every simple path of the three longer lengths with both endpoints in each frame, including visits outside the frame. It restricts interior P choices to cells used by the path itself.

All five actual sites must belong to the union of the five domains in the table. All eight even N sites must belong to the even H neighbors of Q choices, the mask `mq`. Self-avoidance therefore requires at least five sites in the first union and at least thirteen in the combined union. Failure of either count eliminates the entire layout before the first sweep.

## During propagation

After the first sweep, apply the same distinctness inequality to each of four sets. Their domain unions must have at least as many cells as positions. Each set consists of interior positions of one parity.

- H79 and H81
- H10, H16 and H90
- Q19, Q25 and Q87
- H16, H18, H20, H24, H26, H86, H88 and H90

The first sweep tracks incoming directions through the singleton P positions and selected H positions 17, 21, 22, 23, 40, 41, 42 and 89 when both adjacent steps qualify. At other H sites it takes the union of the incoming directions. This can admit immediate reversals. It cannot remove the direction used by an actual walk. Later sweeps, Q19 branching, general refinement and exact placement are retained. Skipping the old separate preliminary narrow-board filter also only enlarges the input. The fallback for frames that do not fit the packed words is unchanged.

## Equivalent operations on masks

A row-major site numbered p starting at zero occupies bit floor(p/2) in its color word. All three frames have odd width, so colors alternate in this numbering. Group complete rows in stripes of at most 63 consecutive cells. If the first number in a stripe is q, subtracting floor(q/2) from the bit indices gives values in 0 through 31. Thus each stripe fits both colors in separate 32-bit fields of one 64-bit lookup per row mask. Combine the rows by bitwise union and restore the offset after separating the fields. The frame test bounds all table indices.

The first geometry tests now compute the union of the four shifts and the set covered by two or more shifts together. The latter is the union of both opposite pairs and the intersection of the horizontal and vertical unions. The two helpers retain the earlier distinction between clipped and relaxed shifts. If all available Q sites have exactly two H neighbors, each mandatory Q forces both neighbors to be N. When the Q quota is tight, this forces every neighbor of the surviving Q sites. Otherwise the previously computed forced cells suffice. The separate exclusion of a degree-three H whose only vacancy is a required Q is redundant in this branch. If fewer than 84 percent of boards remain partway through the initial tests, gather the live arrays and retain an index mapping back to the input. This threshold changes storage only.

After the later gather creates independent arrays for individual positions, the role restrictions may be applied in place. For each parity, group the interior H and Q domains as rows with one board per column. Intersect each row after the first with the union of all preceding rows. The union of these intersections contains exactly the sites supported by at least two rows. A mandatory site outside it has at most one possible owner. Restrict that owner to the mandatory sites it alone supports. If several such sites require the same owner there is no solution, so the relaxation is safe.

Reject empty domains. The population of the union of the singleton domains equals the number of singletons exactly when they all occupy different sites. There are only 32 H or Q positions of each parity, so the count fits in an unsigned byte. Clear these sites from the other domains and restore each singleton. This is the same restriction as the earlier sequential check.
