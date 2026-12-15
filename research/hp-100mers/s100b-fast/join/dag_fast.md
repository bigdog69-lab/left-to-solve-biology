# Faster construction of the width-ten S100b graph

This is a specialization of `ref/dag.cpp` for S100b with half-perimeter at
most 22. It produces the same binary graph. It does not change the
mathematical tests or establish the later chain exclusion. Run it in a
fresh working directory, keeping assertions enabled.

```sh
g++ -std=gnu++17 -O3 -march=native dag_fast.cpp -o dag_fast
./dag_fast 0 22
sha256sum dag0-22-10
```

## Changes to the recurrence implementation

The uncolored dynamic program already processes each reachable state
once. It now saves the transitions that were previously generated again
for every colored visit to the same state. The state indices are assigned
in postorder. Each parent appends its buffered edges after its recursive
children finish. For index i the slice starts at `edgeend[i-1]` and ends
immediately before `edgeend[i]`. There is at most one transition per
possible row, so the temporary buffers of 1,024 elements suffice. A
terminal state has an empty slice.

Each transition occupies one 64-bit word. Positions are numbered from
the least significant bit.

| Bits | Meaning | Bound |
|---|---|---:|
| 0–20 | Exact uncolored child index | 1,980,755 |
| 21–30 | Next row in parent coordinates | 1,023 |
| 31 | Child reflection | 1 |
| 32–37 | Remaining H after this row | 56 |
| 38–40 | H in even columns of this row | 5 |
| 41–43 | Newly completed interior H on the first color | 5 |
| 44–46 | Newly completed interior H on the second color | 5 |
| 47–50 | Newly available candidate sites on the first color | 10 |
| 51–54 | Newly available candidate sites on the second color | 10 |

The root is the largest uncolored index and is checked to fit in 21
bits. The two interior counts use the preceding row, so the odd columns
of the preceding row have the first color. A candidate credit can
combine up to five sites from the current row and up to five from the
preceding row. The second count in each pair is the total less the
first count. These are precisely the charges in the original
`successors`. Reflection in width ten cancels the row color swap. Thus
the stored reflection bit selects between preserving the two colors and
swapping them. Zero remaining H leads to the terminal only after all the
incoming checks have succeeded.

The colored search computes surviving children in the original order
and prefetches the corresponding memo slots. Prefetching never supplies
a result. Each recursive call still compares the full 40-bit key. The
temporary zero key used for an exhausted population cannot collide with
a nonterminal key, since all uncolored indices are positive. Increasing
the default memo size to 2²⁶ slots reduces recomputation. Releasing the
uncolored index array before the colored search and reserving output
capacity keep peak memory down. Complete arc-list comparison for
interning and binary serialization are unchanged.

## Reproduction checks

The uncolored stage visits 1,980,755 states and 67,530,299 transitions.
Its root lower bound is 19. The final graph has 2,209,979 entries and
51,629,392 arcs excluding the unused arc at index zero. It represents
179,308,362,334 relaxed row paths.

On the tested x86-64 Linux build, `dag0-22-10` matches the reference
file byte for byte. Layout and tie order may vary across toolchains.
The observed SHA-256 is

```
fa215a8d62f9a1b38b7efc7a4a9c4a6416d705537db8b486492abff367c25527
```
