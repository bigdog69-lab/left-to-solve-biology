# Checking the finite graph exclusions

The graph lemmas reduce a hypothetical minimal counterexample to Boolean constraints. The first parameter is the number of vertices. The second counts vertices with no outgoing positive arc. For each pair, the graph proof builds an assignment to the literals and proves that it satisfies every seed clause. A separate theorem rules out any assignment satisfying every seed. The two theorems together exclude the pair.

| Pair | Unsatisfiability module | Seed clauses | Derived masks | Binary resolutions |
|---|---|---:|---:|---:|
| 9, 3 | Unsat | 2,468 | 3,828 | 125,926 |
| 10, 3 | TenTriUnsat | 5,661 | 13,067 | 494,455 |
| 10, 4 | TenQuadUnsat | 9,231 | 45,021 | 1,277,646 |
| 11, 3 | ElevenTriUnsat | 4,177 | 7,693 | 333,392 |
| 11, 4 | ElevenQuadUnsat | 13,640 | 116,656 | 6,032,690 |
| 11, 5 | ElevenFiveUnsat | 30,202 | 538,937 | 49,517,594 |

The table counts instructions in the supplied Lean sources. These six certificates contain 57,781,703 binary resolutions. The separate proof of the five-coordinate Boolean theorem uses another 1,382,621.

## The inference rule

Each clause is a natural number. Bit 2i represents the literal assigning false to variable i. Bit 2i + 1 represents the literal assigning true. The predicate `Resolution.Yes t c` states that the assignment t satisfies at least one literal of c.

Given two satisfied clauses, toggle bit p of the first and bit p xor 1 of the second, then take the bitwise union. The result is satisfied. A witness for the first premise still works unless that witness is exactly p. In that case its complement cannot witness the second premise, so a witness for the second premise survives. This argument proves `Resolution.res` for every choice of p, including choices that would insert extra bits.

The proposition `Resolution.Span seeds db i j` says that if the seeds hold, validity of all rows before i implies validity of all rows before j. Each record either copies a seed or starts from a previous row and performs a sequence of resolutions with earlier rows. The checker proves that the computed mask equals the stored mask. An unavailable parent index redirects to row zero, whose clause is a tautology. The proof uses `Resolution.fuse` to compose consecutive spans. The final mask is zero, which no assignment can satisfy.

## How the larger certificates fit

The first four pairs use 18-bit parent indices and 16-bit pivot indices. The fifth pair uses the same layout with a faster interpreter. The equivalence proofs in `QuickResolution` reduce its correctness to `Resolution.checkpoint`.

The last pair uses 20-bit parent indices and computes a pivot from the two masks. The computation looks for a literal of the first mask whose complement appears in the second. It isolates the lowest set bit of the candidate mask. In `ImplicitPivot`, Lean proves this value is either zero or a power of two. If it is zero, the operation simply takes the union. Otherwise reduction modulo three determines whether the exponent is even, so multiplying or dividing by two toggles its parity and selects the complementary bit. The proof of `AutoPivot.sound` uses `Resolution.res` in this case. It requires no correctness assumption about the candidate search. The theorem `WideResolution.verified` then proves the prefix invariant for this instruction format.

Long masks have a compressed numeral notation in `SparseMask`. Its elaborator emits an ordinary natural number literal. Infrequently used clauses can instead be reconstructed from packed 14-bit literal positions. More frequently used binary and ternary seed clauses have a fast lookup table whose agreement with the original seeds is checked by `ElevenFiveSAT.fastSeedEq`. These choices affect lookup cost. All stored masks remain subject to the same validation.

## Replaying

The Lean files include every instruction needed to check the certificates. The SAT solver, its trace and the Python search utilities are unnecessary for replay. To check the last unsatisfiability proof by itself, use the pinned Lean toolchain with the command below.

```
python3 -I replay.py -j 2 ElevenFiveUnsat
```

The top-level dimension theorem also requires the graph lemmas that justify the seeds. A successful replay of an unsatisfiability module alone establishes precisely the impossibility of satisfying its seeds.
