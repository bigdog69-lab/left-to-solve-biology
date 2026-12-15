# Independent S100b row counts

This is a reproducibility check on two parts of the S100b search. It
uses Python and NumPy only. No compiler, graph files or precalculated
frontiers are required. Keep assertions enabled.

```sh
export OPENBLAS_NUM_THREADS=1
python3 -I test_rows.py
python3 -I row_count.py 10
python3 -I row_count.py 11
```

## Scope

These are counts of **relaxed row paths** before the symmetry, geometry,
sequence and chain-placement checks. In particular, the width-11 count is
for paths through that graph before requiring an actual 11 by 11 box.
A single board can give multiple row paths. The two totals should not be
added to estimate the number of distinct boards or folds. Reproducing
both totals does not verify that no higher-scoring walk exists. These
scripts are diagnostic tools and do not serve as an evidence submission.

## Measurements

Measured locally on Linux with Python 3.12 and NumPy 2.3.5 in separate
single-thread runs. The times are process CPU seconds measured after
imports, with peak resident memory in MiB from Linux getrusage. These
are local measurements, not results from the project's runner.

| Strip width | Uncolored states | Colored states processed | Relaxed paths | CPU seconds | Peak MiB |
|---|---:|---:|---:|---:|---:|
| 10 | 1,980,755 | 26,780,400 | 179,308,362,334 | 144.205 | 536 |
| 11 | 417,325 | 7,767,811 | 98,939,939,182 | 33.484 | 291 |

The test program checks 20,036 deterministic row pairs at each width
against a direct set-based implementation. It also checks key packing,
merging of counts and rejection of an overflowing sum. Each full run
asserts equality to the corresponding published row-graph total.

## Recurrence

The square lattice instance has 56 H sites, of which 28 lie on each
checkerboard color. There are 39 consecutive HH pairs. With C extra H
contacts the half-perimeter of H is 2 × 56 − 39 − C = 73 − C. Thus C at
least 51 requires half-perimeter at most 22. The eight P sites between
two H sites are called Q. Each must occupy an empty square with at least
two H neighbors, called a candidate. Four Q are required on each color.
An H surrounded by H must be one of the 13 H sites per color that have no
chain P neighbor.

The two row graphs concern the connected H plus Q case. The corresponding
disconnected case requires its own proof. The connected union has no
empty internal row. An H-free row must contain Q, which then needs an H
above and below, so the graph prohibits adjacent H-free rows. Adding Q
never increases half-perimeter and never changes the bounding box. Thus
the sum of its dimensions is at most 22. Orienting the shorter side
horizontally leaves widths up to ten, plus the 11 by 11 case.

In the square case the half-perimeter of H plus Q is exactly 22. Equality
requires one interval in each row and column. Every Q has exactly two H
neighbors and no Q neighbor. A gap between H sites in a row is then one
isolated Q without vertical H or Q neighbors. Two such gaps two columns
apart would use the same H in a QHQ chain, which this sequence lacks.
The width-11 graph applies these local gap tests. It still admits some
paths which violate global box constraints.

Write x for the previous row and y for the next, both encoded as masks.
The cost of y counts its horizontal runs plus the H sites absent in x.
Summing over rows counts every horizontal and vertical run once. Given
k H in the current row and budget d, any suffix with j nonempty rows
contains at most j × min(width, k + d − j) H. This bounds the population
reachable under that budget.

A pending mask tracks positions whose status depends on the next row.
These are H with three known H neighbors and empty sites with one known
H neighbor. Any other empty site already touching two H is booked
immediately as a candidate. Reflection identifies equivalent pending
states. The first pass records reachable states. A reverse pass minimizes
the number of future surrounded H subject to each possible candidate
deficit. This lower bound ignores colors. A third pass propagates exact
prefix multiplicities and color-specific H, candidate and interior
quotas, rejecting transitions that fail either the colored quotas or the
lower bound. Switching rows interchanges the two colors. Reflection also
interchanges them if and only if the strip has even width.

Each nonempty extension decreases the H population remaining. A single
empty extension leaves that population unchanged and must be followed by
a nonempty row. Processing the states in this order is acyclic. Equal
packed keys are grouped by literal equality. A conservative product
bound checks each uint64 group reduction for overflow. The final total
is a Python integer. Reflections merge equivalent states while retaining
all prefix multiplicities.
