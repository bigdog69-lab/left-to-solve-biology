# Connected H boxes exactly seven columns wide

This is a separate calculation at the full half-perimeter limit of 22. A layout reaching 49 contacts must lie at or below this limit. This search tests the connected case only. Its result combines with the earlier [width-six check](../../s100a-optimized/width6/README.md) and the separate [disconnected-case check](../../docs/disconnected.md). It makes no assertion about wider boxes.

Use the [earlier coverage argument](../../s100a-optimized/candidate/README.md) for the narrow search and the [two inequalities across the cut](../candidate/README.md) for the additional tests. This program uses the earlier half scoring and general late propagation. It includes the four-position refinement. All survivors require exact placement of the entire chain, including the ordinary P positions.

## Width and reflections

Put the shorter side horizontally. Each isolated P flanked by H lies in the H box. Its 64 marked sites require height at least 10, and the perimeter bound gives height at most 15. Transposition ties cannot occur.

The generator uses an eight-column frame, then keeps only halves with the highest column empty. The full geometry check requires the union to reach column six, numbering from zero, and the cut requires the union to reach column zero. Thus the resulting width is exactly seven. The later row arithmetic is zero-padded to ten columns.

Choose the horizontal image minimizing the pair of bottom and top row masks lexicographically. Its bottom mask t satisfies t ≤ rev₇(t), so it also satisfies t ≤ rev₈(t) = 2 rev₇(t). The lower half passes both the eight-column generation check and the seven-column comparison in the bucket loader. Before removing the eighth column, the upper half restores reflections in the eight-column frame, interchanging checkerboard colors since the frame width is even. This restores every upper half that the original eight-column comparison may have excluded. Both checkerboard phases and the original vertical tie tests remain in force.

## Replay and accounting

The [census](census.txt) measures pairs before scoring and before the final exact-width check. It therefore includes pairs whose union is narrower than seven. The [job driver](replay.py) assigns each group once by a deterministic largest-first rule. Each job builds every group key, checks that the set equals the census and processes its own assigned entries. It writes its completion marker only after final batches have been flushed. The [audit](audit.txt) checks program hashes, individual and total counts, exact assignment and completion of every job.

Run in a fresh copy of this directory with Python 3.12, NumPy 2 and assertions enabled. Each recorded job was pinned to one CPU and limited to 2 GiB of address space. Running nine jobs concurrently does not satisfy the project’s single-CPU limit.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -I ../../s100a-python/validation/census.py search.py > census.txt
for j in 0 1 2 3 4 5 6 7 8
do
    python3 -I replay.py "$j" > "job$j.txt" || exit 1
done
python3 -I replay.py audit
```

The equivalent unsplit entry point is `python3 -I search.py`. Both routes deliberately emit no global interval.
