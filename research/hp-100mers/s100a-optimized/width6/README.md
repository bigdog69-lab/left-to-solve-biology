# Connected layouts with shorter H-box side at most six

This separate calculation asks if 49 or more contacts can occur in this part of S100a. It uses the full half-perimeter limit of 22. The [coverage argument](../candidate/README.md) applies to the narrow stream with the changes below. The [disconnected cases](../../docs/disconnected.md) run separately in the reduced interval checks at their original limit of 22.

Orient the shorter side horizontally. The 55 H and nine isolated P between H occupy 64 distinct marked sites inside the H box. A width of at most six thus requires a height of at least eleven. In particular the two axes cannot tie. The row generator bounds the horizontal dimension by six throughout, including the future area calculation. The later ten-bit arithmetic uses zero-padded masks, the same bit-zero convention and the actual occupied width in its geometry tests.

For true width w at most six, choose a horizontal reflection with bottom mask t at most its true reversal. Then t ≤ rev_w(t) ≤ rev_6(t) since the last reversal shifts the true reversal left by 6 − w bits. This image is available as a lower half. The upper half can still be reflected within the six-column frame. Like ten columns, six columns interchange the two colors under reflection. Both checkerboard phases and the vertical orientation rule are unchanged.

[search.py](search.py) includes the optional count test across a cut and the four-position refinement. The [census](census.txt) lists raw pair counts before scoring. The program in [replay.py](replay.py) assigns whole groups in descending size to the least loaded of six jobs. Each job constructs all the half records, checks all group keys, processes its assigned groups and flushes the final batch before logging completion. The [audit](audit.txt) checks the program hash, job assignments, counts, completion records and exact coverage of the census. Pair counts include repeated representations.

Run from this directory with Python 3.12, NumPy 2 and assertions enabled. The commands below use a fresh copy and run the jobs sequentially. The recorded runs used six separate workers. Each had a 2 GiB address-space limit. The aggregate computation is outside the project’s one-CPU timing test.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -I ../../s100a-python/validation/census.py search.py > census.txt
for j in 0 1 2 3 4 5
do
    python3 -I replay.py "$j" > "job$j.txt" || exit 1
done
python3 -I replay.py audit
```

An alternative single-process replay is `python3 -I search.py`. Only the six-job version was replayed to completion here. Neither version emits a global interval.
