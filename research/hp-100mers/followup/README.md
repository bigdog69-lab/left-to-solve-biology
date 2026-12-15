# Development of the 49-contact search

The [round two report](../round2/README.md) supersedes this development log. The completed run uses the graph generator and the general filter in this directory, plus a new scanner. The notes below describe the earlier pilot. None of its results are needed for the upper bound of 49 on S100a or the exact S100b result. A negative partial run cannot exclude 49.

## Row count

The count-only code uses the same row recurrence as the main 10-column generator. It reserves 22 low bits for each cached multiplicity. Counts too large for that field are returned without caching. Exact key matching uses 19 bits of colored state and up to 23 bits of uncolored state. The uncolored table has 2,109,203 entries. The 64-bit path sum is safe because each prefix count is bounded by the total and the independent graph reader checks the resulting graph using a 128-bit sum.

For S100a at p ≤ 22 the root count is 446,006,231,418. The p ≤ 21 paths are a subset with the same starting phase and strip. The difference is 434,193,753,394 p = 22 paths before symmetry and other checks. None of these counts represents distinct walks. See `../logs/count49.txt`.

## Development runner

Compile in an empty working directory with the same hardware as the main replay. Let ROOT be the path of the extracted folder. The optional count-only run is separate from the graph builder.

```bash
g++ -std=gnu++17 -O3 -march=native "$ROOT/followup/count49.cpp" -o count49
./count49
g++ -std=gnu++17 -O3 -march=native "$ROOT/followup/narrow.cpp" -o narrow
g++ -std=gnu++17 -O3 -march=native -fopenmp -DAFILT "$ROOT/followup/scan49.cpp" -o scan49
./narrow 1 22
./scan49 1 22 8 0 1000
```

The last two arguments give the first job and exclusive end. Omitting both requests all jobs. Reuse the same graph, source and executable for every shard. The order is deterministic. The scanner skips p < 22 because that case was completed separately. It prints any walk found with the word SOLUTION. Validate any such walk independently using the Python scorer. See the [source review](../round2/narrow.md) for the filters used by the completed replay.

## Local replacement checks

The two optional local searches start at the published walks. Only coordinates inside one contiguous index interval may move. A short replacement is covered by a longer interval containing it. In any partially assigned grid line, deleting the unknown cells gives a lower bound on its final number of H runs. Neither filling a site between two known H nor any other insertion can decrease that run count. This gives the perimeter pruning used here. The local S100a output reports zero unfinished 45-site windows. The local S100b search exhausted every 47-site window. They impose no restriction on folds with differences spanning longer intervals.

```bash
g++ -std=gnu++17 -O3 -march=native "$ROOT/followup/window45.cpp" -o w45
./w45 45 120000000
g++ -std=gnu++17 -O3 -march=native "$ROOT/followup/window47.cpp" -o w47
./w47 47
```

## Coverage of the development run

The generator and independent graph reader agree on 446,006,231,418 paths. Jobs 0 through 3,999 of 2,797,363 were run with eight threads on GCC 14.2.0. The scanner visited 586,319,479 paths and found no walk. This covers only a small fraction of the remaining search. The job order is shuffled deterministically, and job sizes differ. A timing extrapolation from this sample would be unreliable. The complete run is recorded separately in [round two](../round2/logs/).
