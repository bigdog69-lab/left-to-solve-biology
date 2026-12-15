# S100a with Q19 before pairing

**December 15, 2026. The exact Python attempt [timed out at 600 seconds](validation/runner.txt). The [reduced run](validation/bound.txt) verified the interval [48, 49] in 196.975 seconds locally.** Python rules out 50 or more contacts. The remaining question is whether a walk can make 49. The [earlier C++ calculation](../round2/README.md) gives 48 as the proposed optimum and awaits independent review.

The [Left to Solve problem](https://lefttosolve.com/biology/p/hp-2d-square-benchmark-100mers) asks for a better walk or an optimality certificate. Both programs check the 48-contact witness credited to mrcoven94. For the reduced run, the project runner compared the calculated interval with the [claim](interval/claim.json) and returned status 3. A maintainer would have to decide whether the result answers the problem. The preceding [reduced run](../s100a-families/validation/bound.txt) took 188.383 seconds.

## What changed

Position 19 is the P between H18 and H20. For a half-board with at least 128 potential partners in its class, the [new program](candidate/run.py) tries each possible local position for Q19 and one case covering every position on the opposite side. A single failed half can eliminate many pairings. Two cost fields also carry information about which side can contain Q19. The [proof](candidate/README.md) explains why a valid walk survives and how the program handles the edge of a shortened rectangle.

The program retains the [earlier Q19 split](../s100a-families/candidate/README.md) on fully assembled layouts. It also avoids storing two empty rows in most half-board tests, reuses common masks and removes redundant operations in the later sweeps. The comparisons below separate the effect of the early split from those other changes.

## Measurements

We ran the previous program, the revision and the revision with only the early split disabled on identical samples in one process per sample. The first sample takes every 64th half on each side of all 245 groups. The second takes every eighth half on each side of four dense groups. The samples overlap. CPU time excludes shared sample generation. Represented pairs are combinations in surviving families immediately before individual tests. The packed screen on assembled layouts runs before general refinement and exact placement.

| Sample | Version | Raw pairs | Represented pairs | Layouts assembled | Packed screen survivors | Placements tried | CPU s |
|---|---|---:|---:|---:|---:|---:|---:|
| [All groups](validation/benchmark.txt) | Previous | 35,332,053 | 6,339,112 | 2,171,715 | 17,944 | 25 | 32.843 |
| [All groups](validation/benchmark.txt) | Early split on | 35,332,053 | 6,095,041 | 2,094,775 | 17,932 | 25 | 33.988 |
| [All groups](validation/benchmark.txt) | Early split off | 35,332,053 | 6,339,112 | 2,171,715 | 17,944 | 25 | 28.676 |
| [Four dense groups](validation/dense.txt) | Previous | 239,561,311 | 57,102,637 | 14,743,931 | 147,514 | 234 | 80.238 |
| [Four dense groups](validation/dense.txt) | Early split on | 239,561,311 | 45,916,408 | 12,087,965 | 146,585 | 234 | 82.129 |
| [Four dense groups](validation/dense.txt) | Early split off | 239,561,311 | 57,102,637 | 14,743,931 | 147,514 | 234 | 80.577 |

On the dense sample, enabling the early split reduced nonempty families from 1,567,424 to 1,467,423, represented pairs by 19.6% and assembled layouts by 18.0%. It ran **1.9% slower** than the same code with the split off. On the all-group sample it ran **18.5% slower**. Compared with the preceding program, the revised program ran 2.4% slower on the dense sample and 3.5% slower on the all-group sample. These are single measurements under varying load. None of the final placements succeeded.

The [branch counts](validation/branches.txt) explain the overhead. In the dense sample, 443,252 half entries passed the preliminary tests and met the threshold. They generated 1,316,783 branches. All options failed for 66,045 entries. Another 19,371 allowed only a local Q19, 45,590 allowed only an opposite Q19 and 312,246 still allowed both. A half can be counted in several classes. For 70.4% of those half entries, the search could not yet determine the side containing Q19.

### Full-density comparison

Subsampling lowers the partner count and can change which halves reach the threshold. The [full-group comparison](validation/full_group.txt) therefore used all 193,701 upper and 1,672,366 lower entries of group (38, 19, 9), accounting for 1,763,851,224 raw pairs. It measured from the start of pairing through assembly. It stopped before testing the assembled boards.

| Early split | Nonempty families | Represented pairs | Packed pair passes | Layouts assembled | CPU s through assembly |
|---|---:|---:|---:|---:|---:|
| Off | 812,148 | 399,401,446 | 256,976,301 | 97,631,055 | 53.543 |
| On | 752,911 | 308,530,679 | 200,982,208 | 76,480,791 | 70.584 |

The early split reduced assembled layouts by 21.7% and was 31.8% slower through this stage. The additional 17.041 CPU seconds would be recovered if later tests saved an average of 0.806 microseconds per avoided layout. We did not measure those later tests for the full group. The early split needs a cheaper way to reject branches if it is to help consistently.

### Q19 after assembly

A [separate test](validation/late_split.txt) turned off only the later split on two fixed samples from the earlier regression suite. On 331,122 square layouts the later split reduced the number needing general refinement from 9,149 to 472. On 450,610 narrow layouts it reduced that number from 10,097 to 1,700. General refinement left identical empty sets in both comparisons. This later split was already present before this round.

## Exhaustive work and remaining gap

The [standalone square test](validation/square.txt) checked the disconnected cases, the witness and all 209,637,697 layouts in the 11 × 11 square. It took **381.947 s wall and 371.088 s CPU**. The [preceding test](../s100a-families/validation/square.txt) took 427.539 s wall and 425.461 s CPU. In both runs, 208,047 layouts passed the packed screen and 1 reached exact placement. The [last captured output](validation/runner-progress.txt) shows the square also finished in the timed attempt. This buffer can lag progress and its last line may be incomplete. The timed attempt returned no interval.

The [offline audit](validation/audit.txt) checked all 10 groups with 36 H sites in the upper half. These six jobs used the [preceding Python program](../s100a-families/candidate/run.py). They covered 8,521,721,719 raw pairs, assembled 435,669,027 layouts and tried 10,077 exact placements. None yielded 49 contacts. The jobs took 2030.817 aggregate CPU seconds.

Together with the [earlier audit](../s100a-families/validation/audit.txt), this covers **156 of 245 complete groups**, representing **30,846,204,798 of 145,036,294,074 raw pairs**. The counts include repeated layouts and overlap the separate width checks. They do not measure a fraction of unique walks or runtime. Connected widths eight through ten with 28 through 35 upper H sites remain partly open in Python. The timed runner receives no credit for the offline work.

## Controls and reproduction

The [combined tests](validation/controls.txt) check the witness, placement, half scores, joining, symmetries and propagation. More targeted tests cover the changes.

- The [scaled costs and census](validation/anchor.txt) passed 364,620 valid-cut checks and a direct enumeration of 5,308,416 combinations. The test repeats a valid partner 127, 128 and 129 times on each side to check counts at the threshold.
- A [walk-based check](validation/witness.txt) retained the actual Q19 branch 25,953 times, including 13,001 local and 12,952 opposite cases. It checked 2,439,582 position domains on sampled walks with possible repetitions.
- The [explicit boundary calculation](validation/fringe.txt) matched all decisions and costs on 40,960 half entries. The [packed mask check](validation/domains19.txt) compared 642,855 intermediate domain sets on selected frames. The [late split test](validation/split.txt) checked 48,521 branches and the fallback above the split limit.

These tests look for implementation errors. They cannot establish exhaustive coverage of the unsolved part.

The [reduced program](interval/run.py) uses the same logic with a half-perimeter limit of 21. A walk with at least 50 contacts would need half-perimeter at most 71 − 50 = 21. For connected marked sites (H and the intervening Q sites), an 11 × 11 bounding box costs at least 22, so this square can be omitted in the reduced run.

Run from this directory in a checkout of the research branch under Linux with Python 3.12, NumPy 2 and assertions enabled. Choose an available CPU. The late split test reconstructs its two regression samples by default. The six offline jobs can be run separately. The loop replaces their logs, so use a scratch checkout or omit the loop to audit the recorded results.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cpu=0
taskset -c "$cpu" python3 -I validation/check_split.py candidate/run.py
for t in controls check_anchor check_witness check_fringe check_domains19 late_split branches benchmark dense full_group square
do
    taskset -c "$cpu" python3 -I "validation/$t.py" || exit 1
done
for j in 0 1 2 3 4 5
do
    taskset -c "$cpu" python3 -I -u validation/upper36.py "$j" > "validation/upper36-$j.txt" || exit 1
done
python3 -I validation/audit.py
```

The full check used the [project runner](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/40df138ebc9826807c54e5fa3d291dab0bddc7f5/tools/biology_run.sh) at the linked commit. Both local runner tests used Python 3.12.16, NumPy 2.3.5, one CPU, a 2 GiB address-space limit and the default 600-second timeout in unshare mode. This is a local environment. The project's Docker image pins NumPy 2.2.6. Several other CPU-bound tasks ran concurrently on the same machine, so timings can vary. The interval [48, 48] below is the attempted target. Only a complete successful calculation could justify it.

Set `LTS` to the absolute path of that project checkout. The second command invoking the runner uses a reduced target. The numeric exit status 3 means that the claims agree and the problem requires review. An exit for a timeout certifies nothing.

```sh
d=$PWD
work=$(mktemp -d)
cp candidate/run.py "$work/run.py"
printf '%s\n' '{"interval":["48","48"]}' > "$work/claim.json"
python3 -I validation/bound.py "$work/reduced"
cd "$LTS" || exit 1
problem=problems/hp-2d-square-benchmark-100mers.json
export BIOLOGY_SANDBOX=unshare
unset BIOLOGY_TIMEOUT PHYSICS_TIMEOUT
runner="$d/../s100a-optimized/validation/runner.py"
taskset -c "$cpu" prlimit --as=2147483648 python3 -I "$runner" "$work" "$problem"
taskset -c "$cpu" prlimit --as=2147483648 python3 -I "$runner" "$work/reduced" "$problem"
```
