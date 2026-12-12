# Robust positive topological entropy in the space-clamped Hodgkin–Huxley equations

This note addresses the **chaos stretch goal** of [hodgkin-huxley-fold-of-cycles](https://lefttosolve.com/biology/p/hodgkin-huxley-fold-of-cycles). It proves positive topological entropy for the first upward return map and for the **original differential equations in physical time**. The primary problem asks for a nondegenerate fold of periodic orbits near $6.26$ and remains separate.

## Statement

Use the space-clamped 1952 equations at 6.3 °C with constant current density $J$ in µA/cm² and time in ms. Let $u$ be voltage displacement in mV. Write $q(x)=x/(\exp x-1)$ with $q(0)=1$. The state order is $(u,m,n,h)$, the capacitance is 1 µF/cm² and the leak reversal is 10.613 mV. The system is

$$\begin{aligned}
\dot u &= J+120m^3h(115-u)-36n^4(u+12)+0.3(10.613-u),\\
\dot m &= q((25-u)/10)(1-m)-4e^{-u/18}m,\\
\dot n &= q((10-u)/10)(1-n)/10-e^{-u/80}n/8,\\
\dot h &= 0.07e^{-u/20}(1-h)-h/(1+e^{(30-u)/10}).
\end{aligned}$$

Set $J_0=78575827403/10^{10}=7.8575827403$ and $r=1097561494232327/10^{15}=1.097561494232327$. All logarithms below are natural.

**Theorem.** There exists $0<\delta\le 10^{-3}$ such that for every $J$ with $|J-J_0|\le\delta$ the following statements hold.

1. There is a nonempty compact invariant set $K_J\subset(-20,130)\times(0,1)^3$ carrying a jointly continuous flow $\Phi:\mathbb R\times K_J\to K_J$. Each orbit is a complete solution of the displayed system. The vector field is nowhere zero on $K_J$. Any complete solution of the equations with the same initial state agrees with this orbit, even without a prior bound on that solution.
2. There is a finite real rate $H_J$ such that, for **every** $\tau>0$, the time-$\tau$ map of this flow satisfies
   $$h_{\rm top}(\Phi_\tau)=\tau H_J,\qquad H_J\ge\frac{\log r}{16}>0.00581818\ {\rm nats/ms},\qquad \frac{1000 H_J}{\log 2}>8.39386\ {\rm bits/s}.$$
3. The upward section $C_J=\{x\in K_J:u=9/2,\ \dot u>0\}$ is nonempty and compact. The first upward return $P:C_J\to C_J$ is a homeomorphism with a continuous return time strictly between 15 and 19 ms. Any strictly intermediate contact with the section voltage has negative voltage derivative. One has
   $$0<\log r\ \le h_{\rm top}(P)<\infty.$$
   There is a continuous surjection $\pi:C_J\to\{0,1\}^{\mathbb Z}$ with $\pi\circ P^{26}=\sigma\circ\pi$, where $\sigma$ is the full two-sided shift.
4. Every bi-infinite itinerary in the directed graph below occurs along one complete solution, with the specified patch visits at consecutive upward returns. For every point of $K_J$, the proof locates all upward crossings in both time directions.

`StatementTwelve.lean` imports only Mathlib. It defines the equations and the target `HH12.RobustPositiveEntropy`. `HH12.same_equations` identifies the field used in the proof by definitional equality. `HH12.positive_entropy` proves the target without hypotheses, and `HH12.at_center` gives the exact current. `HH12.quantitative` combines the flow, section, coding, finiteness and numerical bounds on a common interval. See `FullDynamics`, `Quantified` and `AllTime` for the component statements. `HH12.section_entropy` and `HH12.binary_factor` specialize to $J_0$. The cover entropy is Mathlib's `Dynamics.coverEntropy`. The result on the invariant set uses the time map on the subtype $K_J$ with the entire subtype as domain.

The interval has no explicit positive numerical lower bound on its radius. In particular this result does **not** assert chaos at precisely $7.86$. It supplies neither a conjugacy nor an attracting-set or typical-initial-condition result. The entropy bound concerns the growth of distinguishable solution histories. It does not measure information transmission or predict a clinical outcome.

## From 17 to 27 crossings

The vertices are the 26 patches numbered 0 through 25. The arrows are $i\to i+1$ for $0\le i<25$, $25\to0$ and $0\to0$. An arrow gives a crossing property. Take **any** continuous path joining the marked opposite faces of the source patch. Some closed subinterval of its parameter has its first upward returns inside the target patch, joining the two marked target faces. The proof bounds the entire closed source strip, although individual launches can miss the target.

`HH11.remaining_iff` reduces this specific graph to the ten missing successor estimates. `HH12.last_ten` supplies those estimates, `HH12.all_edges` concludes `HH26.Tilted`, and `HH12.twenty_seven` checks the cardinality and equality of the list with the directed edge predicate. The name `HH11.pending` in that last statement is the historical list. Every member now has a proof.

The table gives strict bounds at $J_0$. In tilted source coordinates $(\nu,b,c)$ let $(a',b',c')$ be the ordinary inverse target coordinates at the actual first hit. The three thresholds needed are $1/2,1,1$, respectively. The last column bounds deviation from the source's dyadic reference time.

| Edge | $\lvert a'-3\nu/2\rvert$ | $\lvert b'\rvert$ | $\lvert c'\rvert$ | Time error (ps) |
|---|---:|---:|---:|---:|
| 10 → 11 | 0.042640 | 0.297491 | 0.012202 | 1.808 |
| 11 → 12 | 0.042545 | 0.290058 | 0.012198 | 1.755 |
| 12 → 13 | 0.042527 | 0.288030 | 0.012197 | 1.740 |
| 13 → 14 | 0.042523 | 0.287460 | 0.012197 | 1.736 |
| 14 → 15 | 0.042523 | 0.287299 | 0.012197 | 1.735 |
| 15 → 16 | 0.042522 | 0.287253 | 0.012197 | 1.735 |
| 16 → 17 | 0.042521 | 0.287240 | 0.012197 | 1.735 |
| 17 → 18 | 0.042522 | 0.287237 | 0.012197 | 1.735 |
| 18 → 19 | 0.042522 | 0.287236 | 0.012197 | 1.735 |
| 19 → 20 | 0.042521 | 0.287235 | 0.012197 | 1.735 |

`HH9.S10.certificate` through `HH9.S19.certificate` prove the estimates and the first-return assertions for these same launches. The first source takes 254 full steps of $1/16$ ms and a terminal window. Each other source takes 253 such steps and a terminal window. The generator supplies polynomial and matrix data. Lean verifies the enclosures and transmission between windows, including the removable rate singularity at 10 mV, and bounds the signed projections at the actual section time. The narrowest scalar check in the arithmetic audit is for the exponential in the $h$ rate at window 184 of source 11. The rounded-up ratio to its allowance is 0.993130.

## Why the closed graph implies entropy

Strict margins, joint continuity and compactness give one current neighborhood in which **all** arrows persist (`HH9.Stable.interval`). Its size is independent of itinerary length. Repeat the path crossing argument to obtain finite itineraries. Compactness in a product of section patches produces a consistent history indexed by all integers. The invariant section core consists of states having full return histories in the union of patches. This construction allows additional histories. The proof needs only the ones it constructs.

Patch 7 is separated from every other patch by more than $10^{-6}$ in the state metric. Starting at 0, a full tour and 26 self-loops both return to 0 after 26 steps. Only the tour visits 7 at step 7. Testing membership at times $26k+7$ for $k\in\mathbb Z$ gives the continuous, onto binary factor (`HH9.Coding.factor`). This works without disjointness of the other patches.

A stronger entropy bound uses **all** possible marker positions. Any binary word with successive ones at least 26 places apart is realized, extending the word by zeros outside the observation interval. Append a zero to a length-$n$ word, or pad a word of length $\max(n-25,0)$ with zeros and append a one. These give disjoint families at length $n+1$. Since $r^{26}\le r^{25}+1$, induction gives at least $r^n$ distinct length-$n$ words (`HH26.words`). Their trajectories separate at a marked return. The resulting bound on dynamical nets yields $h_{\rm top}(P)\ge\log r$ (`HH9.Stable.entropy_rate`, `HH12.restricted_return`).

## From return indices to physical time

One must compare trajectories at the **same elapsed times** even when their return times differ. The following steps perform that comparison.

* **Complete flow.** Sweep the compact section core along the closed intervals from launch to first return. This compact set is invariant. Existence, uniqueness and the invariant section histories give a jointly continuous time group, with nonvanishing field and exactly the stated upward section (`SweepTwelve`, `AllTimeTwelve`, `PhysicalTwelve`).
* **Matching return numbers.** At least 10 ms into a flight, a point close enough to an upward section state must have less than 1 ms left to its return, and its endpoint must be close to that section state. Otherwise a compactness argument would give an exact earlier upward contact (`gap_dist`). If two previous return times differ by less than 1 ms, the first of the two next returns occurs more than 14 ms into the other flight. Apply the same bound again. Thus uniform closeness during observation keeps corresponding visits synchronized without a growing error (`sync_within`).
* **Time per observed word.** On the graph-coded subsystem a potential $p(i)\in[0,3]$ ms satisfies $T_i+\eta\le 16+p(j)-p(i)$ on every permitted edge $i\to j$. Here $T_i+\eta$ bounds the flight time throughout the common current interval. The offsets cancel in a sum. The $k$th return occurs by $16k+3$ ms, so all observations indexed $0,\ldots,n-1$ fit in $16n$ ms (`Budget.duration`, `fast`). This permits individual flights longer than 16 ms.
* **Fixed sampling.** Uniform continuity on a compact time strip controls each gap between sufficiently close samples. At spacing $\tau>0$, $\lceil16n/\tau\rceil$ samples suffice, including control from the last sample through the endpoint. The separated-set argument and the growth-rate comparison with this ceiling give $h_{\rm top}(\Phi_\tau)\ge(\tau/16)\log r$ (`flow_lower`). Comparing two arbitrary positive sampling intervals in both directions gives the exact linear scaling (`clock_scale`).
* **Finite bounds.** A Lipschitz estimate on a one-millisecond step and a four-dimensional grid bound the exponential growth of separated sets from above (`finite_tick`). The comparison using 19 ms on the entire core then bounds the section entropy from above (`return_finite`). `AllTime.rate` proves both decimal inequalities using explicit bounds on logarithms.

## Reproduction

Use Python 3.12, Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The Python scripts use the standard library. Build Mathlib first. A partial Mathlib build must include `Mathlib.Dynamics.TopologicalEntropy.Semiconj`. The kit has four directories, `r9`, `round10`, `round11` and `round12`. The standalone source appendix supplies an extractor for rebuilding these inputs from the raw notes. Set `KIT` to their absolute parent path and `WORK` to a fresh absolute directory name. Run from the built Mathlib checkout.

```sh
lake env python3 -I "$KIT/round12/check12.py" "$KIT/r9" "$KIT/round10" "$KIT/round11" "$WORK" --all
python3 -I "$KIT/round12/num/audit12.py" "$KIT/r9" "$WORK/formal"
```

The first command reconstructs the 950 earlier modules, generates 830 new flight modules and copies the 17 new handwritten modules. It checks all 1,797 source hashes, compiles with warnings as errors and replays all modules with `leanchecker`. Omit `--all` to replay only the 847 new modules after compiling everything. Use `--stage-only` for reconstruction and source checks alone. Use `--resume` only with a trusted interrupted build. `JOBS` controls compilation concurrency. Allow space for about 10 GB of compiled proof objects in addition to the Lean and Mathlib installation.

The local verification combined the previously checked modules with fresh compilation and separate kernel replay of the 847 additions. The final axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The second command independently audits the new arithmetic using 2,541 windows, 2,531 links and 40,656 residuals in each of three families. It rejects 200 targeted mutations and 53,916 smaller positive degree choices under the specified endpoint-preserving truncation rule. These tests check the numerical data and do not enter the logical assumptions of the theorem.

The coordinates derive from [Chase Hendrick's hh-dynamics](https://github.com/ChaseHendrick/hh-dynamics/tree/7c19e93d2c24bfd289e62b82dcbe0047a17dfe5e), copyright 2026 Chase Hendrick, Apache-2.0. See `r9/full/NOTICE.txt`. This work extends [#287](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/287), [#292](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/292), [#297](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/297) and [#304](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/304).
