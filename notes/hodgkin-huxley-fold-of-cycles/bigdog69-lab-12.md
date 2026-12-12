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

## Extracting the Round 12 sources

Save [the pinned Round 5 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/57fc0f28c803768bbd9a9071d11a893dcdf441b5/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-5.md), [the pinned Round 6 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/1241da58bc56a90627db06f5f3de34b2fa7adf78/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-6.md), [the pinned Round 7 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/1c5af8d6cbe328bd1e90af3365bce68b824b5a3c/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-7.md), [the pinned Round 8 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/e96d60d22f869cca08f6cd73df36adb7f13c6837/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-8.md), [the pinned Round 9 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/815b5011fc0095238af4a1c9418e386ee57e9afe/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-9.md), [the pinned Round 10 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/b9ae20975269eb81bd3a6f1507e2b0b3016ab977/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-10.md), [the pinned Round 11 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/e21cae0bbf0a6e6faf8ee4079efc0af1238de8c2/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-11.md) and this standalone raw note as `R5.md` through `R12.md`. Preserve the UTF-8 bytes. Save the extractor below as `extract12.py`. Run `python3 -I extract12.py R5.md R6.md R7.md R8.md R9.md R10.md R11.md R12.md kit`. It writes `kit/r9`, `kit/round10`, `kit/round11` and `kit/round12`. Inspect the sources before running the reproduction commands.

```python
"""Copy the eight raw notes to the paths passed below. This runs no extracted code."""
from pathlib import Path
from hashlib import sha256
import re, sys
r5,r6,r7,r8,r9,r10,r11,r12,root = map(Path,sys.argv[1:])
sha = lambda buf: sha256(buf).hexdigest()
pins = ('603d1028b056e4e4e1fabbe281200d9aeb03ec903a79d240c785198239c5d3e5',
        'f46e9924a125bdb25206f5f6f343899bda80c8d855bfae991e3f534f5eb6a554',
        '4a1d31ecc7e0f1dd30f469fc9b807f1acbf435704dc6a983109eb6485a8e81ca',
        '30dac0563819a6f5fd28123cf6ae146b033414b5ddfd7bd7d8046b0e7e8d7644',
        'f879609c2defa0ded77d64315ff805a8b87528e15468bfeccc65d8f1c6f4ff14',
        '150974e403cdafcd4f5651deab62d1abe585fc4ac09ba587f00140eccc7a81eb',
        '5f9edda8c6d4fbf5262f760a54b8e0a119c917094d2b9c1ae04c941eaafef219')
if tuple(sha(p.read_bytes()) for p in (r5,r6,r7,r8,r9,r10,r11)) != pins:
    raise ValueError('check the pinned raw notes')
root.mkdir()
old, new, latest = root/'r9', root/'round10', root/'round11'
current = root/'round12'
safe = rb'(?:[a-z]+/)?[A-Za-z0-9_][A-Za-z0-9_.-]*'
def blocks(path,tag):
    data = path.read_bytes()
    rx = rb'(?m)^<!-- R'+str(tag).encode()+rb' ('+safe+rb') (\d+) ([0-9a-f]{64}) -->\n'
    for m in re.finditer(rx,data):
        buf = data[m.end():m.end()+int(m[2])]
        name = m[1].decode()
        if sha(buf) != m[3].decode():
            raise ValueError(name)
        yield name,buf
def put(folder,name,buf):
    path = folder/name
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as f:
        f.write(buf)
for src,dest,tag in [(r9,old,9),(r10,new,10),(r11,latest,11),(r12,current,12)]:
    for name,buf in blocks(src,tag):
        put(dest,name,buf)
wanted = set((old/'prior.txt').read_text().split())
expected = {name:val for val,name in (s.split() for s in (old/'source.sha256').read_text().splitlines())}
for tag,path in enumerate((r5,r6,r7,r8),5):
    for name,buf in blocks(path,tag):
        if name in wanted and sha(buf)==expected[name]:
            put(old,name,buf)
            wanted.remove(name)
if wanted: raise ValueError(wanted)
for folder in (old,new,latest,current):
    for s in (folder/'source.sha256').read_text().splitlines():
        val,name=s.split()
        if not re.fullmatch(safe,name.encode()) or sha((folder/name).read_bytes())!=val:
            raise ValueError(name)
    print('PASS source checksums',folder)
```

## Round 12 source appendix

### `formal/StatementTwelve.lean`

````lean
<!-- R12 formal/StatementTwelve.lean 2484 8f621281ccf9010988c2b18a1b6b8bf3a3ea74f83c7f520269fedfb2e00a4897 -->
import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Standalone statement of the positive entropy result

This file imports only Mathlib. Coordinates are voltage displacement u in
mV followed by (m,n,h). Time is in ms. The constant current density J is in
µA/cm². The membrane capacitance is 1 µF/cm² and the temperature is 6.3 °C.
The two activation rates have their continuous values at zero argument.
The entropy is Mathlib's topological cover entropy, with natural logs.
-/

noncomputable section
namespace HH12

def quotient (x : ℝ) : ℝ := if x = 0 then 1 else x / (Real.exp x - 1)

def equations (J : ℝ) (z : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let u := z.1
  let m := z.2.1
  let n := z.2.2.1
  let h := z.2.2.2
  (J + 120*m^3*h*(115-u) - 36*n^4*(u+12) + (3/10)*(10613/1000-u),
   quotient ((25-u)/10)*(1-m) - 4*Real.exp (-u/18)*m,
   quotient ((10-u)/10)/10*(1-n) - Real.exp (-u/80)*n/8,
   (7/100)*Real.exp (-u/20)*(1-h) - h/(1+Real.exp ((30-u)/10)))

/-- A compact nonempty invariant set carrying a complete, regular flow
of the original equations. Entropy is measured on the set itself.
The lower bound is linear in the length of the sampling period. -/
def PositiveEntropy (J : ℝ) : Prop :=
  ∃ K : Set (ℝ × ℝ × ℝ × ℝ), K.Nonempty ∧ IsCompact K ∧
    (∀ z ∈ K, (-20 < z.1 ∧ z.1 < 130) ∧ (0 < z.2.1 ∧ z.2.1 < 1) ∧
      (0 < z.2.2.1 ∧ z.2.2.1 < 1) ∧ (0 < z.2.2.2 ∧ z.2.2.2 < 1)) ∧
    ∃ F : ℝ → K → K, Continuous (Function.uncurry F) ∧
      (∀ x, F 0 x = x) ∧ (∀ s t x, F (s+t) x = F t (F s x)) ∧
      (∀ x t, HasDerivAt (fun u => (F u x).val) (equations J (F t x).val) t ∧
        equations J (F t x).val ≠ 0) ∧
      (∀ x : K, ∀ y : ℝ → ℝ × ℝ × ℝ × ℝ, y 0 = x.val →
        (∀ t, HasDerivAt y (equations J (y t)) t) → ∀ t, y t = (F t x).val) ∧
      ∀ τ : ℝ, 0 < τ →
        0 < ((τ/16 * Real.log (1097561494232327/10^15) : ℝ) : EReal) ∧
        ((τ/16 * Real.log (1097561494232327/10^15) : ℝ) : EReal) ≤
          Dynamics.coverEntropy (F τ) Set.univ ∧
        Dynamics.coverEntropy (F τ) Set.univ = (τ : EReal) * Dynamics.coverEntropy (F 1) Set.univ

def RobustPositiveEntropy : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
    ∀ J : ℝ, |J - 78575827403/10^10| ≤ δ → PositiveEntropy J

end HH12

````

### `formal/RoundTwelve.lean`

````lean
<!-- R12 formal/RoundTwelve.lean 2408 c4981f2b7d0f9128085893c8f429ecebc94c3da85a9119bcba52efab4309322a -->
import AssemblyTwelve
import FlightX10
import FlightX11
import FlightX12
import FlightX13
import FlightX14
import FlightX15
import FlightX16
import FlightX17
import FlightX18
import FlightX19

/-!
# Robust positive topological entropy for the Hodgkin–Huxley equations

StatementTwelve imports only Mathlib and defines the ODE and the target
RobustPositiveEntropy. No crossing or dynamical hypothesis remains.
-/
noncomputable section
namespace HH12
open HHHit HH26 HHSection HH8 HH9 Set Dynamics

theorem last_ten : Ten :=
  ⟨S10.crossing,S11.crossing,S12.crossing,S13.crossing,S14.crossing,
    S15.crossing,S16.crossing,S17.crossing,S18.crossing,S19.crossing⟩

theorem all_edges : HH26.Tilted := last_ten.full

theorem twenty_seven :
    (HH11.covered ∪ HH11.pending).card = 27 ∧
    (∀ i j, (i,j) ∈ HH11.covered ∪ HH11.pending ↔ HH.Edge i j) ∧
    ∀ i j, (i,j) ∈ HH11.covered ∪ HH11.pending → TiltedEdge i j :=
  ⟨HH11.count.2.2,HH11.listed,fun i j e => all_edges i j ((HH11.listed i j).mp e)⟩

theorem positive_entropy : RobustPositiveEntropy := HH12.robust all_edges

theorem at_center : PositiveEntropy (78575827403/10^10) := by
  obtain ⟨δ,pos,_,all⟩ := positive_entropy
  exact all (78575827403/10^10) (by simpa using pos.le)

theorem quantitative :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ ∀ J, |J-J0| ≤ δ → Quantified J :=
  every_current all_edges

theorem center : Quantified J0 := by
  obtain ⟨δ,pos,_,all⟩ := quantitative
  exact all J0 (by simpa using pos.le)

theorem section_entropy :
    0 < (Real.log HH26.rate : EReal) ∧
    (Real.log HH26.rate : EReal) ≤ coverEntropy (nextAt J0) (coreAt J0) ∧
    coverEntropy (nextAt J0) (coreAt J0) < ⊤ := by
  obtain ⟨pos,lo⟩ := center.1.returns.2.2.2.2.2.2.2
  exact ⟨pos,lo,center.2.1⟩

theorem binary_factor : HH9.BinaryFactor J0 := HH9.Coding.factor center.1.returns

end HH12

#check HH12.last_ten
#print axioms HH12.last_ten
#check HH12.all_edges
#print axioms HH12.all_edges
#check HH12.twenty_seven
#print axioms HH12.twenty_seven
#check HH12.positive_entropy
#print axioms HH12.positive_entropy
#check HH12.at_center
#print axioms HH12.at_center
#check HH12.quantitative
#print axioms HH12.quantitative
#check HH12.center
#print axioms HH12.center
#check HH12.section_entropy
#print axioms HH12.section_entropy
#check HH12.binary_factor
#print axioms HH12.binary_factor

````

### `formal/AssemblyTwelve.lean`

````lean
<!-- R12 formal/AssemblyTwelve.lean 2010 3f9eed5fa870c2c38d38630b1f81e5408e7aee394bf77cc4e51233267180aaf2 -->
import RoundEleven
import RateTwelve

/-!
# Assembling the graph and the quantitative theorem

The list of ten edges here is the entire complement of the seventeen
edges in RoundEleven. The same radius works for all the conclusions.
-/
noncomputable section
namespace HH12
open HHHit HH26 HHSection HH8 HH9 Set Dynamics

structure Ten : Prop where
  e10 : TiltedEdge 10 11
  e11 : TiltedEdge 11 12
  e12 : TiltedEdge 12 13
  e13 : TiltedEdge 13 14
  e14 : TiltedEdge 14 15
  e15 : TiltedEdge 15 16
  e16 : TiltedEdge 16 17
  e17 : TiltedEdge 17 18
  e18 : TiltedEdge 18 19
  e19 : TiltedEdge 19 20

theorem Ten.remaining (a : Ten) : HH11.Remaining := by
  intro i hi
  unfold HH11.Uncovered at hi
  rcases (show i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a.e10
  · exact a.e11
  · exact a.e12
  · exact a.e13
  · exact a.e14
  · exact a.e15
  · exact a.e16
  · exact a.e17
  · exact a.e18
  · exact a.e19

theorem Ten.full (a : Ten) : Tilted := HH11.remaining_iff.mp a.remaining

def Quantified (J : ℝ) : Prop :=
  FullDynamics J ∧ coverEntropy (nextAt J) (coreAt J) < ⊤ ∧
    ∃ F : ℝ → swept J → swept J, AllTime J F ∧
      ∃ H : ℝ, Real.log HH26.rate / 16 ≤ H ∧
        581818/10^8 < H ∧ 839386/10^5 < 1000*H / Real.log 2 ∧
        ∀ τ : ℝ, 0 < τ → coverEntropy (F τ) univ = ((τ*H:ℝ) : EReal)

theorem FullDynamics.quantified {J : ℝ} (a : FullDynamics J) : Quantified J := by
  obtain ⟨F,b,_⟩ := a.whole
  exact ⟨a,return_finite a.graph a.returns,F,b,b.rate a.graph a.returns⟩

theorem every_current (cert : Tilted) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ ∀ J, |J-J0| ≤ δ → Quantified J := by
  obtain ⟨δ,pos,small,all⟩ := neighborhood cert
  exact ⟨δ,pos,small,fun J hJ => (all J hJ).quantified⟩

end HH12

#print axioms HH12.Ten.full
#print axioms HH12.every_current

````

### `formal/RateTwelve.lean`

````lean
<!-- R12 formal/RateTwelve.lean 2665 80427c7bdf3577861e892b70a26c9c0dcb666860299fa5c9051c64eb4e17f8cd -->
import PhysicalResultTwelve
import FiniteTwelve
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A finite physical entropy rate and certified decimal lower bounds

One time unit is one millisecond. The factor 1000 changes the time unit
to seconds. Division by log 2 changes the logarithm base. This is a bound
on topological entropy, with no information channel in the model.
-/
noncomputable section
namespace HH12
open HHHit HH26 HHSection HH8 HH9 Set Dynamics

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem log_rate : 930908955/10^10 < Real.log HH26.rate := by
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (x := 1 - HH26.rate) (by norm_num [HH26.rate]) 10)).1
  rw [sub_sub_cancel] at h
  norm_num [HH26.rate,Finset.sum_range_succ] at h ⊢
  linarith only [h]

theorem log_two : Real.log 2 < 6931472/10^7 := by
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (x := (1:ℝ)/2) (by norm_num) 26)).1
  rw [show (1:ℝ) - 1/2 = 2⁻¹ by norm_num,Real.log_inv] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem bit_bound {a : ℝ} (h : Real.log HH26.rate / 16 ≤ a) :
    839386/10^5 < 1000*a / Real.log 2 := by
  apply (lt_div_iff₀ (Real.log_pos (show 1 < (2:ℝ) by norm_num))).mpr
  linarith only [log_rate,log_two,h]

variable {J : ℝ} {F : ℝ → swept J → swept J}

theorem AllTime.rate (a : AllTime J F) (h : graphAt J) (ch : ChaosAt J) :
    ∃ H : ℝ, Real.log HH26.rate / 16 ≤ H ∧
      581818/10^8 < H ∧ 839386/10^5 < 1000*H / Real.log 2 ∧
      ∀ τ : ℝ, 0 < τ → coverEntropy (F τ) univ = ((τ*H:ℝ) : EReal) := by
  obtain ⟨pos,lo⟩ := a.positive h ch zero_lt_one
  have ne : coverEntropy (F 1) univ ≠ ⊤ := by
    rw [a.restrict ch zero_le_one]
    exact finite_tick ch
  have eq := EReal.coe_toReal ne (ne_of_gt ((bot_le.trans_lt pos).trans_le lo))
  have lower : Real.log HH26.rate / 16 ≤ (coverEntropy (F 1) univ).toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [eq,show Real.log HH26.rate / 16 = 1/16 * Real.log HH26.rate by ring]
    exact lo
  refine ⟨_,lower,by linarith only [log_rate,lower],bit_bound lower,?_⟩
  intro τ ht
  rw [a.scales ch ht,EReal.coe_mul,eq]

theorem return_finite (h : graphAt J) (ch : ChaosAt J) :
    coverEntropy (nextAt J) (coreAt J) < ⊤ := by
  have e := section_clock h ch zero_lt_one
  apply lt_top_iff_ne_top.mpr
  intro bad
  rw [bad,EReal.coe_mul_top_of_pos (by norm_num)] at e
  exact finite_tick ch (top_unique e)

end HH12
#print axioms HH12.log_rate
#print axioms HH12.log_two
#print axioms HH12.bit_bound
#print axioms HH12.AllTime.rate
#print axioms HH12.return_finite

````

### `formal/PhysicalResultTwelve.lean`

````lean
<!-- R12 formal/PhysicalResultTwelve.lean 3571 79e7711a18c604e9f54d47febd36b5649a9d368fed9b87a0d89908fb20b3e9dd -->
import StatementTwelve
import BoundsTwelve

/-!
# Discharging the stand-alone model statement

There is no change of time or units between the equation in the statement
and the vector field in the physical crossing proofs. Both models use the
same order u, m, n, h, including at the removable rate singularities.
-/
noncomputable section
namespace HH12
open HHHit HH26 HHSection HH8 HH9 Set Dynamics

theorem same_equations : equations = field := rfl

variable {J : ℝ}

theorem positive_of_graph (h : graphAt J) (ch : ChaosAt J) : PositiveEntropy J := by
  obtain ⟨F,a⟩ := all_time ch
  refine ⟨swept J,swept_nonempty ch,swept_compact ch,fun _ hx => swept_safe ch hx,
    F,a.joint,a.start,a.add,fun x t => ⟨a.solves x t,a.regular x t⟩,a.unique ch,?_⟩
  intro τ ht
  obtain ⟨pos,bound⟩ := a.positive h ch ht
  exact ⟨pos,bound,a.scales ch ht⟩

/-- State the return-map result on the invariant section itself. -/
def SectionResult (J : ℝ) : Prop :=
  IsCompact (coreAt J) ∧ (coreAt J).Nonempty ∧
  (∀ x ∈ coreAt J, Joint.StartsAt (J,x) ∧ FirstAt J x (waitAt J x) ∧
    15 < waitAt J x ∧ waitAt J x < 19) ∧
  ContinuousOn (waitAt J) (coreAt J) ∧
  ∃ f : coreAt J ≃ₜ coreAt J, (∀ x, (f x).val = nextAt J x.val) ∧
    Continuous (read26 f) ∧ Function.Surjective (read26 f) ∧
    Function.Semiconj (read26 f) ((fun x => f x)^[26]) (HH.shift 1) ∧
    0 < (Real.log HH26.rate : EReal) ∧
    (Real.log HH26.rate : EReal) ≤ coverEntropy (fun x => f x) univ

theorem section_of_graph (ch : ChaosAt J) : SectionResult J := by
  obtain ⟨f,step,ct,onto,sem⟩ := Coding.factor ch
  exact ⟨ch.2.1,core_nonempty ch,fun _ hx => core_flight ch hx,
    ch.2.2.2.2.2.1,f,step,ct,onto,sem,restricted_return ch f step⟩

/-- One interval and one flow witness for all the stated properties. -/
structure FullDynamics (J : ℝ) : Prop where
  graph : graphAt J
  returns : ChaosAt J
  sectionMap : SectionResult J
  physical : PositiveEntropy J
  crossSection : {x ∈ swept J | x.1 = 9/2 ∧ 0 < (field J x).1} = coreAt J
  whole : ∃ F : ℝ → swept J → swept J, AllTime J F ∧
    (∀ τ : ℝ, 0 < τ →
      0 < ((τ/16 * Real.log HH26.rate : ℝ) : EReal) ∧
      ((τ/16 * Real.log HH26.rate : ℝ) : EReal) ≤ coverEntropy (F τ) univ) ∧
    (∀ x, ∃ T : ℤ → ℝ, T 0 ≤ 0 ∧ 0 < T 1 ∧ SpikeTrain J (fun t => (F t x).val) T) ∧
    ∀ p : ℤ → ℤ, HH.Path p → ∃ x : swept J, ∃ T : ℤ → ℝ,
      T 0 = 0 ∧ SpikeTrain J (fun t => (F t x).val) T ∧
      ∀ k, (F (T k) x).val ∈ patch (p k)

theorem complete {δ : ℝ} (all : Stable.Family δ) (hJ : |J-J0| ≤ δ) : FullDynamics J := by
  have graph := all.all J hJ
  have ch := Stable.chaos all hJ
  obtain ⟨F,a⟩ := all_time ch
  exact ⟨graph,ch,section_of_graph ch,positive_of_graph graph ch,swept_section ch,
    F,a,fun _ ht => a.positive graph ch ht,a.upward ch,a.paths ch⟩

theorem neighborhood (cert : Tilted) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ ∀ J, |J-J0| ≤ δ → FullDynamics J := by
  obtain ⟨δ,pos,small,all⟩ := Stable.interval cert
  exact ⟨δ,pos,small,fun _ hJ => complete ⟨small,all⟩ hJ⟩

theorem robust (cert : Tilted) : RobustPositiveEntropy := by
  obtain ⟨δ,pos,small,all⟩ := neighborhood cert
  exact ⟨δ,pos,small,fun J hJ => (all J hJ).physical⟩

end HH12

#print axioms HH12.same_equations
#print axioms HH12.positive_of_graph
#print axioms HH12.section_of_graph
#print axioms HH12.complete
#print axioms HH12.neighborhood
#print axioms HH12.robust

````

### `formal/BoundsTwelve.lean`

````lean
<!-- R12 formal/BoundsTwelve.lean 2800 e9519404e4f5e5e740cb0983ac9a83f8a0ddbac51502ece66291019d0b994309 -->
import ClockTwelve
import FastTwelve
import PhysicalTwelve
import Mathlib.Dynamics.TopologicalEntropy.Semiconj

/-!
# Entropy of the physical solutions restricted to the compact invariant set

The faster clock estimate is used only on the set of graph-coded
section states. All time maps below act on the entire compact sweep.
No entropy can be contributed by a choice of extension outside that set.
-/
noncomputable section
namespace HH12
open HHHit HH26 HHSection HH8 HH9 Set Dynamics

variable {J τ : ℝ} {F : ℝ → swept J → swept J}

theorem flow_lower (h : graphAt J) (ch : ChaosAt J) (ht : 0 < τ) :
    0 < ((τ/16 * Real.log HH26.rate : ℝ) : EReal) ∧
    ((τ/16 * Real.log HH26.rate : ℝ) : EReal) ≤ coverEntropy (sample J τ) (swept J) := by
  obtain ⟨K,sub,coded,track⟩ := fast h ch
  obtain ⟨pos,lower⟩ := Stable.entropy_rate coded
  have compare := clock_bound (f := nextAt J) (b := 16) ch ht
    (by norm_num) (sub.trans (in_swept ch)) track
  refine ⟨EReal.coe_pos.mpr (mul_pos (by positivity) (EReal.coe_pos.mp pos)),?_⟩
  rw [EReal.coe_mul]
  exact unscale ht (by norm_num) (lower.trans compare)

theorem AllTime.restrict (a : AllTime J F) (ch : ChaosAt J) (ht : 0 ≤ τ) :
    coverEntropy (F τ) univ = coverEntropy (sample J τ) (swept J) := by
  have maps : MapsTo (sample J τ) (swept J) (swept J) :=
    mapsTo_iff_image_subset.mpr (swept_invariant ch τ ht).subset
  have e : F τ = maps.restrict (sample J τ) (swept J) (swept J) :=
    funext fun x => Subtype.ext (a.forward τ ht x)
  rw [e,coverEntropy_restrict maps]

theorem AllTime.scales (a : AllTime J F) (ch : ChaosAt J) (ht : 0 < τ) :
    coverEntropy (F τ) univ = (τ:EReal) * coverEntropy (F 1) univ := by
  rw [a.restrict ch ht.le,a.restrict ch zero_le_one]
  exact proportional ch ht

theorem AllTime.positive (a : AllTime J F) (h : graphAt J) (ch : ChaosAt J) (ht : 0 < τ) :
    0 < ((τ/16 * Real.log HH26.rate : ℝ) : EReal) ∧
    ((τ/16 * Real.log HH26.rate : ℝ) : EReal) ≤ coverEntropy (F τ) univ := by
  rw [a.restrict ch ht.le]
  exact flow_lower h ch ht

theorem restricted_return (ch : ChaosAt J) (f : coreAt J ≃ₜ coreAt J)
    (step : ∀ x, (f x).val = nextAt J x.val) :
    0 < (Real.log HH26.rate : EReal) ∧
    (Real.log HH26.rate : EReal) ≤ coverEntropy (fun x => f x) univ := by
  have maps : MapsTo (nextAt J) (coreAt J) (coreAt J) :=
    mapsTo_iff_image_subset.mpr ch.2.2.1.subset
  have e : (fun x => f x) = maps.restrict (nextAt J) (coreAt J) (coreAt J) :=
    funext fun x => Subtype.ext (step x)
  rw [e,coverEntropy_restrict maps]
  exact ch.2.2.2.2.2.2.2

end HH12

#print axioms HH12.flow_lower
#print axioms HH12.AllTime.restrict
#print axioms HH12.AllTime.scales
#print axioms HH12.AllTime.positive
#print axioms HH12.restricted_return

````

### `formal/ClockTwelve.lean`

````lean
<!-- R12 formal/ClockTwelve.lean 3637 e2663bac73f09d4c50ea736b539aaba89f36cb9726552486bda6de1cd4da5e3c -->
import SampleTwelve
import ScaleTwelve
import SyncTwelve

/-!
# Entropy transfer from the return section to a fixed physical clock

Use samples at spacing τ to monitor any time horizon of length b*n.
At most ceil((b/τ)*n) samples suffice, regardless of n. The comparison
uses ordinary elapsed times, with no reparameterization of either orbit.
-/
noncomputable section
namespace HH12
open HHHit HH26 HHSection HH8 HH9 Set Function Dynamics

variable {J τ σ b : ℝ} {K : Set State} {f : State → State}

def tracked (J b : ℝ) (f : State → State) (K : Set State) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∀ x ∈ K, ∀ y ∈ K,
    (∀ t : ℝ, 0 ≤ t → t ≤ b*(n:ℝ) → dist (flow J (x,t)) (flow J (y,t)) < ε) →
    ∀ k < n, dist (f^[k] x) (f^[k] y) < η

theorem clock_bound (ch : ChaosAt J) (ht : 0 < τ) (hb : 0 < b)
    (sub : K ⊆ swept J) (track : tracked J b f K) :
    coverEntropy f K ≤ ((b/τ:ℝ) : EReal) * coverEntropy (sample J τ) (swept J) := by
  apply transfer_real (div_pos hb ht) sub
  intro η hη
  obtain ⟨δ,hδ,c⟩ := track η hη
  obtain ⟨ε,hε,p⟩ := interpolate ch ht δ hδ
  refine ⟨ε,hε,?_⟩
  intro n x hx y hy close k hk
  have npos : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have pos : 0 < ⌈b/τ * (n:ℝ)⌉₊ := Nat.ceil_pos.mpr (mul_pos (div_pos hb ht) npos)
  apply c n x hx y hy _ k hk
  intro t lo hi
  apply p _ pos x (sub hx) y (sub hy) close t lo
  refine hi.trans ?_
  rw [← div_le_iff₀ ht,show b*(n:ℝ)/τ = b/τ*(n:ℝ) by ring]
  exact Nat.le_ceil _

theorem unscale {l : EReal} (ht : 0 < τ) (hb : 0 < b)
    (h : l ≤ ((b/τ:ℝ) : EReal) * coverEntropy (sample J τ) (swept J)) :
    ((τ/b:ℝ) : EReal) * l ≤ coverEntropy (sample J τ) (swept J) := by
  apply (mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (div_pos ht hb).le)).trans
  rw [← mul_assoc,← EReal.coe_mul,show τ/b * (b/τ) = 1 by field_simp,EReal.coe_one,one_mul]

theorem section_clock (h : graphAt J) (ch : ChaosAt J) (ht : 0 < τ) :
    ((τ/19:ℝ) : EReal) * coverEntropy (nextAt J) (coreAt J) ≤
      coverEntropy (sample J τ) (swept J) := by
  apply unscale ht (by norm_num)
  apply clock_bound ch ht (by norm_num) (in_swept ch)
  intro η hη
  obtain ⟨ε,hε,s⟩ := sync_dist h ch η hη
  refine ⟨ε,hε,?_⟩
  intro n x hx y hy close k hk
  exact s k x hx y hy fun t lo hi =>
    close t lo (hi.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk.le) (by norm_num)))

private theorem sample_tracked (ch : ChaosAt J) (hs : 0 < σ) :
    tracked J σ (sample J σ) (swept J) := by
  intro η hη
  refine ⟨η,hη,?_⟩
  intro n x hx y hy close k hk
  rw [sampled ch hs.le hx,sampled ch hs.le hy]
  apply close _ (mul_nonneg (Nat.cast_nonneg _) hs.le)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk.le) hs.le

/-- Exact scaling for every positive time step on the compact sweep. -/
theorem clock_scale (ch : ChaosAt J) (ht : 0 < τ) (hs : 0 < σ) :
    coverEntropy (sample J τ) (swept J) =
      ((τ/σ:ℝ) : EReal) * coverEntropy (sample J σ) (swept J) :=
  le_antisymm (clock_bound ch hs ht Subset.rfl (sample_tracked ch ht))
    (unscale ht hs (clock_bound ch ht hs Subset.rfl (sample_tracked ch hs)))

theorem proportional (ch : ChaosAt J) (ht : 0 < τ) :
    coverEntropy (sample J τ) (swept J) = (τ:EReal) * coverEntropy (tick J) (swept J) := by
  have e := clock_scale ch ht zero_lt_one
  rw [div_one] at e
  exact e

end HH12
#print axioms HH12.clock_bound
#print axioms HH12.section_clock
#print axioms HH12.clock_scale
#print axioms HH12.proportional

````

### `formal/FastTwelve.lean`

````lean
<!-- R12 formal/FastTwelve.lean 5341 b489408c34c99a4b0e020836848faf580a9aa83887945d3786174f5d2b9489c8 -->
import SyncTwelve

/-!
# A better observation bound on the coded orbits

A 26-edge tour takes less than 26 times 16 ms, although some
individual flights take longer than 16 ms. Assign a potential to
each patch that accounts for this variation along every allowed
edge, including the self-loop. The potentials telescope along a
path. At most 16n ms of observation then suffice to recover n
successive section states to any requested accuracy.
-/
noncomputable section
namespace HH12
open HHHit HH26 HHSection HH8 HH9 Set Function

namespace Budget
/-- Potential in microseconds. -/
private def offset : ℕ → ℤ
  | 0 => 1100
  | 1 => 951
  | 2 => 802
  | 3 => 653
  | 4 => 504
  | 5 => 355
  | 6 => 206
  | 7 => 73
  | 8 => 2419
  | 9 => 2762
  | 10 => 2742
  | 11 => 2629
  | 12 => 2490
  | 13 => 2344
  | 14 => 2196
  | 15 => 2047
  | 16 => 1898
  | 17 => 1749
  | 18 => 1600
  | 19 => 1451
  | 20 => 1302
  | 21 => 1153
  | 22 => 1004
  | 23 => 855
  | 24 => 706
  | 25 => 557
  | _ => 0

private def allowance (i j : ℕ) : Prop :=
  1000 * (grid (trial i).t + 500 * B) ≤ (16000 + offset j - offset i) * S

private theorem data : ∀ i : Fin 26,
    0 ≤ offset i.val ∧ offset i.val ≤ 3000 ∧
      allowance i.val (if i.val = 25 then 0 else i.val+1) := by
  unfold allowance
  decide +kernel

private theorem check {i j : ℤ} (e : HH.Edge i j) : allowance i.toNat j.toNat := by
  have v : Valid i := by unfold Valid; unfold HH.Edge at e; omega
  have a := (data ⟨i.toNat,by unfold Valid at v; omega⟩).2.2
  change allowance i.toNat (if i.toNat = 25 then 0 else i.toNat+1) at a
  rcases e with ⟨_,_,eq⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show j.toNat = (if i.toNat = 25 then 0 else i.toNat+1) by split_ifs <;> omega]
    exact a
  · exact a
  · unfold allowance
    decide +kernel

/-- Potential in milliseconds. -/
def potential (i : ℤ) := (offset i.toNat : ℝ) / 1000

theorem bounded {i : ℤ} (v : Valid i) : 0 ≤ potential i ∧ potential i ≤ 3 := by
  obtain ⟨lo,hi,_⟩ := data ⟨i.toNat,by unfold Valid at v; omega⟩
  have lower : (0:ℝ) ≤ offset i.toNat := by exact_mod_cast lo
  have upper : (offset i.toNat:ℝ) ≤ 3000 := by exact_mod_cast hi
  unfold potential
  constructor <;> linarith only [lower,upper]

theorem flight {i j : ℤ} (e : HH.Edge i j) :
    T i + eta ≤ 16 + potential j - potential i := by
  have h : 1000 * ((grid (trial i.toNat).t : ℝ) + (500 * B : ℤ)) ≤
      (16000 + (offset j.toNat:ℝ) - offset i.toNat) * S := by
    exact_mod_cast check e
  unfold T eta val potential
  rw [← add_div,div_le_iff₀ (show (0:ℝ) < S by norm_num [S])]
  linarith only [h]

variable {J : ℝ} {x : State}

/-- The section subset whose future follows some graph itinerary. -/
def coded (J : ℝ) := {x ∈ coreAt J | ∃ p : ℤ → ℤ, HH.Path p ∧
    ∀ k : ℕ, visit k (J,x) ∈ patch (p k)}

theorem realizes (ch : ChaosAt J) : Stable.Coded (nextAt J) (coded J) := by
  intro p hp
  obtain ⟨x,hx⟩ := ch.1 p hp
  have dyn (k) : nextAt J (x k) = x (k+1) :=
    (Joint.returned (hx k).2.1).trans (hx k).2.2
  have inside : x ∈ HH.full (nextAt J) HH26.domain :=
    mem_iInter.mpr fun k =>
      ⟨subset_domain (hp.bounds k) (hx k).1,dyn k⟩
  have state (k : ℕ) : visit k (J,x 0) = x k := by
    induction k with
    | zero => simp [visit]
    | succ k ih => rw [visit,ih,dyn,Nat.cast_succ]
  refine ⟨x 0,⟨HH.coreShift inside 0,p,hp,?_⟩,?_⟩
  · intro k
    rw [state]
    exact (hx k).1
  · intro k
    have it : (nextAt J)^[k] (x 0) = x k := by
      induction k with
      | zero => simp
      | succ k ih => rw [iterate_succ_apply',ih,dyn,Nat.cast_succ]
    rw [it]
    exact patch_sub (hp.bounds k) (hx k).1

theorem duration (h : graphAt J) (hx : x ∈ coded J) (k : ℕ) :
    totalTime k (J,x) ≤ 16*(k:ℝ) + 3 := by
  obtain ⟨_,p,hp,hit⟩ := hx
  have sum : totalTime k (J,x) ≤ 16*(k:ℝ) + potential (p k) - potential (p 0) := by
    induction k with
    | zero => simp [totalTime]
    | succ n ih =>
      have clock : |intervalTime n (J,x) - T (p n)| < eta :=
        (Stable.timing h (hp.bounds n) (hit n)).2
      have cost := flight (hp n)
      rw [totalTime,Nat.cast_succ,Nat.cast_succ]
      linarith only [ih,(abs_lt.mp clock).2,cost]
  linarith only [sum,(bounded (hp.bounds k)).2,(bounded (hp.bounds 0)).1]

end Budget

theorem fast {J : ℝ} (h : graphAt J) (ch : ChaosAt J) :
    ∃ K ⊆ coreAt J, Stable.Coded (nextAt J) K ∧
      ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
        ∀ n : ℕ, ∀ x ∈ K, ∀ y ∈ K,
          (∀ t : ℝ, 0 ≤ t → t ≤ 16*(n:ℝ) → dist (flow J (x,t)) (flow J (y,t)) < ε) →
          ∀ k < n, dist ((nextAt J)^[k] x) ((nextAt J)^[k] y) < η := by
  refine ⟨Budget.coded J,fun _ hx => hx.1,Budget.realizes ch,?_⟩
  intro η pos
  obtain ⟨ε,pe,sync⟩ := sync_within h ch η pos
  refine ⟨ε,pe,?_⟩
  intro n x hx y hy close k hk
  have bound (z : State) (hz : z ∈ Budget.coded J) :
      totalTime k (J,z) ≤ 16*(n:ℝ) := by
    have le : (k:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hk
    linarith only [Budget.duration h hz k,le]
  exact (sync k x hx.1 y hy.1 _ (bound x hx) (bound y hy) close).2
end HH12

#print axioms HH12.Budget.flight
#print axioms HH12.Budget.realizes
#print axioms HH12.Budget.duration
#print axioms HH12.fast

````

### `formal/SyncTwelve.lean`

````lean
<!-- R12 formal/SyncTwelve.lean 6906 4175745c7384d834d07d645fc89b97a6e1d0b2cf4dbdbae0e315a43e81479b51 -->
import GapTwelve

/-!
# Synchronization of returns under close observation in physical time

Each return takes between 15 and 19 ms. If the two clocks differ by
less than 1 ms at one visit, the earlier of their next visits occurs
when the other orbit is at least 14 ms into its flight. At this common
observation time the gap lemma identifies the corresponding endpoint
on the other orbit and restores the clock bound. The tolerance is
independent of the number of visits.
-/

noncomputable section
namespace HH12
open HHHit HH26 HHSection HH8 HH9 Set Function

variable {J η ε : ℝ} {x y : State}

/-- Physical clocks and states along the invariant return set. -/
theorem core_track (h : graphAt J) (ch : ChaosAt J) (hx : x ∈ coreAt J) (n : ℕ) :
    visit n (J,x) ∈ coreAt J ∧
    0 ≤ totalTime n (J,x) ∧ totalTime n (J,x) ≤ 19*(n:ℝ) ∧
    flow J (x,totalTime n (J,x)) = visit n (J,x) := by
  have comp := flow_complete h.1
  obtain ⟨_,_,onto,_,_,_,st,_⟩ := ch
  induction n with
  | zero => exact ⟨hx,le_rfl,by simp [totalTime],comp.start x⟩
  | succ n ih =>
    obtain ⟨mem,lo,hi,arr⟩ := ih
    obtain ⟨_,hit,_,bound⟩ := st _ mem
    have time : intervalTime n (J,x) < 19 := bound
    have pos : 0 ≤ intervalTime n (J,x) := hit.pos.le
    refine ⟨onto.subset ⟨_,mem,rfl⟩,add_nonneg lo pos,?_,?_⟩
    · rw [totalTime,Nat.cast_succ,mul_add,mul_one]
      exact add_le_add hi time.le
    · rw [totalTime,comp.add (st _ hx).1.2.1 lo pos,arr,visit,Joint.returned hit]
      rfl

private def EndGap (J ε η : ℝ) : Prop :=
  ∀ x ∈ coreAt J, ∀ y ∈ coreAt J, ∀ s : ℝ, 10 ≤ s → s ≤ waitAt J y →
    dist x (flow J (y,s)) < ε → waitAt J y - s < 1 ∧ dist x (nextAt J y) < η

private def Observed (J ε L : ℝ) (x y : State) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ L → dist (flow J (x,t)) (flow J (y,t)) < ε

private theorem earlier (h : graphAt J) (ch : ChaosAt J) (gap : EndGap J ε η)
    (hx : x ∈ coreAt J) (hy : y ∈ coreAt J) (n : ℕ)
    {L : ℝ} (close : Observed J ε L x y) (limit : totalTime (n+1) (J,x) ≤ L)
    (lag : |totalTime n (J,x) - totalTime n (J,y)| < 1)
    (order : totalTime (n+1) (J,x) ≤ totalTime (n+1) (J,y)) :
    |totalTime (n+1) (J,x) - totalTime (n+1) (J,y)| < 1 ∧
      dist (visit (n+1) (J,x)) (visit (n+1) (J,y)) < η := by
  obtain ⟨mem,lo,_,arr⟩ := core_track h ch hx (n+1)
  obtain ⟨prev,pos,_,eq⟩ := core_track h ch hy n
  have st := ch.2.2.2.2.2.2.1
  have long : 15 < intervalTime n (J,x) := (st _ (core_track h ch hx n).1).2.2.1
  let s := totalTime (n+1) (J,x) - totalTime n (J,y)
  have late : 10 ≤ s := by
    unfold s
    rw [totalTime]
    linarith only [long,(abs_lt.mp lag).1]
  have before : s ≤ waitAt J (visit n (J,y)) := by
    change s ≤ intervalTime n (J,y)
    exact sub_le_iff_le_add'.mpr order
  have state : flow J (visit n (J,y),s) = flow J (y,totalTime (n+1) (J,x)) := by
    rw [← eq,← (flow_complete h.1).add (st _ hy).1.2.1 pos (by linarith only [late] : 0 ≤ s)]
    unfold s
    rw [add_sub_cancel]
  have near := close _ lo limit
  rw [arr,← state] at near
  obtain ⟨diff,distEnd⟩ := gap _ mem _ prev s late before near
  refine ⟨?_,distEnd⟩
  change intervalTime n (J,y) - (totalTime (n+1) (J,x) - totalTime n (J,y)) < 1 at diff
  rw [abs_of_nonpos (sub_nonpos.mpr order),show totalTime (n+1) (J,y) = totalTime n (J,y) + intervalTime n (J,y) from rfl]
  linarith only [diff]

private theorem aligned (h : graphAt J) (ch : ChaosAt J) (gap : EndGap J ε η)
    (small : ε ≤ η) (hx : x ∈ coreAt J) (hy : y ∈ coreAt J) (n : ℕ)
    {L : ℝ} (close : Observed J ε L x y)
    (left : totalTime n (J,x) ≤ L) (right : totalTime n (J,y) ≤ L) :
    |totalTime n (J,x) - totalTime n (J,y)| < 1 ∧
      dist (visit n (J,x)) (visit n (J,y)) < η := by
  induction n with
  | zero =>
    have near := close 0 le_rfl left
    rw [(flow_complete h.1).start,(flow_complete h.1).start] at near
    exact ⟨by norm_num [totalTime],near.trans_le small⟩
  | succ n ih =>
    have prior (z : State) (hz : z ∈ coreAt J) (le : totalTime (n+1) (J,z) ≤ L) :
        totalTime n (J,z) ≤ L := by
      have pos : 0 ≤ intervalTime n (J,z) :=
        (ch.2.2.2.2.2.2.1 _ (core_track h ch hz n).1).2.1.pos.le
      exact (le_add_of_nonneg_right pos).trans le
    have previous := (ih (prior x hx left) (prior y hy right)).1
    rcases le_total (totalTime (n+1) (J,x)) (totalTime (n+1) (J,y)) with ord|ord
    · exact earlier h ch gap hx hy n close left previous ord
    · have rev : Observed J ε L y x := by
        intro t lo hi
        rw [dist_comm]
        exact close t lo hi
      rw [abs_sub_comm,dist_comm]
      exact earlier h ch gap hy hx n rev right (by rw [abs_sub_comm]; exact previous) ord

private theorem visits (J : ℝ) (n : ℕ) (x : State) :
    (nextAt J)^[n] x = visit n (J,x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,visit]

theorem sync_within (h : graphAt J) (ch : ChaosAt J) (η : ℝ) (pos : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∀ x ∈ coreAt J, ∀ y ∈ coreAt J,
      ∀ L : ℝ, totalTime n (J,x) ≤ L → totalTime n (J,y) ≤ L →
      (∀ t : ℝ, 0 ≤ t → t ≤ L → dist (flow J (x,t)) (flow J (y,t)) < ε) →
      |totalTime n (J,x) - totalTime n (J,y)| < 1 ∧
      dist ((nextAt J)^[n] x) ((nextAt J)^[n] y) < η := by
  obtain ⟨δ,d,hit⟩ := gap_dist h ch η pos
  refine ⟨min δ η,lt_min d pos,?_⟩
  intro n x hx y hy L left right close
  have smaller : EndGap J (min δ η) η :=
    fun v hv w hw s hs le near => hit v hv w hw s hs le (near.trans_le (min_le_left _ _))
  rw [visits,visits]
  exact aligned h ch smaller (min_le_right _ _) hx hy n close left right

theorem sync_clocks (h : graphAt J) (ch : ChaosAt J) (η : ℝ) (pos : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∀ x ∈ coreAt J, ∀ y ∈ coreAt J,
      (∀ t : ℝ, 0 ≤ t → t ≤ 19*(n:ℝ) → dist (flow J (x,t)) (flow J (y,t)) < ε) →
      |totalTime n (J,x) - totalTime n (J,y)| < 1 ∧
      dist ((nextAt J)^[n] x) ((nextAt J)^[n] y) < η := by
  obtain ⟨ε,p,clocks⟩ := sync_within h ch η pos
  exact ⟨ε,p,fun n x hx y hy =>
    clocks n x hx y hy _ (core_track h ch hx n).2.2.1 (core_track h ch hy n).2.2.1⟩

theorem sync_dist (h : graphAt J) (ch : ChaosAt J) (η : ℝ) (pos : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∀ x ∈ coreAt J, ∀ y ∈ coreAt J,
      (∀ t : ℝ, 0 ≤ t → t ≤ 19*(n:ℝ) → dist (flow J (x,t)) (flow J (y,t)) < ε) →
      dist ((nextAt J)^[n] x) ((nextAt J)^[n] y) < η := by
  obtain ⟨ε,p,clocks⟩ := sync_clocks h ch η pos
  exact ⟨ε,p,fun n x hx y hy close => (clocks n x hx y hy close).2⟩

end HH12

#print axioms HH12.core_track
#print axioms HH12.sync_within
#print axioms HH12.sync_clocks
#print axioms HH12.sync_dist


````

### `formal/AllTimeTwelve.lean`

````lean
<!-- R12 formal/AllTimeTwelve.lean 5240 70495ef06ad8ad4fc9001febedef8845105aeb4ecf94d2add9c14922d858168d -->
import SweepTwelve

/-!
# A two-sided flow for the original differential equation

Each state in the sweep lies on exactly one complete physical trajectory.
Construct negative times using inverse homeomorphisms on the sweep. On
any bounded time interval the action can then be written using only
a fixed inverse and forward evolution. This gives joint continuity and
the differential equation on both sides of time zero.
-/
noncomputable section
namespace HH12
open HHHit HH26 HH8 HH9 Set Topology Filter

structure AllTime (J : ℝ) (F : ℝ → swept J → swept J) : Prop where
  joint : Continuous (Function.uncurry F)
  start : ∀ x, F 0 x = x
  add : ∀ s t x, F (s+t) x = F t (F s x)
  forward : ∀ t, 0 ≤ t → ∀ x, (F t x).val = flow J (x.val,t)
  solves : ∀ x t, HasDerivAt (fun u => (F u x).val) (field J (F t x).val) t
  regular : ∀ x t, field J (F t x).val ≠ 0

variable {J : ℝ} {F : ℝ → swept J → swept J}

theorem AllTime.homeo (a : AllTime J F) (t : ℝ) :
    ∃ f : swept J ≃ₜ swept J, ∀ x, f x = F t x := by
  have ct (s : ℝ) : Continuous (F s) :=
    a.joint.comp (continuous_const.prodMk continuous_id)
  exact ⟨⟨⟨F t,F (-t),fun x => by rw [← a.add,add_neg_cancel,a.start],
    fun x => by rw [← a.add,neg_add_cancel,a.start]⟩,ct t,ct (-t)⟩,fun _ => rfl⟩

theorem swept_regular (h : ChaosAt J) {y : State} (hy : y ∈ swept J) :
    field J y ≠ 0 := by
  intro zero
  have safe := swept_safe h hy
  obtain ⟨x,hx,s,hs,rfl⟩ := hy
  obtain ⟨st,hit,_⟩ := core_flight h hx
  have c := flow_complete (wide h)
  have eq : flow J (flow J (x,s),waitAt J x-s) = flow J (x,s) := by
    apply c.agree safe (f := fun _ => flow J (x,s)) rfl (sub_nonneg.mpr hs.2)
    intro u _
    rw [zero]
    exact hasDerivAt_const _ _
  rw [← c.add st.2.1 hs.1 (sub_nonneg.mpr hs.2),add_sub_cancel] at eq
  have up := hit.up
  rw [eq,zero] at up
  exact lt_irrefl (0:ℝ) up

private theorem shift_exists (h : ChaosAt J) (t : ℝ) :
    ∃ g : swept J ≃ₜ swept J, ∀ r : ℝ, 0 ≤ r → 0 ≤ t+r → ∀ x : swept J,
      flow J ((g x).val,r) = flow J (x.val,t+r) := by
  have c := flow_complete (wide h)
  rcases le_total 0 t with pos|neg
  · obtain ⟨g,eq⟩ := flow_homeo h t pos
    refine ⟨g,?_⟩
    intro r hr _ x
    rw [eq,c.add (swept_safe h x.property) pos hr]
  · obtain ⟨f,eq⟩ := flow_homeo h (-t) (neg_nonneg.mpr neg)
    refine ⟨f.symm,?_⟩
    intro r _ hr x
    have inv := eq (f.symm x)
    rw [f.apply_symm_apply] at inv
    calc
      _ = flow J ((f.symm x).val,-t+(t+r)) := by rw [neg_add_cancel_left]
      _ = _ := by
        rw [c.add (swept_safe h (f.symm x).property) (neg_nonneg.mpr neg) hr,← inv]

theorem all_time (h : ChaosAt J) : ∃ F, AllTime J F := by
  have c := flow_complete (wide h)
  choose g shift using shift_exists h
  let G : ℝ → swept J → swept J := fun t x => g t x
  have forward (t : ℝ) (ht : 0 ≤ t) (x : swept J) : (G t x).val = flow J (x.val,t) := by
    have eq := shift t 0 le_rfl (by simpa using ht) x
    rw [c.start,add_zero] at eq
    exact eq
  have act (s t : ℝ) (x : swept J) : G (s+t) x = G t (G s x) := by
    let r := |s|+|t|
    have pos : 0 ≤ r := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have tr : 0 ≤ t+r := by unfold r; linarith only [neg_le_abs t,abs_nonneg s]
    have st : 0 ≤ s+t+r := by unfold r; linarith only [neg_le_abs t,neg_le_abs s]
    apply Subtype.ext
    apply c.injOn pos (swept_safe h (G (s+t) x).property) (swept_safe h (G t (G s x)).property)
    change flow J ((g (s+t) x).val,r) = flow J ((g t (g s x)).val,r)
    rw [shift _ _ pos st,shift _ _ pos tr,shift _ _ tr (by rwa [← add_assoc]),add_assoc]
  have localEq (b t : ℝ) (ht : 0 ≤ t+b) (x : swept J) :
      (G t x).val = flow J ((G (-b) x).val,t+b) := by
    rw [← forward _ ht,← act,show -b+(t+b) = t by ring]
  refine ⟨G,?_,?_,act,forward,?_,fun x t => swept_regular h (G t x).property⟩
  · apply continuous_induced_rng.mpr
    change Continuous (fun z : ℝ × swept J => (G z.1 z.2).val)
    apply continuous_iff_continuousAt.mpr
    intro z
    let b := 1-z.1
    have pos : 0 < z.1+b := by unfold b; linarith
    have ct : Continuous (fun q : ℝ × swept J => flow J ((G (-b) q.2).val,q.1+b)) :=
      c.joint.comp ((continuous_subtype_val.comp
        ((g (-b)).continuous.comp continuous_snd)).prodMk (continuous_fst.add continuous_const))
    have near : ∀ᶠ q : ℝ × swept J in 𝓝 z, 0 < q.1+b :=
      (continuous_fst.add continuous_const).continuousAt.eventually (lt_mem_nhds pos)
    exact ct.continuousAt.congr_of_eventuallyEq (near.mono fun q hq => localEq b _ hq.le _)
  · intro x
    apply Subtype.ext
    rw [forward _ le_rfl,c.start]
  · intro x t
    let b := 1-t
    have pos : 0 < t+b := by unfold b; linarith
    have de := (c.solves _ (swept_safe h (G (-b) x).property) _ pos.le).comp_add_const t b
    have near : ∀ᶠ u : ℝ in 𝓝 t, 0 < u+b :=
      (continuous_id'.add continuous_const).continuousAt.eventually (lt_mem_nhds pos)
    rw [localEq b t pos.le x]
    exact de.congr_of_eventuallyEq (near.mono fun u hu => localEq b _ hu.le _)

end HH12

#print axioms HH12.AllTime.homeo
#print axioms HH12.swept_regular
#print axioms HH12.all_time

````

### `formal/FiniteTwelve.lean`

````lean
<!-- R12 formal/FiniteTwelve.lean 7801 6f88a57392037c8d240d97d88baa6a575f6df9711943b157366a0d6c21d7866a -->
import SampleTwelve

/-!
# Finiteness of entropy in physical time

The field has a Lipschitz bound on the compact sweep. Grönwall bounds
the growth of distances in one millisecond by some integer D ≥ 1.
A grid with step 1/(M*D^n) then distinguishes the points of any
n-step dynamical net of radius greater than 1/M. The four coordinates
give a common entropy bound log(D^4) independent of the radius.
-/
noncomputable section
namespace HH12

open HHHit HH26 HH9 Set Dynamics ExpGrowth Filter
open scoped ENat ENNReal

variable {J : ℝ}

private theorem lipschitz_tick (ch : ChaosAt J) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ x ∈ swept J, ∀ y ∈ swept J,
      dist (tick J x) (tick J y) ≤ D * dist x y := by
  have c := flow_complete (wide ch)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (swept_compact ch) (field_C1 J).locallyLipschitz.locallyLipschitzOn
  obtain ⟨D,hD⟩ := exists_nat_gt (Real.exp K)
  have pos : 0 < D := by exact_mod_cast (Real.exp_pos _).trans hD
  refine ⟨D,pos,?_⟩
  intro x hx y hy
  have live (z : State) (hz : z ∈ swept J) (t : ℝ) (ht : 0 ≤ t) :
      flow J (z,t) ∈ swept J := (swept_invariant ch t ht).subset ⟨z,hz,rfl⟩
  have bound := dist_le_of_trajectories_ODE_of_mem
    (s := fun _ => swept J) (v := fun _ => field J)
    (f := fun t => flow J (x,t)) (g := fun t => flow J (y,t))
    (a := 0) (b := 1) (δ := dist x y) (K := K) (fun _ _ => hK)
    (fun t ht => (c.solves x (swept_safe ch hx) t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (c.solves x (swept_safe ch hx) t ht.1).hasDerivWithinAt)
    (fun t ht => live x hx t ht.1)
    (fun t ht => (c.solves y (swept_safe ch hy) t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (c.solves y (swept_safe ch hy) t ht.1).hasDerivWithinAt)
    (fun t ht => live y hy t ht.1) (by simp [c.start])
    1 ⟨zero_le_one,le_rfl⟩
  simp only [sub_zero,mul_one] at bound
  exact bound.trans ((mul_le_mul_of_nonneg_left hD.le dist_nonneg).trans_eq (mul_comm _ _))

private def cell (N : ℕ) (x : ℝ) := ⌊(x+20)*N⌋₊

private theorem cell_lt {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Ioo (-20:ℝ) 130) :
    cell N x < 150*N := by
  apply (Nat.floor_lt (mul_nonneg (by linarith only [hx.1]) (Nat.cast_nonneg _))).mpr
  push_cast
  exact mul_lt_mul_of_pos_right (by linarith only [hx.2]) (by exact_mod_cast hN)

private theorem cell_close {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hx : x ∈ Ioo (-20:ℝ) 130) (hy : y ∈ Ioo (-20:ℝ) 130)
    (same : cell N x = cell N y) : dist x y < 1 / (N : ℝ) := by
  have pos : (0:ℝ) < N := by exact_mod_cast hN
  have bound (w : ℝ) (hw : w ∈ Ioo (-20:ℝ) 130) :
      (cell N w : ℝ) ≤ (w+20)*N ∧ (w+20)*N < (cell N w : ℝ)+1 :=
    ⟨Nat.floor_le (mul_nonneg (by linarith only [hw.1]) pos.le),Nat.lt_floor_add_one _⟩
  have a := bound x hx
  have b := bound y hy
  rw [same] at a
  rw [Real.dist_eq,lt_div_iff₀ pos,← abs_of_pos pos,← abs_mul,abs_lt]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

private def code (N : ℕ) (x : State) :=
  (cell N x.1,cell N x.2.1,cell N x.2.2.1,cell N x.2.2.2)

private def grid (N : ℕ) :=
  let r := Finset.range (150*N)
  r ×ˢ r ×ˢ r ×ˢ r

private theorem coordinates {x : State} (hx : Safe x) :
    x.1 ∈ Ioo (-20:ℝ) 130 ∧ x.2.1 ∈ Ioo (-20:ℝ) 130 ∧
    x.2.2.1 ∈ Ioo (-20:ℝ) 130 ∧ x.2.2.2 ∈ Ioo (-20:ℝ) 130 := by
  have gate : Ioo (0:ℝ) 1 ⊆ Ioo (-20:ℝ) 130 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  exact ⟨hx.1,gate hx.2.1,gate hx.2.2.1,gate hx.2.2.2⟩

private theorem code_mem {N : ℕ} (hN : 0 < N) {x : State} (hx : Safe x) :
    code N x ∈ grid N := by
  obtain ⟨a,b,c,d⟩ := coordinates hx
  simp only [code,grid,Finset.mem_product,Finset.mem_range]
  exact ⟨cell_lt hN a,cell_lt hN b,cell_lt hN c,cell_lt hN d⟩

private theorem code_close {N : ℕ} (hN : 0 < N) {x y : State} (hx : Safe x) (hy : Safe y)
    (same : code N x = code N y) : dist x y < 1 / (N : ℝ) := by
  obtain ⟨a,b,c,d⟩ := coordinates hx
  obtain ⟨e,f,g,h⟩ := coordinates hy
  simp only [code,Prod.mk.injEq] at same
  simp only [Prod.dist_eq,max_lt_iff]
  exact ⟨cell_close hN a e same.1,cell_close hN b f same.2.1,
    cell_close hN c g same.2.2.1,cell_close hN d h same.2.2.2⟩

private theorem tick_dist (ch : ChaosAt J) {D : ℕ}
    (lip : ∀ x ∈ swept J, ∀ y ∈ swept J, dist (tick J x) (tick J y) ≤ D * dist x y)
    {x y : State} (hx : x ∈ swept J) (hy : y ∈ swept J) (n : ℕ) :
    dist ((tick J)^[n] x) ((tick J)^[n] y) ≤ (D : ℝ)^n * dist x y := by
  have stable : MapsTo (tick J) (swept J) (swept J) :=
    fun z hz => (swept_invariant ch 1 zero_le_one).subset ⟨z,hz,rfl⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (lip _ (stable.iterate n hx) _ (stable.iterate n hy)).trans
      (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

private theorem tick_net_bound (ch : ChaosAt J) {D : ℕ} (hD : 1 ≤ D)
    (lip : ∀ x ∈ swept J, ∀ y ∈ swept J, dist (tick J x) (tick J y) ≤ D * dist x y)
    {ε : ℝ} (hp : 0 < ε) {M : ℕ} (hpM : 0 < M) (hm : 1 / (M:ℝ) < ε) (n : ℕ) :
    netMaxcard (tick J) (swept J) {p : State × State | dist p.1 p.2 < ε} n ≤
      (((150*M)^4 * (D^4)^n : ℕ) : ℕ∞) := by
  let N := M * D^n
  have dn : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have pos : 0 < (D:ℝ) := zero_lt_one.trans_le dn
  have hN : 0 < N := Nat.mul_pos hpM (pow_pos hD n)
  refine iSup₂_le fun s hs => Nat.cast_le.mpr ?_
  have into : MapsTo (code N) (s : Set State) (grid N : Set (ℕ × ℕ × ℕ × ℕ)) :=
    fun _ hz => code_mem hN (swept_safe ch (hs.1 hz))
  have inj : InjOn (code N) (s : Set State) := by
    intro x hx y hy same
    have a := hs.1 hx
    have b := hs.1 hy
    have close := code_close hN (swept_safe ch a) (swept_safe ch b) same
    have small : (D : ℝ)^n * dist x y < 1 / (M:ℝ) := by
      rw [mul_comm,← lt_div_iff₀ (pow_pos pos n),div_div]
      simpa only [N,Nat.cast_mul,Nat.cast_pow] using close
    have near (k : ℕ) (hk : k < n) :
        dist ((tick J)^[k] x) ((tick J)^[k] y) < ε :=
      (tick_dist ch lip a b k).trans_lt
        ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ dn hk.le) dist_nonneg).trans_lt
          (small.trans hm))
    by_contra ne
    refine disjoint_left.mp (hs.2 hx hy ne) (mem_ball_dynEntourage.mpr near)
      (mem_ball_dynEntourage.mpr ?_)
    intro k _
    change dist ((tick J)^[k] y) ((tick J)^[k] y) < ε
    simpa using hp
  refine (Finset.card_le_card_of_injOn (code N) into inj).trans_eq ?_
  simp only [grid,Finset.card_product,Finset.card_range,N]
  rw [← mul_assoc 150 M,← pow_right_comm D n 4]
  ring

theorem finite_tick (ch : ChaosAt J) :
    coverEntropy (tick J) (swept J) ≠ ⊤ := by
  obtain ⟨D,hD,lip⟩ := lipschitz_tick ch
  have upper : coverEntropy (tick J) (swept J) ≤ ENNReal.log ((D^4 : ℕ) : ℝ≥0∞) := by
    rw [coverEntropy_eq_iSup_basis_netEntropyEntourage Metric.uniformity_basis_dist]
    refine iSup₂_le fun ε hp => ?_
    obtain ⟨M,more⟩ := exists_nat_gt (1 / ε)
    have pos := (one_div_pos.mpr hp).trans more
    have pm : 0 < M := by exact_mod_cast pos
    have hm : 1 / (M:ℝ) < ε := by
      rw [div_lt_iff₀ pos,mul_comm]
      exact (div_lt_iff₀ hp).mp more
    rw [netEntropyEntourage,← expGrowthSup_pow]
    refine expGrowthSup_le_of_eventually_le (b := (((150*M)^4 : ℕ) : ℝ≥0∞))
      (ENNReal.natCast_ne_top _) (Eventually.of_forall fun n => ?_)
    have b := ENat.toENNReal_mono (tick_net_bound ch hD lip hp pm hm n)
    simpa using b
  exact (upper.trans_lt (ENNReal.log_lt_top_iff.mpr (ENNReal.natCast_lt_top _))).ne

end HH12
#print axioms HH12.finite_tick

````

### `formal/GapTwelve.lean`

````lean
<!-- R12 formal/GapTwelve.lean 4876 4d087741297caf3714506279a57535c55deb9dd01fc4e16d94af07411cbe17a1 -->
import BinaryFactor9

/-!
# Detecting a section visit during another flight

On the compact section core, all hits at a positive elapsed time through
the next return are downward apart from the return itself. A section
state close to a point at least 10 ms into such a flight must therefore
be close to its terminal state and the remaining time must be short.
The estimates are uniform over both section states at a fixed current.
-/
noncomputable section
namespace HH12
open HHHit HH26 HHSection HH8 HH9 Set

variable {J : ℝ}

/-- At a positive elapsed time a core state can coincide with a point on
a flight only at the terminal upward return. -/
private theorem at_return (ch : ChaosAt J) {x y : State} (hx : x ∈ coreAt J)
    (hy : y ∈ coreAt J) {s : ℝ} (pos : 0 < s) (le : s ≤ waitAt J y)
    (e : x = flow J (y,s)) : s = waitAt J y ∧ x = nextAt J y := by
  obtain ⟨_,_,_,_,_,_,hits,_⟩ := ch
  have ret := (hits y hy).2.1
  have eq : s = waitAt J y := by
    apply le.eq_of_not_lt
    intro lt
    obtain ⟨_,_,onSection,up,_⟩ := (hits x hx).1
    rw [e] at onSection up
    exact up.not_ge (ret.earlier s pos lt onSection).le
  exact ⟨eq,by rw [Joint.returned ret,← eq,e]⟩

theorem gap_dist (h : graphAt J) (ch : ChaosAt J) (η : ℝ) (pos : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ coreAt J, ∀ y ∈ coreAt J, ∀ s : ℝ, 10 ≤ s →
      s ≤ waitAt J y → dist x (flow J (y,s)) < ε →
      waitAt J y - s < 1 ∧ dist x (nextAt J y) < η := by
  have keep := ch
  obtain ⟨_,cp,_,_,cn,cw,hits,_⟩ := ch
  let A := coreAt J ×ˢ (coreAt J ×ˢ Icc (10:ℝ) 19)
  let B := {p ∈ A | p.2.2 ≤ waitAt J p.2.1}
  let bad := {p ∈ B | 1 ≤ waitAt J p.2.1 - p.2.2} ∪
             {p ∈ B | η ≤ dist p.1 (nextAt J p.2.1)}
  have ca : IsCompact A := cp.prod (cp.prod isCompact_Icc)
  have wc : ContinuousOn (fun p : State × State × ℝ => waitAt J p.2.1) A :=
    cw.comp continuous_snd.fst.continuousOn (fun _ hp => hp.2.1)
  have nc : ContinuousOn (fun p : State × State × ℝ => nextAt J p.2.1) A :=
    cn.comp continuous_snd.fst.continuousOn (fun _ hp => hp.2.1)
  have cb : IsClosed B := ca.isClosed.isClosed_le continuous_snd.snd.continuousOn wc
  have sub : B ⊆ A := fun _ hp => hp.1
  have compact : IsCompact bad := by
    apply ca.of_isClosed_subset
    · exact (cb.isClosed_le continuousOn_const
        ((wc.mono sub).sub continuous_snd.snd.continuousOn)).union
        (cb.isClosed_le continuousOn_const (continuous_dist.comp_continuousOn
          (continuous_fst.continuousOn.prodMk (nc.mono sub))))
    · rintro p (hp|hp) <;> exact hp.1.1
  let f : State × State × ℝ → ℝ := fun p => dist p.1 (flow J p.2)
  have fc : Continuous f := continuous_fst.dist ((flow_complete h.1).joint.comp continuous_snd)
  have strict : ∀ p ∈ bad, 0 < f p := by
    rintro ⟨x,y,s⟩ hp
    have hb : (x,y,s) ∈ B := by rcases hp with hp|hp <;> exact hp.1
    obtain ⟨⟨hx,hy,lo,_⟩,hi⟩ := hb
    apply dist_pos.mpr
    intro e
    have gt : 0 < s := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10) lo
    obtain ⟨time,hit⟩ := at_return (x:=x) (y:=y) keep hx hy gt hi e
    rcases hp with hp|hp
    · have long : 1 ≤ waitAt J y - s := hp.2
      rw [time,sub_self] at long
      norm_num at long
    · have far : η ≤ dist x (nextAt J y) := hp.2
      rw [hit,dist_self] at far
      exact pos.not_ge far
  have lower : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ bad, ε ≤ f p := by
    by_cases ne : bad.Nonempty
    · obtain ⟨p,hp,low⟩ := compact.exists_isMinOn ne fc.continuousOn
      exact ⟨f p,strict p hp,fun _ hm => low hm⟩
    · exact ⟨1,by norm_num,fun p hp => (ne ⟨p,hp⟩).elim⟩
  obtain ⟨ε,pe,bound⟩ := lower
  refine ⟨ε,pe,?_⟩
  intro x hx y hy s lo hi close
  have hb : (x,y,s) ∈ B := ⟨⟨hx,hy,lo,hi.trans (hits y hy).2.2.2.le⟩,hi⟩
  have avoid : (x,y,s) ∉ bad := fun hp => close.not_ge (bound _ hp)
  exact ⟨lt_of_not_ge fun hn => avoid (Or.inl ⟨hb,hn⟩),
    lt_of_not_ge fun hn => avoid (Or.inr ⟨hb,hn⟩)⟩

/-- An observation close enough to the upward section reads the marker
of the approaching return, even if the two clocks differ. -/
theorem gap (h : graphAt J) (ch : ChaosAt J) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ coreAt J, ∀ y ∈ coreAt J, ∀ s : ℝ, 10 ≤ s →
      s ≤ waitAt J y → dist x (flow J (y,s)) < ε →
      waitAt J y - s < 1 ∧ marked7 x = marked7 (nextAt J y) := by
  obtain ⟨ε,pe,read⟩ := gap_dist h ch (1/10^6) (by norm_num)
  refine ⟨ε,pe,?_⟩
  intro x hx y hy s lo hi close
  obtain ⟨time,near⟩ := read x hx y hy s lo hi close
  have mem : nextAt J y ∈ coreAt J := ch.2.2.1.subset (mem_image_of_mem _ hy)
  exact ⟨time,(Coding.separate (HH.coreSub HH26.domain mem) (HH.coreSub HH26.domain hx) near).symm⟩
end HH12

#print axioms HH12.gap_dist
#print axioms HH12.gap

````

### `formal/GrowthTwelve.lean`

````lean
<!-- R12 formal/GrowthTwelve.lean 3213 5b6c9c9b681a3ebcd846a3b2feb04f50e0c8317f92132796e72724dc262445f6 -->
import BinaryFactor9

/-!
# Entropy transfer under a bounded change in observation length

Assume that sufficiently close g-orbits over m*n observations force
close f-orbits over n observations, uniformly in n. Then every
dynamical net for f is a dynamical net for g at the longer duration
and a suitably smaller scale. Neither map needs to be an iterate
of the other.
-/
noncomputable section
namespace HH12

open Set Uniformity UniformSpace Dynamics ExpGrowth
open scoped ENNReal ENat

variable {X : Type*} [MetricSpace X] {f g : X → X} {K L : Set X}

theorem transfer_net (sub : K ⊆ L) {η ε : ℝ} (hη : 0 < η) {n t : ℕ}
    (closer : ∀ x ∈ K, ∀ y ∈ K,
      (∀ k < t, dist (g^[k] x) (g^[k] y) < ε) →
      ∀ k < n, dist (f^[k] x) (f^[k] y) < η) :
    netMaxcard f K {p : X × X | dist p.1 p.2 < η} n ≤
      netMaxcard g L {p : X × X | dist p.1 p.2 < ε / 2} t := by
  refine iSup₂_le fun s hs => IsDynNetIn.card_le_netMaxcard ?_
  refine ⟨hs.1.trans sub, ?_⟩
  intro x hx y hy ne
  apply disjoint_left.mpr
  intro z zx zy
  have near : ∀ k < n, dist (f^[k] x) (f^[k] y) < η := by
    apply closer x (hs.1 hx) y (hs.1 hy)
    intro k hk
    have a : dist (g^[k] x) (g^[k] z) < ε / 2 := mem_ball_dynEntourage.mp zx k hk
    have b : dist (g^[k] y) (g^[k] z) < ε / 2 := mem_ball_dynEntourage.mp zy k hk
    linarith only [a,b,dist_triangle_right (g^[k] x) (g^[k] y) (g^[k] z)]
  refine disjoint_left.mp (hs.2 hx hy ne) (mem_ball_dynEntourage.mpr near)
    (mem_ball_dynEntourage.mpr ?_)
  intro k _
  change dist (f^[k] y) (f^[k] y) < η
  simpa using hη

theorem transfer_entropy_mul (m : ℕ) (hm : m ≠ 0) (sub : K ⊆ L)
    (transfer : ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, ∀ x ∈ K, ∀ y ∈ K,
        (∀ k < m*n, dist (g^[k] x) (g^[k] y) < ε) →
        ∀ k < n, dist (f^[k] x) (f^[k] y) < η) :
    coverEntropy f K ≤ m * coverEntropy g L := by
  rw [coverEntropy_eq_iSup_basis_netEntropyEntourage Metric.uniformity_basis_dist f K]
  refine iSup₂_le fun η hη => ?_
  obtain ⟨ε,hε,closer⟩ := transfer η hη
  let V := {p : X × X | dist p.1 p.2 < ε / 2}
  have hv : V ∈ 𝓤 X := Metric.dist_mem_uniformity (half_pos hε)
  have mono : Monotone (fun n : ℕ => (netMaxcard g L V n : ℝ≥0∞)) :=
    fun _ _ le => ENat.toENNReal_mono (netMaxcard_monotone_time g L V le)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (netEntropyEntourage_le_coverEntropy g L hv) (Nat.cast_nonneg' m))
  rw [netEntropyEntourage,netEntropyEntourage,← mono.expGrowthSup_comp_mul hm]
  exact expGrowthSup_monotone fun n =>
    ENat.toENNReal_mono (transfer_net sub hη (closer n))

/-- One observation is one return for f and one millisecond for g. -/
theorem transfer_entropy (sub : K ⊆ L)
    (transfer : ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, ∀ x ∈ K, ∀ y ∈ K,
        (∀ k < 19*n, dist (g^[k] x) (g^[k] y) < ε) →
        ∀ k < n, dist (f^[k] x) (f^[k] y) < η) :
    coverEntropy f K ≤ 19 * coverEntropy g L := by
  simpa using transfer_entropy_mul 19 (by decide) sub transfer

end HH12
#print axioms HH12.transfer_entropy_mul
#print axioms HH12.transfer_entropy

````

### `formal/PhysicalTwelve.lean`

````lean
<!-- R12 formal/PhysicalTwelve.lean 8481 45c77cc28d6b0a82770bd00fa88019158a32bf8e7c5902e204e2c75ef2b8982b -->
import AllTimeTwelve

/-!
# Complete physical trajectories and the exact times of upward crossings

Every trajectory in the swept set admits a bi-infinite list of successive
upward contacts. Every permitted bi-infinite graph path occurs on such a
trajectory. At contacts strictly between listed times, the derivative
of voltage is negative. Uniqueness compares against any complete solution
of the original equations, even without a prior bound on that solution.
-/
noncomputable section
namespace HH12
open HHHit HH26 HH8 HH9 Set

variable {J : ℝ} {F : ℝ → swept J → swept J}

theorem AllTime.unique (a : AllTime J F) (h : ChaosAt J) (x : swept J)
    (y : ℝ → State) (initial : y 0 = x.val)
    (ode : ∀ t, HasDerivAt y (field J (y t)) t) :
    ∀ t, y t = (F t x).val := by
  intro t
  rcases le_total 0 t with pos|neg
  · rw [a.forward t pos]
    exact ((flow_complete (wide h)).agree (swept_safe h x.property) initial pos
      (fun u _ => ode u)).symm
  · have endpt : y (-t+t) = (F (-t+t) x).val := by
      rw [neg_add_cancel,initial,a.start]
    have eq := shared_past (f := fun u => y (u+t)) (g := fun u => (F (u+t) x).val)
      (J := J) (neg_nonneg.mpr neg) le_rfl
      (fun u _ => (ode (u+t)).comp_add_const u t)
      (fun u _ => (a.solves x (u+t)).comp_add_const u t) endpt
    simpa only [sub_self,zero_add] using eq

structure SpikeTrain (J : ℝ) (y : ℝ → State) (T : ℤ → ℝ) : Prop where
  inc : StrictMono T
  grid : ∀ t, ∃ k, T k ≤ t ∧ t < T (k+1)
  physical : ∀ t, Safe (y t) ∧ HasDerivAt y (field J (y t)) t ∧ field J (y t) ≠ 0
  core : ∀ k, y (T k) ∈ coreAt J
  duration : ∀ k, T (k+1) - T k = waitAt J (y (T k))
  bounds : ∀ k, 15 < T (k+1) - T k ∧ T (k+1) - T k < 19
  between : ∀ k t, T k < t → t < T (k+1) → (y t).1 = 9/2 → (field J (y t)).1 < 0
  contacts : ∀ t, (y t).1 = 9/2 ∧ 0 < (field J (y t)).1 ↔ ∃ k, t = T k

/-- The clock recursion from Stitch with an arbitrary initial offset. -/
private def stamp (d : ℤ → ℝ) (s : ℝ) (k : ℤ) :=
  Int.inductionOn' (motive := fun _ => ℝ) k 0 s
    (fun i _ r => r + d i) (fun i _ r => r - d (i-1))

private theorem at_zero (d : ℤ → ℝ) (s : ℝ) : stamp d s 0 = s := by
  unfold stamp
  rw [Int.inductionOn'_self]

private theorem increment (d : ℤ → ℝ) (s : ℝ) (k : ℤ) :
    stamp d s (k+1) - stamp d s k = d k := by
  by_cases h : 0 ≤ k
  · unfold stamp
    rw [Int.inductionOn'_add_one h]
    exact add_sub_cancel_left _ _
  · have h' : k+1 ≤ 0 := by omega
    have dec : stamp d s (k+1-1) = stamp d s (k+1) - d (k+1-1) := by
      unfold stamp
      rw [Int.inductionOn'_sub_one h']
    rw [add_sub_cancel_right] at dec
    linarith only [dec]

private theorem grid {T : ℤ → ℝ} (step : ∀ k, 15 < T (k+1) - T k) :
    StrictMono T ∧ ∀ t, ∃ k, T k ≤ t ∧ t < T (k+1) := by
  have inc : StrictMono T := strictMono_int_of_lt_succ fun k => by linarith only [step k]
  have mono : Monotone (fun k : ℤ => T k - (k : ℝ)) := by
    apply monotone_int_of_le_succ
    intro k
    push_cast
    linarith only [step k]
  refine ⟨inc,fun t => ?_⟩
  obtain ⟨n,hn⟩ := exists_int_lt (min 0 (t-T 0))
  obtain ⟨m,hm⟩ := exists_int_gt (max 0 (t-T 0))
  obtain ⟨hn₀,hn₁⟩ := lt_min_iff.mp hn
  obtain ⟨hm₀,hm₁⟩ := max_lt_iff.mp hm
  have neg : n ≤ 0 := by exact_mod_cast hn₀.le
  have pos : 0 ≤ m := by exact_mod_cast hm₀.le
  have TN := mono neg
  have TM := mono pos
  simp only [Int.cast_zero] at TN TM
  have low : T n ≤ t := by linarith only [TN,hn₁]
  have high : t < T m := by linarith only [TM,hm₁]
  obtain ⟨k,hk,greatest⟩ := Int.exists_greatest_of_bdd (P := fun i => T i ≤ t)
    ⟨m,fun i hi => (inc.lt_iff_lt.mp (hi.trans_lt high)).le⟩ ⟨n,low⟩
  exact ⟨k,hk,lt_of_not_ge (fun h => (lt_add_one k).not_ge (greatest (k+1) h))⟩

private theorem train (a : AllTime J F) (h : ChaosAt J) (x : swept J)
    {v : ℤ → State} (full : v ∈ HH.full (nextAt J) HH26.domain)
    (s : ℝ) (init : (F s x).val = v 0) :
    ∃ T : ℤ → ℝ, T 0 = s ∧ SpikeTrain J (fun t => (F t x).val) T ∧
      ∀ k, (F (T k) x).val = v k := by
  let T := stamp (fun k => waitAt J (v k)) s
  have first (k : ℤ) := core_flight h (HH.coreShift full k)
  have step (k : ℤ) : T (k+1) - T k = waitAt J (v k) := increment _ _ k
  have T0 : T 0 = s := at_zero _ _
  have gap (k : ℤ) : 15 < T (k+1) - T k ∧ T (k+1) - T k < 19 := by
    rw [step]
    exact (first k).2.2
  have hit (k : ℤ) :
      flow J (v k,waitAt J (v k)) = v (k+1) :=
    (Joint.returned (first k).2.1).symm.trans (mem_iInter.mp full k).2
  have cont (k : ℤ) :
      flow J ((F (T k) x).val,waitAt J (v k)) = (F (T (k+1)) x).val := by
    rw [← a.forward _ (first k).2.1.pos.le,← a.add,← step k,add_sub_cancel]
  have eq (k : ℤ) : (F (T k) x).val = v k := by
    induction k using Int.induction_on with
    | zero => rw [T0,init]
    | succ m ih =>
      rw [← cont,ih,hit]
    | pred m ih =>
      let i : ℤ := -(m:ℤ)-1
      have upper : (F (T (i+1)) x).val = v (i+1) := by
        simpa only [i,sub_add_cancel] using ih
      apply (flow_complete (wide h)).injOn (first i).2.1.pos.le
        (swept_safe h (F (T i) x).property) (first i).1.2.1
      exact (cont i).trans (upper.trans (hit i).symm)
  obtain ⟨inc,cover⟩ := grid (T := T) (fun k => (gap k).1)
  have onCore (k : ℤ) : (F (T k) x).val ∈ coreAt J := by
    rw [eq]
    exact HH.coreShift full k
  have down (k : ℤ) (t : ℝ) (lo : T k < t) (hi : t < T (k+1))
      (contact : (F t x).val.1 = 9/2) : (field J (F t x).val).1 < 0 := by
    have pos := sub_pos.mpr lo
    have small : t - T k < waitAt J (v k) := by rw [← step]; linarith only [hi]
    have flight : (F t x).val = flow J (v k,t-T k) := by
      rw [← eq k,← a.forward _ pos.le,← a.add,add_sub_cancel]
    rw [flight] at contact ⊢
    exact (first k).2.1.earlier _ pos small contact
  refine ⟨T,T0,⟨inc,cover,fun t => ⟨swept_safe h (F t x).property,a.solves x t,a.regular x t⟩,
    onCore,?_,gap,down,?_⟩,eq⟩
  · intro k
    rw [eq,step]
  intro t
  constructor
  · rintro ⟨contact,up⟩
    obtain ⟨k,lo,hi⟩ := cover t
    rcases lo.eq_or_lt with e|lt
    · exact ⟨k,e.symm⟩
    exact (up.not_ge (down k t lt hi contact).le).elim
  · rintro ⟨k,rfl⟩
    have st := (core_flight h (onCore k)).1
    exact ⟨st.2.2.1,st.2.2.2.1⟩

theorem AllTime.paths (a : AllTime J F) (h : ChaosAt J) (p : ℤ → ℤ) (hp : HH.Path p) :
    ∃ x : swept J, ∃ T : ℤ → ℝ, T 0 = 0 ∧ SpikeTrain J (fun t => (F t x).val) T ∧
      ∀ k, (F (T k) x).val ∈ patch (p k) := by
  obtain ⟨v,hv⟩ := h.1 p hp
  have full : v ∈ HH.full (nextAt J) HH26.domain := by
    refine mem_iInter.mpr (fun k => ⟨subset_domain (hp.bounds k) (hv k).1,?_⟩)
    exact (Joint.returned (hv k).2.1).trans (hv k).2.2
  let x : swept J := ⟨v 0,in_swept h (HH.coreShift full 0)⟩
  obtain ⟨T,T0,spikes,eq⟩ := train a h x full 0 (by rw [a.start])
  exact ⟨x,T,T0,spikes,fun k => by rw [eq]; exact (hv k).1⟩

theorem AllTime.upward (a : AllTime J F) (h : ChaosAt J) (x : swept J) :
    ∃ T : ℤ → ℝ, T 0 ≤ 0 ∧ 0 < T 1 ∧ SpikeTrain J (fun t => (F t x).val) T := by
  have origin : ∃ s : ℝ, s ≤ 0 ∧ (F s x).val ∈ coreAt J ∧ 0 < s+waitAt J (F s x).val := by
    obtain ⟨z,hz,r,hr,e⟩ := x.property
    obtain ⟨_,hit,_⟩ := core_flight h hz
    rcases hr.2.eq_or_lt with eq|lt
    · have mem : x.val ∈ coreAt J := by
        rw [← e,eq,← Joint.returned hit]
        exact h.2.2.1.subset ⟨z,hz,rfl⟩
      refine ⟨0,le_rfl,?_⟩
      rw [a.start,zero_add]
      exact ⟨mem,(core_flight h mem).2.1.pos⟩
    · have same : (F (-r) x).val = z := by
        apply (flow_complete (wide h)).injOn hr.1
          (swept_safe h (F (-r) x).property) (core_flight h hz).1.2.1
        change flow J ((F (-r) x).val,r) = flow J (z,r)
        rw [← a.forward _ hr.1,← a.add,neg_add_cancel,a.start,e]
      refine ⟨-r,neg_nonpos.mpr hr.1,?_⟩
      rw [same]
      exact ⟨hz,by linarith only [lt]⟩
  obtain ⟨s,neg,mem,high⟩ := origin
  obtain ⟨v,full,e⟩ := mem
  obtain ⟨T,T0,spikes,_⟩ := train a h x full s e.symm
  have eq := spikes.duration 0
  rw [zero_add,T0] at eq
  exact ⟨T,T0.le.trans neg,by linarith only [high,eq],spikes⟩
end HH12

#print axioms HH12.AllTime.unique
#print axioms HH12.AllTime.paths
#print axioms HH12.AllTime.upward

````

### `formal/SampleTwelve.lean`

````lean
<!-- R12 formal/SampleTwelve.lean 3007 77970eeada040b0448297a049bced1750ffe8902fe00518bcb61a802ebe4664e -->
import SweepTwelve

/-!
# Recovering continuous observation from fixed-time samples

The interpolation is on the compact sweep, on which the physical flow law
holds. The last sample controls its entire following interval, including
the right endpoint. All times and sampling periods are in milliseconds.
-/
noncomputable section
namespace HH12
open HHHit HH26 HHSection HH8 HH9 Set Function

def sample (J τ : ℝ) (x : State) : State := flow J (x,τ)

variable {J τ : ℝ} {x y : State}

theorem sampled (ch : ChaosAt J) (ht : 0 ≤ τ) (hx : x ∈ swept J) (k : ℕ) :
    (sample J τ)^[k] x = flow J (x,(k:ℝ)*τ) := by
  have c := flow_complete (wide ch)
  induction k with
  | zero => simp [c.start]
  | succ k ih =>
    rw [iterate_succ_apply',ih,Nat.cast_succ,add_mul,one_mul,
      c.add (swept_safe ch hx) (mul_nonneg (Nat.cast_nonneg k) ht) ht]
    rfl

private theorem brackets {m : ℕ} (hm : 0 < m) {t : ℝ}
    (lo : 0 ≤ t) (hi : t ≤ m*τ) :
    ∃ k < m, (k:ℝ)*τ ≤ t ∧ t ≤ (k:ℝ)*τ + τ := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hi
    rcases le_or_gt ((m:ℝ)*τ) t with h|h
    · exact ⟨m,lt_add_one m,h,hi⟩
    have pos : 0 < m := by
      by_contra! bad
      rw [show m = 0 by omega,Nat.cast_zero,zero_mul] at h
      exact lo.not_gt h
    obtain ⟨k,hk,l,r⟩ := ih pos h.le
    exact ⟨k,by omega,l,r⟩

/-- One modulus works for all observation lengths at this fixed current and period. -/
theorem interpolate (ch : ChaosAt J) (ht : 0 < τ) (η : ℝ) (hp : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, 0 < m → ∀ x ∈ swept J, ∀ y ∈ swept J,
      (∀ k < m, dist ((sample J τ)^[k] x) ((sample J τ)^[k] y) < ε) →
      ∀ t : ℝ, 0 ≤ t → t ≤ m*τ → dist (flow J (x,t)) (flow J (y,t)) < η := by
  have c := flow_complete (wide ch)
  have compact : IsCompact (swept J ×ˢ Icc (0:ℝ) τ) := (swept_compact ch).prod isCompact_Icc
  obtain ⟨ε,pos,close⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous c.joint.continuousOn) η hp
  refine ⟨ε,pos,?_⟩
  intro m hm x hx y hy near t lo hi
  obtain ⟨k,hk,left,right⟩ := brackets hm lo hi
  have a := near k hk
  rw [sampled ch ht.le hx,sampled ch ht.le hy] at a
  have b : 0 ≤ (k:ℝ)*τ := mul_nonneg (Nat.cast_nonneg k) ht.le
  have rem : t - (k:ℝ)*τ ∈ Icc (0:ℝ) τ :=
    ⟨sub_nonneg.mpr left,sub_le_iff_le_add'.mpr right⟩
  have inside (v : State) (hv : v ∈ swept J) : flow J (v,k*τ) ∈ swept J :=
    (swept_invariant ch _ b).subset ⟨v,hv,rfl⟩
  have e (v : State) (hv : v ∈ swept J) :
      flow J (flow J (v,k*τ),t-k*τ) = flow J (v,t) := by
    rw [← c.add (swept_safe ch hv) b rem.1,add_sub_cancel]
  rw [← e x hx,← e y hy]
  apply close _ ⟨inside x hx,rem⟩ _ ⟨inside y hy,rem⟩
  rw [Prod.dist_eq]
  exact max_lt a (by simpa only [dist_self] using pos)

end HH12

#print axioms HH12.sampled
#print axioms HH12.interpolate

````

### `formal/ScaleTwelve.lean`

````lean
<!-- R12 formal/ScaleTwelve.lean 2535 b9269b636cde62d0fc79c9a808ea86f85e1b78d712ecddb309858d0f6a2913b5 -->
import GrowthTwelve
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Entropy transfer with a real ratio of sampling rates

The extra fraction of a time step lost by rounding the observation
count up to an integer vanishes after dividing by the orbit length.
-/
noncomputable section
namespace HH12

open Set Filter Topology Uniformity UniformSpace Dynamics ExpGrowth
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {f g : X → X} {K L : Set X}

/-- An arbitrary sequence of observation lengths with positive finite
asymptotic ratio suffices for the entropy comparison. -/
theorem transfer_ratio {a : ℝ} (ha : 0 < a) {v : ℕ → ℕ}
    (ratio : Tendsto (fun n => (v n : ℝ) / n) atTop (𝓝 a)) (sub : K ⊆ L)
    (transfer : ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, ∀ x ∈ K, ∀ y ∈ K,
        (∀ k < v n, dist (g^[k] x) (g^[k] y) < ε) →
        ∀ k < n, dist (f^[k] x) (f^[k] y) < η) :
    coverEntropy f K ≤ (a : EReal) * coverEntropy g L := by
  have scale : Tendsto (fun n => (v n : EReal) / n) atTop (𝓝 (a : EReal)) :=
    EReal.tendsto_coe.mpr ratio
  rw [coverEntropy_eq_iSup_basis_netEntropyEntourage Metric.uniformity_basis_dist f K]
  refine iSup₂_le fun η hη => ?_
  obtain ⟨ε,hε,closer⟩ := transfer η hη
  let V := {p : X × X | dist p.1 p.2 < ε / 2}
  have hv : V ∈ 𝓤 X := Metric.dist_mem_uniformity (half_pos hε)
  have mono : Monotone (fun n : ℕ => (netMaxcard g L V n : ℝ≥0∞)) :=
    fun _ _ le => ENat.toENNReal_mono (netMaxcard_monotone_time g L V le)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (netEntropyEntourage_le_coverEntropy g L hv) (EReal.coe_nonneg.mpr ha.le))
  have eq := mono.expGrowthSup_comp (v := v) scale
    (EReal.coe_ne_zero.mpr ha.ne') (EReal.coe_ne_top a)
  rw [netEntropyEntourage,netEntropyEntourage,← eq]
  exact expGrowthSup_monotone fun n =>
    ENat.toENNReal_mono (transfer_net sub hη (closer n))

theorem transfer_real {a : ℝ} (ha : 0 < a) (sub : K ⊆ L)
    (transfer : ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, ∀ x ∈ K, ∀ y ∈ K,
        (∀ k < ⌈a * (n : ℝ)⌉₊, dist (g^[k] x) (g^[k] y) < ε) →
        ∀ k < n, dist (f^[k] x) (f^[k] y) < η) :
    coverEntropy f K ≤ (a : EReal) * coverEntropy g L :=
  transfer_ratio ha (v := fun n => ⌈a * (n : ℝ)⌉₊)
    ((tendsto_nat_ceil_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop) sub transfer

end HH12
#print axioms HH12.transfer_ratio
#print axioms HH12.transfer_real

````

### `formal/SweepTwelve.lean`

````lean
<!-- R12 formal/SweepTwelve.lean 7206 1b7b05b7c7bdda70af73b7c6e37d3d64a4b3e7195d6cf724574bb65d8488d16a -->
import FlowInstabilityTen
import BinaryFactor9

/-!
# The invariant set in physical phase space

Include each flight, from a section state through to its next return.
The return map is onto the section core. The time maps of the physical
flow are therefore onto the entire set of flights. Injectivity follows
from uniqueness on the safe box. The section is the exact set of upward
contacts in this compact invariant set.
-/
noncomputable section
namespace HH12
open HHHit HH26 HH8 HH9 Set

def swept (J : ℝ) := HH10.sweepOf (coreAt J) (waitAt J) (flow J)
def tick (J : ℝ) (x : State) := flow J (x,1)

variable {J : ℝ}

theorem core_flight (h : ChaosAt J) {x : State} (hx : x ∈ coreAt J) :
    Joint.StartsAt (J,x) ∧ FirstAt J x (waitAt J x) ∧ 15 < waitAt J x ∧ waitAt J x < 19 :=
  h.2.2.2.2.2.2.1 x hx

theorem core_nonempty (h : ChaosAt J) : (coreAt J).Nonempty := by
  obtain ⟨_,_,_,onto,_⟩ := Coding.factor h
  obtain ⟨x,_⟩ := onto (fun _ => false)
  exact ⟨x,x.property⟩

theorem wide (h : ChaosAt J) : Wide J := by
  obtain ⟨_,hx⟩ := core_nonempty h
  exact (core_flight h hx).1.1

theorem in_swept (h : ChaosAt J) : coreAt J ⊆ swept J := by
  intro x hx
  exact ⟨x,hx,0,⟨le_rfl,(core_flight h hx).2.1.pos.le⟩,(flow_complete (wide h)).start _⟩

theorem swept_nonempty (h : ChaosAt J) : (swept J).Nonempty :=
  (core_nonempty h).mono (in_swept h)

theorem swept_safe (h : ChaosAt J) : swept J ⊆ {x | Safe x} := by
  rintro _ ⟨x,hx,s,hs,rfl⟩
  exact (flow_complete (wide h)).safe x (core_flight h hx).1.2.1 s hs.1

theorem swept_compact (h : ChaosAt J) : IsCompact (swept J) := by
  have ct := h.2.2.2.2.2.1
  let R := coreAt J ×ˢ Icc (0:ℝ) 19
  let D := {p ∈ R | p.2 ≤ waitAt J p.1}
  have cr : IsCompact R := h.2.1.prod isCompact_Icc
  have cd : IsCompact D := cr.of_isClosed_subset
    (cr.isClosed.isClosed_le continuous_snd.continuousOn
      (ct.comp continuous_fst.continuousOn (fun _ hp => hp.1))) (fun _ hp => hp.1)
  have eq : swept J = flow J '' D := by
    ext y
    constructor
    · rintro ⟨x,hx,s,hs,rfl⟩
      have le := (core_flight h hx).2.2.2.le
      exact ⟨(x,s),⟨⟨hx,hs.1,hs.2.trans le⟩,hs.2⟩,rfl⟩
    · rintro ⟨⟨x,s⟩,hp,rfl⟩
      exact ⟨x,hp.1.1,s,⟨hp.1.2.1,hp.2⟩,rfl⟩
  rw [eq]
  exact cd.image (flow_complete (wide h)).joint

/-- Upward section contacts in the sweep are precisely the section core. -/
theorem swept_section (h : ChaosAt J) :
    {x ∈ swept J | x.1 = 9/2 ∧ 0 < (field J x).1} = coreAt J := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,s,hs,rfl⟩,v,up⟩
    have hit := (core_flight h hx).2.1
    rcases hs.1.eq_or_lt with eq|pos
    · rw [← eq,(flow_complete (wide h)).start]
      exact hx
    rcases hs.2.eq_or_lt with eq|lt
    · rw [eq,← Joint.returned hit]
      exact h.2.2.1.subset ⟨x,hx,rfl⟩
    exact (up.not_ge (hit.earlier s pos lt v).le).elim
  · intro hy
    have st := (core_flight h hy).1
    exact ⟨in_swept h hy,st.2.2.1,st.2.2.2.1⟩

private theorem short_step (h : ChaosAt J) {t : ℝ}
    (ht : 0 ≤ t) (small : t ≤ 15) : (fun x => flow J (x,t)) '' swept J = swept J := by
  have c := flow_complete (wide h)
  have inv := h.2.2.1
  have bound (v : State) (hv : v ∈ coreAt J) : t ≤ waitAt J v :=
    small.trans (core_flight h hv).2.2.1.le
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,s,hs,rfl⟩,rfl⟩
    obtain ⟨st,hit,_⟩ := core_flight h hx
    change flow J (flow J (x,s),t) ∈ swept J
    rw [← c.add st.2.1 hs.1 ht]
    rcases le_or_gt (s+t) (waitAt J x) with le|gt
    · exact ⟨x,hx,s+t,⟨add_nonneg hs.1 ht,le⟩,rfl⟩
    have hy : nextAt J x ∈ coreAt J := inv.subset ⟨x,hx,rfl⟩
    have pos := sub_nonneg.mpr gt.le
    refine ⟨nextAt J x,hy,s+t-waitAt J x,⟨pos,?_⟩,?_⟩
    · exact le_trans (by linarith only [hs.2]) (bound _ hy)
    · rw [Joint.returned hit,← c.add st.2.1 hit.pos.le pos,add_sub_cancel]
  · rintro _ ⟨x,hx,s,hs,rfl⟩
    rcases le_or_gt t s with le|gt
    · refine ⟨flow J (x,s-t),⟨x,hx,s-t,⟨sub_nonneg.mpr le,
        (sub_le_self _ ht).trans hs.2⟩,rfl⟩,?_⟩
      change flow J (flow J (x,s-t),t) = _
      rw [← c.add (core_flight h hx).1.2.1 (sub_nonneg.mpr le) ht,sub_add_cancel]
    obtain ⟨y,hy,e⟩ := inv.symm.subset hx
    have pos : 0 ≤ waitAt J y + s - t := by linarith only [bound _ hy,hs.1]
    refine ⟨flow J (y,waitAt J y+s-t),⟨y,hy,_,⟨pos,by linarith only [gt]⟩,rfl⟩,?_⟩
    obtain ⟨st,hit,_⟩ := core_flight h hy
    change flow J (flow J (y,waitAt J y+s-t),t) = _
    rw [← c.add st.2.1 pos ht,sub_add_cancel,c.add st.2.1 hit.pos.le hs.1,← Joint.returned hit,e]

theorem swept_invariant (h : ChaosAt J) (t : ℝ) (ht : 0 ≤ t) :
    (fun x => flow J (x,t)) '' swept J = swept J := by
  suffices ∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ 15*n →
      (fun x => flow J (x,s)) '' swept J = swept J by
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact this n t ht (by linarith only [ht,hn])
  intro n
  induction n with
  | zero =>
    intro s hs le
    exact short_step h hs (by norm_num at le; linarith only [le])
  | succ n ih =>
    intro s hs le
    by_cases sm : s ≤ 15
    · exact short_step h hs sm
    have pos : 0 ≤ s-15 := by linarith only [sm]
    have lim : s-15 ≤ 15*n := by rw [Nat.cast_succ] at le; linarith only [le]
    calc
      _ = (fun x => flow J (x,15)) '' ((fun x => flow J (x,s-15)) '' swept J) := by
        rw [image_image]
        apply image_congr
        intro x hx
        rw [← (flow_complete (wide h)).add (swept_safe h hx) pos (by norm_num),sub_add_cancel]
      _ = _ := by rw [ih _ pos lim,short_step h (by norm_num : (0:ℝ) ≤ 15) le_rfl]

theorem flow_homeo (h : ChaosAt J) (t : ℝ) (ht : 0 ≤ t) :
    ∃ f : swept J ≃ₜ swept J, ∀ x, (f x).val = flow J (x.val,t) := by
  let : CompactSpace (swept J) := isCompact_iff_compactSpace.mp (swept_compact h)
  have inv := swept_invariant h t ht
  have c := flow_complete (wide h)
  have bij : BijOn (fun x => flow J (x,t)) (swept J) (swept J) :=
    ⟨mapsTo_iff_image_subset.mpr inv.subset,(c.injOn ht).mono (swept_safe h),inv.symm.subset⟩
  have ct : Continuous (fun x => flow J (x,t)) :=
    c.joint.comp (continuous_id.prodMk continuous_const)
  have cc := ct.continuousOn.mapsToRestrict bij.1
  exact ⟨(Equiv.ofBijective _ bij.bijective).toHomeomorphOfContinuousClosed cc cc.isClosedMap,
    fun _ => rfl⟩

theorem tick_homeo (h : ChaosAt J) :
    ∃ f : swept J ≃ₜ swept J, ∀ x, (f x).val = tick J x.val :=
  flow_homeo h 1 zero_le_one

theorem tick_iterate (h : ChaosAt J) {x : State} (hx : x ∈ swept J) (n : ℕ) :
    (tick J)^[n] x = flow J (x,(n:ℝ)) := by
  have c := flow_complete (wide h)
  induction n with
  | zero => simp [c.start]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ,c.add (swept_safe h hx)
      (Nat.cast_nonneg _) zero_le_one]
    rfl
end HH12

#print axioms HH12.wide
#print axioms HH12.in_swept
#print axioms HH12.swept_safe
#print axioms HH12.swept_compact
#print axioms HH12.swept_section
#print axioms HH12.swept_invariant
#print axioms HH12.flow_homeo
#print axioms HH12.tick_homeo
#print axioms HH12.tick_iterate

````

### `check12.py`

````python
<!-- R12 check12.py 6594 6dafe50c3234071887b366a3f69dc8ade43a8325e80e381d7e5988c806ab9cf0 -->
"""Regenerate the Round 12 Lean sources, compile and replay their proofs.

From a built Mathlib checkout at the pinned revision, set KIT to the
absolute kit root and WORK to a fresh absolute path, then run
  lake env python3 -I "$KIT/round12/check12.py" "$KIT/r9" "$KIT/round10" "$KIT/round11" "$WORK"

Use --stage-only for regeneration and SHA-256 checks without Lean.
The default compiles all modules and replays the Round 12 modules.
Add --all to replay earlier rounds as well. JOBS controls compilation
concurrency. Only use --resume with a trusted interrupted build.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for key in ('r9', 'round10', 'round11', 'work'):
    parser.add_argument(key, type=Path)
parser.add_argument('--stage-only', action='store_true')
parser.add_argument('--resume', action='store_true')
parser.add_argument('--all', action='store_true')
args = parser.parse_args()
r9, r10, r11, work = (p.resolve() for p in (args.r9, args.round10, args.round11, args.work))
formal = work/'formal'


def check(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError('hash mismatch for '+str(path))


def run(script, *params):
    subprocess.run([sys.executable, '-I', script, *params], check=True)


def unpack(src, dst, digest):
    # Only the published input files are copied into the generator tree.
    index = src/'source.sha256'
    check(index, digest)
    dst.mkdir()
    shutil.copyfile(index, dst/index.name)
    for line in index.read_text().splitlines():
        value, name = line.split()
        target = dst/name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src/name, target)
        check(target, value)


def modules(folder):
    return {p.name for p in folder.glob('*.lean')}


def manifest(path):
    out = {}
    for line in path.read_text().splitlines():
        match = re.fullmatch(r'([0-9a-f]{64}) +formal/([A-Za-z_]\w*\.lean)', line, re.ASCII)
        if not match or match[2] in out:
            raise ValueError('invalid or duplicate Lean module in '+str(path)+': '+line)
        out[match[2]] = match[1]
    return out


def stage(wanted):
    work.mkdir(exist_ok=args.resume)
    formal.mkdir(exist_ok=args.resume)
    with TemporaryDirectory(dir=work) as temp:
        old, ten, eleven, earlier, flights = (
            Path(temp)/k for k in ('r9', 'round10', 'round11', 'earlier', 'flights'))
        unpack(r9, old, '354a50722166c5754c4fb146cc116618cd5e1a5127fd942801f8a3c3989a6293')
        unpack(r10, ten, '050136140bbaac15e99388d1a64f53756a8ba346216b76c840d3efc04237cbab')
        unpack(r11, eleven, '3675082ebd08a85e1587bb9628cc7602e2ad3c80735746da17b2b806bd26ef79')
        prev = manifest(eleven/'eleven.sha256')
        if len(prev) != 950 or not prev.items() <= wanted.items():
            raise ValueError('unexpected earlier module set or changed digest')
        new = wanted.keys() - prev.keys()
        if 'RoundTwelve.lean' not in new:
            raise ValueError('missing RoundTwelve.lean entry point')
        # Check any supplied expanded sources as well as the freshly
        # generated ones, including copies from the earlier kits.
        nine = {Path(s.split()[1]).name for s in (old/'proofs.sha256').read_text().splitlines()
                if s.endswith('.lean')}
        tenth = manifest(ten/'ten.sha256').keys()
        for kit, names in [(r9, nine), (r10, tenth), (r11, prev.keys()-nine-tenth), (here, new)]:
            for name in modules(kit/'formal'):
                if name not in names:
                    raise ValueError('unexpected module in '+str(kit)+': '+name)
                check(kit/'formal'/name, wanted[name])
        run(eleven/'check11.py', old, ten, earlier, '--stage-only')
        if modules(earlier/'formal') != prev.keys():
            raise ValueError('incorrect earlier source tree')
        # InitialX7 is a generated template. Recover it from the verified
        # earlier tree even when starting from the short public appendices.
        initial = earlier/'formal/InitialX7.lean'
        check(initial, prev[initial.name])
        shutil.copyfile(initial, old/'formal'/initial.name)
        run(ten/'pilot/emit10.py', old, earlier/'formal', flights, *map(str, range(10, 20)))
        generated = modules(flights)
        if len(generated) != 830 or not generated <= new:
            raise ValueError('incorrect generated flight module set')
        for name, digest in sorted(wanted.items()):
            src = earlier/'formal' if name in prev else flights if name in generated else here/'formal'
            check(src/name, digest)
            if not (formal/name).exists():
                if src == here/'formal':
                    shutil.copyfile(src/name, formal/name)
                else:
                    # Both directories are in WORK. Moving the generated
                    # file avoids an extra full copy of the staged tree.
                    (src/name).rename(formal/name)
            check(formal/name, digest)
        if modules(formal) != wanted.keys():
            raise ValueError('unexpected Lean module in work directory')
        shutil.copyfile(old/'check.py', work/'check.py')
    print('PASS', len(generated), 'regenerated flight modules,', len(new), 'new,',
          len(wanted), 'total modules matched SHA-256', flush=True)
    return new


def verify(names):
    run(work/'check.py', '--compile-only', *(['--resume'] if args.resume else []))
    os.environ['LEAN_PATH'] = os.pathsep.join([str(formal), os.environ['LEAN_PATH']])
    os.environ['LEAN_NUM_THREADS'] = '1'
    os.environ.setdefault('MIMALLOC_PURGE_DELAY', '1')
    order = sorted(Path(n).stem for n in names)
    for j in range(0, len(order), 4):
        group = order[j:j+4]
        result = subprocess.run(['leanchecker', '-v', *group], cwd=formal,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end='', flush=True)
        result.check_returncode()
        if sorted(result.stdout.splitlines()) != ['replaying '+name for name in group]:
            raise ValueError('unexpected kernel replay output for '+str(group))
    print('PASS kernel replay of', len(order), 'modules', flush=True)


wanted = manifest(here/'twelve.sha256')
new = stage(wanted)
if not args.stage_only:
    verify(wanted if args.all else new)

````

### `num/audit12.py`

````python
<!-- R12 num/audit12.py 21720 52aecc92f71dd4ade65c8f61519b200ccb814bca57d47f23191a93a9437f1a6d -->
"""Exact arithmetic audit of the ten new flights, starting from Lean literals.

In Round 12 run python3 -I num/audit12.py ../r9 formal with the reconstructed
Round 9 kit. Standard library only. No witness generators, trajectory calls,
packed arithmetic, cached results or Lean execution. Round 9's checkers are
replayed (some of these also screened candidate data during generation).
Separate formulas below re-evaluate scalar and Jacobian inequalities,
response residuals, signed propagation and terminal projection. Name and index checks on proof text are for bookkeeping.
Only Lean checks the proofs and handles the analytic implications.
"""
import ast
from collections import Counter
from fractions import Fraction as Q
from itertools import zip_longest
from math import ceil, factorial, gcd
from pathlib import Path
import re
import runpy
import sys

if len(sys.argv) != 3:
    raise SystemExit(__doc__)
old, folder = map(Path, sys.argv[1:])
c = runpy.run_path(str(old/'numeric/centers.py'))
deps = {s: c[s] for s in 'names S norm velocity prime residuals'.split()}
scalar = runpy.run_path(str(old/'num/scalar9.py'), init_globals=deps)['packet']
jac = runpy.run_path(str(old/'num/checkj9.py'))['run']
d = runpy.run_path(str(old/'num/control9.py'))
require, shape, scale, norm, at = (d[k] for k in 'require shape scale norm evalpoly'.split())
I, U = range(4), range(3)
G, S = 2**118, 2**220
B = G//10**11
eta = Q(500*B, G)
limit = [Q(1, 2), Q(1), Q(1)]
vtol = [Q(5, 10**5), Q(5, 10**7), Q(1, 10**7), Q(1, 10**7)]
names = 'u m n h am bm an bn ah bh eam ebm ean ebn eah ebh'.split()
require(names == c['names'] and vtol == d['v'] and S == c['S'], 'units')


def geometry():
    def rows(file):
        s = (old/'formal'/file).read_text()
        data = re.findall(r'\| (\d+) => [⟨(]([-0-9,]+)[⟩)]', s)
        require(len(data) == 26, 'chart count')
        return {int(j): list(map(int, q.split(','))) for j, q in data}
    trial, angles = rows('Vertices.lean'), rows('TiltChart.lean')
    require([trial[i] for i in range(26)] == c['tr'], 'vertex data')
    source = (old/'formal/Vertices.lean').read_text()
    chart = [list(map(int, re.findall(r'-?\d+', row)))
             for row in re.findall(r'^def [MNH] := row (.+)$', source, re.M)]
    require(chart == c['E3'], 'chart coefficients')
    basis = [[Q(x*w//10**16, G) for x, w in zip(row, [B//12, B, B//12], strict=True)]
             for row in chart]
    require(basis == d['basis'], 'chart rounding')
    grid = {i: [Q(x*G//10**24, G) for x in row] for i, row in trial.items()}
    center = {i: [Q(9, 2)]+row[:3] for i, row in grid.items()}
    # The dyadic appointment T_i determines the number of full steps.
    whole = {i: (16*row[3])//1 for i, row in grid.items()}
    phase = {i: 16*row[3]-whole[i] for i, row in grid.items()}
    tilt = {i: scale(row, 10**12) for i, row in angles.items()}
    return center, whole, phase, tilt, basis


center, whole, phase, tilt, basis = geometry()


class Poly:
    """Integer coefficients divided by a common denominator, in physical units."""
    def __init__(self, a, den=1):
        self.a = [a] if isinstance(a, int) else a
        self.den = den

    def __add__(x, y):
        if isinstance(y, int):
            y = Poly(y)
        # Reduce just the common denominator before adding.
        g = gcd(x.den, y.den)
        u, v = y.den//g, x.den//g
        return Poly([a*u+b*v for a, b in zip_longest(x.a, y.a, fillvalue=0)], x.den*u)

    __radd__ = __add__

    def __neg__(x):
        return Poly([-a for a in x.a], x.den)

    def __sub__(x, y):
        return x+(-y)

    def __rsub__(x, y):
        return -x+y

    def __mul__(x, y):
        if isinstance(y, int):
            return Poly([a*y for a in x.a], x.den)
        # Output coefficients by diagonals of the outer product.
        m, n = len(x.a), len(y.a)
        return Poly([sum(x.a[j]*y.a[k-j] for j in range(max(0, k-n+1), min(k+1, m)))
                     for k in range(m+n-1)], x.den*y.den)

    __rmul__ = __mul__

    def __truediv__(x, k):
        return Poly(x.a, x.den*k)

    def dt(x):
        return Poly([16*i*a for i, a in enumerate(x.a) if i], x.den)

    def cost(x):
        return Q(sum(map(abs, x.a)), x.den)


def fields(t, J, D, near_rate, score):
    """Rebuild physical equations without using residuals(), probe() or generated rows."""
    u, m, n, h, a, b, p, q, r, s, *exp = [Poly(t[k], S) for k in names]
    sodium, potassium = 120*m*m*m*h, 36*n*n*n*n
    du = Poly(78575827403, 10**10)+sodium*(115-u)-potassium*(u+12)+3*(10613-1000*u)/10000
    zm, zn = (25-u)/10, (10-u)/10
    rn = (10*p)*(exp[2]-1)-zn
    # At the removable point bound the derivative of the cleared residual.
    defects = [u.dt()-du, m.dt()+m*(a+b)-a, n.dt()+n*(p+q)-p, h.dt()+h*(r+s)-r,
               a*(exp[0]-1)-zm, b-4*exp[1], rn.dt() if near_rate else rn,
               8*q-exp[3], 100*r-7*exp[4], s*(1+exp[5])-1]
    defects += [e.dt()+e*u.dt()/k for e, k in zip(exp, [10, 18, 10, 80, 20, 10], strict=True)]
    peak = max((z.cost()*D, key) for key, z in zip(names, defects, strict=True))
    require(peak[0] <= 1 and peak == score[:2], 'scalar reconstruction')

    # Differentiate the physical field. For the two activation functions
    # clear the variable denominator only with a proved lower bound.
    near = abs(t['u'][0]-10*S) < S+norm(t['u'][1:])
    sn = 10*p
    if near:
        # Truncated (exp(z)-1-z)/z², evaluated from successive powers.
        g, power = Poly(0), Poly(1)
        for k in range(9):
            g = g+power/factorial(k+2)
            power = power*zn
        dn = sn*(1-sn*g)/100
    else:
        dn = sn*(sn+zn-1)/100
    cleared = [1, zm, 1 if near else zn, 1]
    field = [[-sodium-potassium-Poly(3, 10), 360*m*m*h*(115-u), -144*n*n*n*(12+u),
              120*m*m*m*(115-u)],
             [(a*(a+zm-1))*(1-m)/10+zm*b*m/18, -a-b, 0, 0],
             [dn*(1-n)+cleared[2]*q*n/80, 0, -p-q, 0],
             [-r*(1-h)/20-s*(1-s)*h/10, 0, 0, -r-s]]
    for i in I:
        for j in I:
            w = cleared[i] if j == 0 else 1
            residual = field[i][j]-w*Poly(J[i][j], 10**18)
            gap = 1 if w == 1 else Q(abs(w.a[0])-norm(w.a[1:]), w.den)
            require(gap >= Q(1, 10), 'Jacobian gap')
            require(residual.cost()/gap+Q(1, 10**20) < Q(1, 10**(7 if i == 0 else 10)),
                    'Jacobian reconstruction')
    return defects[:4]


def link(x, y):
    require(all(sum(x[k]) == y[k][0] for k in 'umnh'), 'packet link')


def decode(line, j, length):
    digits = 38 if j+1 == length else 36
    start, end = f'def p{j} : Packet := ⟨', f',⟨1,1,1,1⟩,⟨1,1,1,1⟩,10^{digits}⟩'
    require(line.startswith(start) and line.endswith(end), 'packet declaration')
    body = line[len(start):-len(end)].replace('⟨', '[').replace('⟩', ']')
    require(re.fullmatch(r'[\[\]0-9,\-]+', body), 'packet integers')
    y, r, e = ast.literal_eval('['+body+']')
    size = len(y[0])
    require((size == 37 if j+1 == length else 3 <= size <= 37)
            and shape(y, (4, size)) and shape(r, (6, size)) and shape(e, (6, size)), 'packet shape')
    return dict(zip(names, y+r+e, strict=True)), 10**digits

def declarations(i, length):
    """Check source indices, emitted names, adjacent frames, and the final goal."""
    seen = set()

    def module(name):
        lines = (folder/(name+'.lean')).read_text().splitlines()
        require(name not in seen and lines.count(f'namespace HH9.S{i}') == 1
                and lines.count(f'end HH9.S{i}') == 1, 'module '+name)
        seen.add(name)
        return lines

    def one(lines, pattern):
        hits = [m.groups() for line in lines if (m := re.fullmatch(pattern, line))]
        require(len(hits) == 1, 'declaration '+pattern)
        return tuple(map(int, hits[0]))

    rows = module(f'Rows{i}X')
    speed = one(rows, r'def speedN : HH8\.IV := !\[(-?\d+),(-?\d+),(-?\d+),(-?\d+)\]')
    cap = one(rows, r'def cap : V3 := !\[(\d+)/10\^6,(\d+)/10\^6,(\d+)/10\^6\]')
    suffix = ' = true := by decide +kernel'
    clock, = one(rows, fr'theorem clock_checked : clockOK fr{length} speedN (\d+)'+re.escape(suffix))
    require(f'theorem arrival_checked : arrivalOK {i} {i+1} {length-1} p{length-1} fr{length} speedN'+suffix
            in rows, 'arrival indices')
    goal = f'Result {i} {i+1} cap {clock}'
    flight = module(f'FlightX{i}')
    require(f'theorem initial : Active {i} 0 p0 fr0 :=' in module(f'InitialX{i}')
            and '  have h0 := initial' in flight
            and f'theorem certificate : {goal} := by' in flight
            and f'theorem crossing : HH26.TiltedEdge {i} {i+1} := certificate.edge' in flight,
            'flight goal')
    tables = []
    for n, letter in enumerate('ABCDEFGHIJKLMNOP'):
        tag = str(i)+letter
        span = range(n*16, min(n*16+16, length))
        packets = [x for x in module('SetX'+tag) if x.startswith('def ')]
        raw = [x.split()[1] for x in module('RawX'+tag) if x.startswith('def ')]
        proofs = [x for k in ('RunX', 'TestX') for x in module(k+tag) if x.startswith('theorem ')]
        chain = module('ChainX'+tag)
        expected, keys = [], []
        for j, line in zip(span, packets, strict=True):
            tables.append(decode(line, j, length))
            args = [k+str(j) for k in 'jj ff mm cc cp ww ee ex'.split()]
            keys.extend([f'fr{j}']+args)
            checks = [f'au{j} : HH9.audit p{j}',
                      f'an{j} : anOK p{j}.y.u p{j}.e.an p{j}.r.an p{j}.D',
                      f'jac{j} : jOK p{j} jj{j} (nearN p{j})', f'bx{j} : HH9.boxOK p{j}',
                      f'ctl{j} : HH9.control {i} {j} {str(j+1==length).lower()} fr{j} fr{j+1} '
                      +' '.join(args)]
            use = f'h{j} au{j} an{j} bx{j} jac{j} ctl{j}'
            if j+1 < length:
                checks += [f'ln{j} : HH8.linkOK p{j} p{j+1}', f'side{j} : HHTransit.valid {j} p{j}']
                line = (f'  have h{j+1} : Active {i} {j+1} p{j+1} fr{j+1} := HH9.carry '
                        +use+f' ln{j} side{j}')
            else:
                keys.append(f'fr{length}')
                line = ('  exact HH9.finish (by norm_num [HH26.Valid]) '+use
                        +' arrival_checked clock_checked terminalOK rows')
            require(line in chain, 'chain step')
            expected.extend('theorem '+x+suffix for x in checks)
        require(keys == raw and sorted(proofs) == sorted(expected), 'indexed data and checks')
        lo, hi = span.start, span.stop
        out = goal if hi == length else f'Active {i} {hi} p{hi} fr{hi}'
        use = '  exact' if hi == length else f'  have h{hi} :='
        require(f'theorem block{letter} (h{lo} : Active {i} {lo} p{lo} fr{lo}) : {out} := by'
                in chain and f'{use} block{letter} h{lo}' in flight, 'block indices')
    require(len(seen) == 83 and len(tables) == length, 'module count')
    return tables, scale(list(speed), 10**10), list(cap), clock


def reference(t, z, target, speed):
    require(Q(49, 10**10) < eta <= Q(5, 10**9) and 0 < z-16*eta < z+16*eta < 1,
            'terminal interval')
    for i, key in enumerate('umnh'):
        x = scale(t[key], S)
        vel = [16*k*c for k, c in enumerate(x) if k]
        acc = [16*k*c for k, c in enumerate(vel) if k]
        require(abs(at(x, z)-target[i])+Q(1, S) <= Q(1, 10**16), 'target center')
        # Acceleration bound over the entire phase interval [0,1].
        require(abs(at(vel, z)-speed[i])+eta*norm(acc) <= vtol[i], 'band velocity')
        if i == 0:
            require(speed[0] > 0 and vel[0]-norm(vel[1:]) >= Q(9, 8), 'rising')


def projections(data, length, speed):
    """Remove the time shift using voltage, then project by the gate cofactors."""
    def cross(a, b):
        return [a[k-2]*b[k-1]-a[k-1]*b[k-2] for k in U]

    cols = list(zip(*basis, strict=True))
    V, D, R, r = d['frame'](data, length)
    out = []
    for k in U:
        normal = cross(cols[k-2], cols[k-1])
        det = sum(normal[j]*cols[k][j] for j in U)
        gate = [x/det for x in normal]
        time = -sum(gate[j]*speed[j+1] for j in U)/speed[0]
        w = [time]+gate
        require(sum(w[j]*speed[j] for j in I) == 0, 'time elimination')
        for j in U:
            require(sum(gate[a]*cols[j][a] for a in U) == int(k == j), 'gate inverse')
        delta = [sum(w[a]*V[a][j] for a in I)-Q(3*int(j == k == 0), 2) for j in U]
        allowance = sum(abs(w[a])*(Q(1, 10**16)+Q(1, 10**8)*vtol[a]) for a in I)
        lost = sum(abs(w[a]-D[k][a]*10**12)*R[a] for a in I)
        out.append(norm(delta)+allowance+lost+10**12*r[k])
    return out


def caps(signed, clock, cap, tick):
    for k in U:
        require(signed[k]*10**6 < cap[k] <= limit[k]*10**6, 'row '+str(k))
    require(0 < clock*10**12 < tick, 'time cap')


def reject(reason, fn, *args):
    try:
        fn(*args)
    except ArithmeticError as exc:
        require(str(exc) == reason, 'unexpected failure '+str(exc))
    else:
        raise ArithmeticError('mutation accepted for '+reason)


def challenge(i, tables, defects, raw, speed, signed, clock, cap, tick):
    # A one-unit corruption at the first block boundary.
    a, b = tables[15][0], tables[16][0]
    reject('packet link', link, a, b | {'u': [b['u'][0]+1]+b['u'][1:]})
    last = tables[-1][0]
    reject('target center', reference, last, phase[i], center[i+2], speed)
    reject('band velocity', reference, last, phase[i], center[i+1], [-s for s in speed])
    for k in U:
        smaller = cap[:]
        smaller[k] -= 1
        reject('row '+str(k), caps, signed, clock, smaller, tick)
    reject('time cap', caps, signed, clock, cap, tick-1)
    print('PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)')

    # Confuse the terminal phase with a displacement from the preceding slab,
    # invert a chart's first column, and drop a propagated signed radius.
    reject('terminal interval', reference, last, phase[i]+1, center[i+1], speed)
    reject('launch', d['ends'], raw, len(tables), [-tilt[i][0]]+tilt[i][1:], speed)
    V, D, R, r = raw['fr1']
    reject('frame transfer', transfer, raw | {'fr1': [V, D, R, [0]+r[1:]]}, 0)
    print('PASS three mutations rejected (phase, launch tilt, signed width)')

    # Test every lower positive degree, keeping both state endpoints by
    # folding the discarded tail into degree k. Rates and exponentials
    # are simply truncated. This says nothing about other approximants.
    failed = Counter()
    for j, (t, D) in enumerate(tables[:-1]):
        top = len(t['u'])-1
        for k in range(1, top):
            # At order k-1 the field uses only unchanged lower coefficients.
            # Hence the exact new residual there is the old value plus
            # 16*k times the folded state tail. Screen larger cuts this way.
            if k < top-1 and any(
                D*abs(Q(z.a[k-1], z.den)+Q(16*k*sum(t[s][k+1:]), S)) > 1
                for s, z in zip('umnh', defects[j], strict=True)
            ):
                failed['coefficient'] += 1
                continue
            # Recompute the full scalar test for every one-degree cut and
            # for all larger cuts not already ruled out by one coefficient.
            cut = {s: a[:k]+[sum(a[k:])] if s in 'umnh' else a[:k+1] for s, a in t.items()}
            require(all(cut[s][0] == t[s][0] for s in 'umnh'), 'changed start')
            link(cut, tables[j+1][0])
            try:
                scalar(cut, D, j, False)
            except ArithmeticError as exc:
                require(str(exc).startswith('residual '), 'unexpected shortening failure '+str(exc))
                failed[str(exc)[9:]] += 1
            else:
                raise ArithmeticError(('further fold accepted', i, j, k))
    total = sum(len(t['u'])-2 for t, _ in tables[:-1])
    require(sum(failed.values()) == total, 'fold count')
    print('PASS', total, 'smaller positive degrees rejected, including', len(tables)-1,
          'one-degree cuts',
          dict(failed))
    return total


def response(raw, j, z):
    """Use the unscaled integer coefficients directly. z is the endpoint phase."""
    N = 10**18
    F, J, M = (raw[key+str(j)] for key in ('ff', 'jj', 'mm'))
    peak = 0
    for a in I:
        for b in I:
            f = F[a][b]
            require(f and f[0] == N*int(a == b), 'response start')
            # Check every coefficient of 16 N F' - J F in phase units.
            residual = [16*N*k*x for k, x in enumerate(f) if k]
            for r in I:
                u, v = J[a][r], F[r][b]
                # In increasing order of degree, sum over all contributing pairs.
                size = len(u)+len(v)-1
                if len(residual) < size:
                    residual.extend([0]*(size-len(residual)))
                for k in range(size):
                    residual[k] -= sum(u[l]*v[k-l] for l in
                                       range(max(0, k+1-len(v)), min(k+1, len(u))))
            size = sum(abs(x) for x in residual)
            require(not any(residual[26:]) and size <= 5*10**27, 'response residual')
            peak = max(peak, size)
            # Exact rational Horner evaluation, without rounding intermediate powers.
            acc = 0
            for x in reversed(f):
                acc = acc*z+x
            require(abs(acc-M[a][b]) <= (0 if z == 1 else 10**6), 'response endpoint')
    return Q(peak, N*N)


def transfer(raw, j):
    """Calculate row supports directly in integer units of 10^-66.

    Eliminate the intermediate matrix products before taking absolute
    values. The outgoing physical and signed widths are both checked.
    """
    N = 10**18
    unit = [[N*int(a == b) for b in I] for a in I]
    V, D, R, r = raw[f'fr{j}']
    Y, T, P, p = raw[f'fr{j+1}']
    M, C, K, L = (raw[key+str(j)] for key in ('mm', 'cc', 'cp', 'ex'))
    require(min(R+r+P+p) >= 0 and min(L) > 0, 'frame widths')
    for rows, aux, bounds in ((unit, K, P), (T, C, p)):
        for h, a, width in zip(rows, aux, bounds, strict=True):
            hm = [sum(h[k]*M[k][l] for k in I) for l in I]
            signs = [hm[l]-sum(a[k]*D[k][l] for k in I) for l in I]
            drift = [sum(hm[k]*V[k][l]-h[k]*N*Y[k][l] for k in I) for l in U]
            cost = sum(abs(x) for x in drift)
            for k in I:
                cost += N*(abs(a[k])*r[k]+abs(h[k])*L[k])+abs(signs[k])*R[k]
            require(cost <= width*N*N, 'frame transfer')


def upward(xs):
    return [ceil(x*10**6) for x in xs]


def audit(i):
    length = 1+whole[i]
    tables, speed, cap, tick = declarations(i, length)
    raw = d['parse'](folder, i, length)
    require(scale([tables[0][0][k][0] for k in 'umnh'], S) == center[i], 'seed')
    scores, near, defects = [], [], []
    for j, (t, D) in enumerate(tables):
        if j:
            link(tables[j-1][0], t)
        at_cut, score = scalar(t, D, j, j+1 == length)
        if at_cut:
            near.append(j)
        defects.append(fields(t, raw['jj'+str(j)], D, at_cut, score))
        scores.append(score)
    peak, name, j = max(scores)
    print('PASS', i, 'to', i+1, '83 modules,', length, 'packets,', length-1, 'links,',
          16*length, 'scalar residuals')
    print('Scalar near steps', near, 'peak budget ppm up', ceil(peak*10**6), name, 'window', j)
    count = jac(i, [t for t, _ in tables], [{'J': raw['jj'+str(j)]} for j in range(length)])
    require(count == 16*length, 'Jacobian count')
    errors = []
    for j in range(length):
        z = phase[i] if j+1 == length else 1
        error = d['step'](raw, j, length, phase[i])
        require(response(raw, j, z) == error, 'response agreement')
        transfer(raw, j)
        errors.append(error)
    reference(tables[-1][0], phase[i], center[i+1], speed)
    signed, direct, clock = d['ends'](raw, length, tilt[i], speed)
    require(signed == projections(raw, length, speed), 'cofactor projection')
    V, _, R, _ = raw[f'fr{length}']
    # Reproduce the clock test from raw voltage row and the integer speed.
    du = speed[0]*10**10
    extra = sum(map(abs, V[0]))+R[0]+5001*10**14
    require(du.denominator == 1 and 0 < extra < tick*du*10**8, 'clock integer scale')
    require(clock == Q(extra, 10**20)/du, 'clock agreement')
    caps(signed, clock, cap, tick)
    require(cap == upward(signed) and ceil(clock*10**12) == tick, 'upward rounding')
    print('PASS', length, 'transports,', 16*length, 'matrix residuals, largest times 10^36',
          max(errors)*10**36)
    print('PASS direct ppm up', upward(direct), 'signed ppm up', upward(signed),
          'clock fs up', ceil(clock*10**12))
    d['negatives'](raw, length, phase[i], tilt[i], speed)
    cuts = challenge(i, tables, defects, raw, speed, signed, clock, cap, tick)
    return signed, clock, cuts, peak, max(errors), length


if __name__ == '__main__':
    bounds, clocks, cuts, peaks, errors, lengths = zip(*(audit(i) for i in range(10, 20)), strict=True)
    require(lengths == (255,)+(254,)*9, 'window counts')
    total = sum(lengths)
    print('PASS', 83*len(lengths), 'modules,', total, 'windows,', total-len(lengths),
          'links,', 16*total, 'residuals each for scalar, J and F')
    print('PASS scalar and F peak fractions ppm up', ceil(max(peaks)*10**6),
          ceil(max(errors)*10**15/5))
    print('PASS', total, 'transports, ten launches and landings, peak signed ppm up',
          upward(map(max, zip(*bounds, strict=True))), 'sum of clock radii fs up',
          ceil(sum(clocks)*10**12), 'sum of individual ceilings fs', sum(ceil(x*10**12) for x in clocks))
    print('PASS', 20*len(lengths), 'targeted mutations and', sum(cuts),
          'endpoint-preserving degree reductions rejected')

````

### `num/audit12.log`

````text
<!-- R12 num/audit12.log 13465 1401c6348ee1888d8f91242a52d986d2047111c0f1bacaa94fb9d28c5e14e327 -->
PASS 10 to 11 83 modules, 255 packets, 254 links, 4080 scalar residuals
Scalar near steps [78, 142] peak budget ppm up 984289 ebh window 220
source 10 PASS 4080 Jacobian residuals on 255 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 142]
row 0 max digit ratio <= 45613 /10^6 at step 208 max fraction of Jacobian tolerance <= 125 /10^6 at step 208
row 1 max digit ratio <= 670043 /10^6 at step 167 max fraction of Jacobian tolerance <= 125 /10^6 at step 226
row 2 max digit ratio <= 821978 /10^6 at step 140 max fraction of Jacobian tolerance <= 132 /10^6 at step 101
row 3 max digit ratio <= 376911 /10^6 at step 195 max fraction of Jacobian tolerance <= 125 /10^6 at step 195
PASS four signed coefficient mutations rejected
PASS 255 transports, 4080 matrix residuals, largest times 10^36 33199544434993370380931042
PASS direct ppm up [160969, 307713, 53647] signed ppm up [42640, 297491, 12202] clock fs up 1808
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS three mutations rejected (phase, launch tilt, signed width)
PASS 5414 smaller positive degrees rejected, including 254 one-degree cuts {'coefficient': 5155, 'u': 211, 'eam': 33, 'ebh': 14, 'm': 1}
PASS 11 to 12 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 993130 ebh window 184
source 11 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45995 /10^6 at step 252 max fraction of Jacobian tolerance <= 125 /10^6 at step 252
row 1 max digit ratio <= 647040 /10^6 at step 196 max fraction of Jacobian tolerance <= 125 /10^6 at step 132
row 2 max digit ratio <= 809307 /10^6 at step 71 max fraction of Jacobian tolerance <= 125 /10^6 at step 5
row 3 max digit ratio <= 377563 /10^6 at step 194 max fraction of Jacobian tolerance <= 126 /10^6 at step 94
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33186552075888139975825820
PASS direct ppm up [155332, 299814, 51721] signed ppm up [42545, 290058, 12198] clock fs up 1755
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS three mutations rejected (phase, launch tilt, signed width)
PASS 5390 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5134, 'u': 209, 'eam': 33, 'ebh': 13, 'm': 1}
PASS 12 to 13 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 973006 u window 65
source 12 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45764 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 89
row 1 max digit ratio <= 636644 /10^6 at step 196 max fraction of Jacobian tolerance <= 124 /10^6 at step 79
row 2 max digit ratio <= 820675 /10^6 at step 71 max fraction of Jacobian tolerance <= 164 /10^6 at step 137
row 3 max digit ratio <= 373906 /10^6 at step 194 max fraction of Jacobian tolerance <= 125 /10^6 at step 141
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33183227731972814832739793
PASS direct ppm up [153826, 297660, 51207] signed ppm up [42527, 288030, 12197] clock fs up 1740
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS three mutations rejected (phase, launch tilt, signed width)
PASS 5389 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5133, 'u': 213, 'eam': 26, 'ebh': 16, 'm': 1}
PASS 13 to 14 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 982715 u window 65
source 13 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45706 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 125
row 1 max digit ratio <= 633732 /10^6 at step 196 max fraction of Jacobian tolerance <= 124 /10^6 at step 79
row 2 max digit ratio <= 823921 /10^6 at step 71 max fraction of Jacobian tolerance <= 149 /10^6 at step 137
row 3 max digit ratio <= 380243 /10^6 at step 192 max fraction of Jacobian tolerance <= 125 /10^6 at step 192
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33182159136912250808941264
PASS direct ppm up [153404, 297054, 51062] signed ppm up [42523, 287460, 12197] clock fs up 1736
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS three mutations rejected (phase, launch tilt, signed width)
PASS 5389 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5134, 'u': 212, 'eam': 25, 'ebh': 17, 'm': 1}
PASS 14 to 15 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 985482 u window 65
source 14 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45690 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 125
row 1 max digit ratio <= 632909 /10^6 at step 196 max fraction of Jacobian tolerance <= 124 /10^6 at step 79
row 2 max digit ratio <= 824844 /10^6 at step 71 max fraction of Jacobian tolerance <= 145 /10^6 at step 137
row 3 max digit ratio <= 379997 /10^6 at step 192 max fraction of Jacobian tolerance <= 125 /10^6 at step 192
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33181987117794768806940051
PASS direct ppm up [153285, 296883, 51021] signed ppm up [42523, 287299, 12197] clock fs up 1735
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS three mutations rejected (phase, launch tilt, signed width)
PASS 5389 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5133, 'u': 213, 'eam': 25, 'ebh': 17, 'm': 1}
PASS 15 to 16 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 986269 u window 65
source 15 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45685 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 125
row 1 max digit ratio <= 632675 /10^6 at step 196 max fraction of Jacobian tolerance <= 124 /10^6 at step 79
row 2 max digit ratio <= 825106 /10^6 at step 71 max fraction of Jacobian tolerance <= 144 /10^6 at step 137
row 3 max digit ratio <= 380628 /10^6 at step 193 max fraction of Jacobian tolerance <= 125 /10^6 at step 193
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33181637402189747624602879
PASS direct ppm up [153251, 296835, 51010] signed ppm up [42522, 287253, 12197] clock fs up 1735
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS three mutations rejected (phase, launch tilt, signed width)
PASS 5389 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5133, 'u': 213, 'eam': 25, 'ebh': 17, 'm': 1}
PASS 16 to 17 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 986492 u window 65
source 16 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45684 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 125
row 1 max digit ratio <= 632609 /10^6 at step 196 max fraction of Jacobian tolerance <= 124 /10^6 at step 79
row 2 max digit ratio <= 825180 /10^6 at step 71 max fraction of Jacobian tolerance <= 144 /10^6 at step 137
row 3 max digit ratio <= 380605 /10^6 at step 193 max fraction of Jacobian tolerance <= 125 /10^6 at step 193
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33181394563438390461304012
PASS direct ppm up [153240, 296821, 51007] signed ppm up [42521, 287240, 12197] clock fs up 1735
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS three mutations rejected (phase, launch tilt, signed width)
PASS 5389 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5133, 'u': 213, 'eam': 25, 'ebh': 17, 'm': 1}
PASS 17 to 18 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 986555 u window 65
source 17 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45683 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 125
row 1 max digit ratio <= 632591 /10^6 at step 196 max fraction of Jacobian tolerance <= 124 /10^6 at step 79
row 2 max digit ratio <= 825201 /10^6 at step 71 max fraction of Jacobian tolerance <= 143 /10^6 at step 137
row 3 max digit ratio <= 380599 /10^6 at step 193 max fraction of Jacobian tolerance <= 125 /10^6 at step 193
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33181139089910807665900667
PASS direct ppm up [153239, 296817, 51006] signed ppm up [42522, 287237, 12197] clock fs up 1735
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS three mutations rejected (phase, launch tilt, signed width)
PASS 5389 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5133, 'u': 213, 'eam': 25, 'ebh': 17, 'm': 1}
PASS 18 to 19 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 986573 u window 65
source 18 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45683 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 125
row 1 max digit ratio <= 632585 /10^6 at step 196 max fraction of Jacobian tolerance <= 124 /10^6 at step 79
row 2 max digit ratio <= 825207 /10^6 at step 71 max fraction of Jacobian tolerance <= 143 /10^6 at step 137
row 3 max digit ratio <= 380597 /10^6 at step 193 max fraction of Jacobian tolerance <= 125 /10^6 at step 193
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33181839304911986071542284
PASS direct ppm up [153238, 296816, 51005] signed ppm up [42522, 287236, 12197] clock fs up 1735
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS three mutations rejected (phase, launch tilt, signed width)
PASS 5389 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5133, 'u': 213, 'eam': 25, 'ebh': 17, 'm': 1}
PASS 19 to 20 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 986578 u window 65
source 19 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45683 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 125
row 1 max digit ratio <= 632584 /10^6 at step 196 max fraction of Jacobian tolerance <= 124 /10^6 at step 79
row 2 max digit ratio <= 825209 /10^6 at step 71 max fraction of Jacobian tolerance <= 143 /10^6 at step 137
row 3 max digit ratio <= 380597 /10^6 at step 193 max fraction of Jacobian tolerance <= 125 /10^6 at step 193
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33181496672470280512250301
PASS direct ppm up [153237, 296816, 51005] signed ppm up [42521, 287235, 12197] clock fs up 1735
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS three mutations rejected (phase, launch tilt, signed width)
PASS 5389 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5133, 'u': 213, 'eam': 25, 'ebh': 17, 'm': 1}
PASS 830 modules, 2541 windows, 2531 links, 40656 residuals each for scalar, J and F
PASS scalar and F peak fractions ppm up 993130 6640
PASS 2541 transports, ten launches and landings, peak signed ppm up [42640, 297491, 12202] sum of clock radii fs up 17444 sum of individual ceilings fs 17449
PASS 200 targeted mutations and 53916 endpoint-preserving degree reductions rejected

````

### `twelve.sha256`

````text
<!-- R12 twelve.sha256 155355 4893aa757105995728bbfcf4270b78c3f91e703a024715fd0105cbe062d4f58e -->
e78edce575f0241c611d9f2844046bda4d88cf97b24c4715d8607359f1487bd1  formal/AccumulationEleven.lean
70495ef06ad8ad4fc9001febedef8845105aeb4ecf94d2add9c14922d858168d  formal/AllTimeTwelve.lean
14a4d93ba94e2b5bb3a28792c3f3cd8cf2f2966166957ea51a7bd78eb714a14e  formal/AnCore.lean
19dfc8d14c7dda050ee4ae83423d3bfc41f0b5bc17af01367713e8bd8e3b7a75  formal/AnTrial.lean
45f9706bcf00141e47b55e35087c5a430f0e1e7b8c110d7b30d35bfe25d420e2  formal/Arrival9.lean
4146ac362a568ea020293b873400b90ad247b276a3fd989f7ce8eb8b90f89ecc  formal/ArrivalBounds9.lean
b49e63b7a56d810419d4834cf3668656af223cd7e7621e547e5cceade81b3aec  formal/ArrivalChecks9.lean
ad774f7cbc8e38a3f1d538c64f2a8b0032ab3d4cb2bc757063b5f74c9fa5246a  formal/ArrivalTen0.lean
832509fbf3342e2852cedd98b26a23cedccb0ca64b18d340ab04c272b7ab8c0e  formal/ArrivalTen1.lean
5bde73e51d24ebb35b16a016cb23ae1574a69abe819695e6844719585229e0bd  formal/ArrivalTen2.lean
5fb07462d284109e1e0dab07b311638b7349315bb105c33f65e9cf582568fcd3  formal/ArrivalTen20.lean
f537d75ff7e63612a8c58fbcff349993c102dd036c523cb183c5fbef796db6a3  formal/ArrivalTen21.lean
9c22402b1a856886f9bef424d49050c69f9df8001dd36825fa65cec34ac6ff1f  formal/ArrivalTen22.lean
10945b1250c815333d54084e82a8068322e5848fad4b2a05ce5c3d22bd8a69ab  formal/ArrivalTen23.lean
0d94f502afa3f4b710e83359166f72c20d6c73a2fb0638ecbe7ab228121be4cb  formal/ArrivalTen24.lean
a29bd45ad73777770d6786d5f0986f93199b37eb01fd4fa979da689259ece120  formal/ArrivalTen25.lean
2092bf1b52a94bbcceab26dd1db3a2a45fe46d45d00ca4155231a765d6a7c489  formal/ArrivalTenCore.lean
ade254ca70ff342ceb1c04bd44e4b804d80ba4848d29122f5b0023ea4bb3065c  formal/ArrivalTests9.lean
3f9eed5fa870c2c38d38630b1f81e5408e7aee394bf77cc4e51233267180aaf2  formal/AssemblyTwelve.lean
a462cdcc344e5b9f851b4be3abefb92896ce906f6dc3de0d26ba84bafec55111  formal/Audit.lean
a9b7b6959ffa07b208ee12b6297b173a63f00ab51bdf657fb8b887fce5a97aa8  formal/Audit9.lean
40bec1dec2b81dc81ea09cfcfe32fe4197226eaa0f6fb3f78dde42fa70f44932  formal/Base8.lean
7cc1693a17b7ab0801c1620e291d37c2cc21bbeaf10b93b66ba22ddd68ea02fa  formal/BinaryFactor9.lean
8e0c56841ad2707fb44e070d7f59fa8ff5b2f996f96d8a5a07de408d3c98dab5  formal/Block.lean
e9519404e4f5e5e740cb0983ac9a83f8a0ddbac51502ece66291019d0b994309  formal/BoundsTwelve.lean
d9e0ccdca9b1e67602ead5230c0d49ce681787321ae33cb955779dc1a21aa8d8  formal/Box.lean
b2e2cb69be864f0315b27a37d7bd8065e1098790c1042ace4e3fa99ad7b1b22c  formal/Box8.lean
ffc624b45539f7d27d6121eeefa552a25c9a4c274da205830200a8aa2be8bb5b  formal/Box9.lean
0a6569aa6a23f18fe807291e33a9f0f781f471ebeda4b9d17f64fd9f43b8139b  formal/BranchEleven.lean
63c41422a26a2432b9b00f36417442c27dd5a53f62b31104e09bf2c229ea7a3b  formal/Budget8.lean
2cfac277086f3c1926f29734f236d37b34ccdfd98abef5b43fcef74ca37a5855  formal/Budget9.lean
4c8d7b81af3442ecefadc94befef85db5dc64f2f28404cd41feaac6165bf8be0  formal/BundleEleven.lean
8107779c9918dc68c612f4d721cce55775fe7c39365107040e92d8020cd98395  formal/BundleTen.lean
320899f79cdfa7bde4937dbfec6955605acd9f25ecebca0c17f2601f9e04f969  formal/Certified.lean
b086528f06a90ea716448edff64ef64a3a747e8c8f7f92ddfa055a1f4d32054c  formal/Certified9.lean
378d722010c3aad3f03ea9cac3af972abb97a32bcb3d4f7246cdd5ea9b18206c  formal/Chain8A.lean
4d3bfad11819efa178cad6e9f8c98a3634e837ac0838a24700d2ea11d80f14e4  formal/Chain8B.lean
d71d90179d1853e5664766201fdd9b66b8e205fac9ddfa0858969ba02106200e  formal/Chain8C.lean
e9b8f29cae768ac35891473b204c51378f45cbe74c6d9da766bcbcab401d4587  formal/Chain8D.lean
297becb30a2e61db76afb9af728cdcd7427aebe75f52362464a2862ca168c70c  formal/Chain8E.lean
c6387fcfc83b5cf44c75c47dab1c6f923736a24e3579d8868c0a5fe0b479b048  formal/Chain8F.lean
828dbcaa49ecc3f1016416f258b7ee05eec8bd2fa7c66f8d09b9144834bea347  formal/Chain8G.lean
bac977459ae2e254f4ddffdf5851c167b78990124db8f7f848ecd5ecd982e290  formal/Chain8H.lean
6bc07deb33cdf2c2d36acb6dceac3b486219083d68e6515cb0f637bb8c21d808  formal/Chain8I.lean
c197622d5ec7011072cf49a19b8bf92af5b8ed245cec2beadbf972684492fb1b  formal/Chain8J.lean
a3edfdd68c184eb43443093fce89107dbddfb598c10ebc486fe8be3fead7356b  formal/Chain8K.lean
9ce88ea6b82c5fa6b7250a63e0fa429649f6b19ed500f95e27d9018a44f007d6  formal/Chain8L.lean
91051471f93856027a2de07383bac0a22877df413391dbdf7806b7fad525e162  formal/Chain8M.lean
08e473886bf7c217905a8fc97ef3c235dac80404d45e9b1d44ca1b3fc32646da  formal/Chain8N.lean
596c32e4618e9b9ae2c458feab069a9cd3b083dfcf143664e2dbf61c775fbc90  formal/Chain8O.lean
5cd4934aea54c45eae978257a8c56049bf6c80c96bb009776b03a9986fa6b661  formal/Chain8P.lean
db1add54a850354b41a2cdc8c21f95ecc8ef07e2f6125cd14de6ded6939a053d  formal/ChainExists.lean
a713ab5edf9336e0f8b083c1e0d017a4edce8ac18c1a9aee6ab454b0f184d653  formal/ChainTenA.lean
75ec169fb91689be354722e3a8ecaf4a033ec876fe643cfe5bad2ab55075c149  formal/ChainTenB.lean
a00208571430aaf089fc388488aba99b2fb8a4b89f0f0a69db4e04cc2ab8bac8  formal/ChainTenC.lean
65abf3ee29d2a71f80e9a61774c7a14beac2d703e3765e318b151b48df815ec0  formal/ChainTenD.lean
5812c0ec0c3b1f579660d69c16e6469f9d3889d8af26c375308c563b325e55f5  formal/ChainTenE.lean
32e1d5b647475a03fae883329eaf81008160ba421691b91a613596100b24c701  formal/ChainTenF.lean
db0b0c27c2833d9635f1a47a38f72e053e8af7008345d846040e3b7f30788d7b  formal/ChainTenG.lean
46b35acba86c45ac3501603dd334bf3eb3a3f6ac594d24ab5445789b56b9fe2d  formal/ChainTenH.lean
2d8d3838f2ea252f6dc3a370518ce933efc983fb8f5ec15280b94523f82adb8d  formal/ChainTenI.lean
23b515741a1aebb2fbd9a49f45400f2296219e590d6274585912ccb2d2cf16c0  formal/ChainTenJ.lean
d469358347e759e59d7f2742bfb21ce533c8c11ec1c9448657543165224b721b  formal/ChainTenK.lean
1c2b830e4642206c692be17b0bf62034b2bcd7d4995bb58ac8d0d7f760945d65  formal/ChainTenL.lean
b9134d3dd55973f58b87843a4352e6ef71318b04e35b5c1c4f9e168a5340ea33  formal/ChainTenM.lean
976483adee238ca44a9969f57c697db03c305d7aa41ec201ad63b65152742fa3  formal/ChainTenN.lean
0cd6885726a3eec878da5e56bebf3b374b690f1b44560faed95522e6419e2042  formal/ChainTenO.lean
8256dbf2282ce66256f0534d5c9ebe26bd4fa58be25bee5c90550e57b6521232  formal/ChainTenP.lean
09b9d3afdada74346a682c8749ffcaf36994f4aa3c94cbeab7f8ccd9c40309c7  formal/ChainX10A.lean
1b075f6cbc75aba4d572418f8ed00e85cd7f84810ee1e7290d6de02e5382c9db  formal/ChainX10B.lean
259f4d1bfbcb5738fb4760e16b9bdff003385bbd5fb7c2570cd2432802c55266  formal/ChainX10C.lean
54f28616f984cbf55e2be1b8e723afb5d2b3c21906c8d38760c917d239f78e51  formal/ChainX10D.lean
86f5951a6b643d99a2080fb2c7e3369e05a348dce5d3a018cc133352c422f9b3  formal/ChainX10E.lean
ab39b388ce04e6e8b24d6afaadb50568f986ce9387908a620972a477012aa26c  formal/ChainX10F.lean
be25b112cdd218877a35ebde6029b4cc98a3fd9d311ac6ee1f5c58c4f4d6d60b  formal/ChainX10G.lean
c7337b9e65c91cfb2944151df2d039c6ab9da520f67805d492e90ffd339ac851  formal/ChainX10H.lean
eb651492de51803d451fd1c5c5b7147daff6c7fea27d81e9af7b591b532eba47  formal/ChainX10I.lean
f1e3b139be7795ca2f42c698c0779c2fd8b697d08ef04f4bf5263ca93384fe28  formal/ChainX10J.lean
8da1a25d555680207ad681bc02916b8410a6f27588c04644e1ef562510c35405  formal/ChainX10K.lean
833420242dcdb7b016a4ed52061c383d940994f5ae7b77f8b061ca72e3c2a5a0  formal/ChainX10L.lean
1846575b333b0a411434f5a831b650441e9aa29d96fa957feb238c4132e410d7  formal/ChainX10M.lean
58d3fb6432d9bf67156e25dad72223c488d7cefaca0160b0fcebe9f0f8d9d3f2  formal/ChainX10N.lean
3dcb88f6889abdb3a1572a0ecfafdc3a589e8f1d65eb91774b099cd54ee60efc  formal/ChainX10O.lean
b8f446e0e44b24057249459ee25c92209076210d71d59f86238c0379da65c169  formal/ChainX10P.lean
b172208d93e63490aab48457b98e5df8a4a683ea7c484100763bca72a024d944  formal/ChainX11A.lean
609cdc6b313a04ec18443c641e55c51b5bc40529837811052d32d7cae6ed8c69  formal/ChainX11B.lean
d355fdf5a0263ac6ec6c0d139a6f3a681f38855704cab6f8634d9779beda9305  formal/ChainX11C.lean
c3097329aff0ba71e6f0802c5eaf90561685c84063ea0dc8316b56976f2e78a2  formal/ChainX11D.lean
054917c59d58311bb244416c0b402f4ca475d0a857da81d20a2271242ec1b91d  formal/ChainX11E.lean
bdd446e4b42af805f28299c0d0e58b462cae117f1fdf2f2d0f63d6c90a08ead2  formal/ChainX11F.lean
787985654e9dda791c5dd527b99a192e9bb59848b745c1c83843dddcb2a73beb  formal/ChainX11G.lean
65737108d37629425971f4ccae98655eec4f9f04fe2aedeb5899882e6dffb433  formal/ChainX11H.lean
bcc52f18935e55a838bea4297df48cb7fcef90d46ebb40d414547d9d74498159  formal/ChainX11I.lean
dbf2f86c11debfff8e983a138aafacd63da071ba3f11e5e28265a70aaa57e12e  formal/ChainX11J.lean
fa23bbdc2bfe040dc9861419fc06a1788c243c60bee83d5c056ca42f195f0def  formal/ChainX11K.lean
eb257b05aa390a0062b17d3de3bba1c7458c908b4f5f4c169360ca0e8d433a97  formal/ChainX11L.lean
9f5f6e42d39c10f3174d74129d245afb64ac41b9e85561bd5b46702a8e1a15d2  formal/ChainX11M.lean
0dd50487fe6d9b1f51b6fb2749c6a6b459605f5a6e5fbe532212e0b060391930  formal/ChainX11N.lean
3c371c61bbe5efa010395de22b36e90556cf83cff4b15cb278857cf4e2270599  formal/ChainX11O.lean
40db35fd4e8315dda875bcb00fcfacdad5a584655588a8d5c0417e6f5fcd0c99  formal/ChainX11P.lean
d16f48182a00fbf4436fa5d70406a6dfba994703aa3837b988fb3fd3ba16eb33  formal/ChainX12A.lean
552f65a262c14e10b96e57b1016a1de75880e6742b3635eafd3e374451882ba5  formal/ChainX12B.lean
9b9225e19d54552609245e4ad41484ce3c52e04829f3a011b0395780350ba141  formal/ChainX12C.lean
71969974d4ac84137b13552c5508aae5f160d3eb3592e8cafb86fab8378297a1  formal/ChainX12D.lean
b9cd7c1c0927a3ea0de18d86df4759b96266f24976755bb685953e17b4215092  formal/ChainX12E.lean
35d4425df9eb1c35e87e034e1581a957fdcef81b59336b57caf40079ad18d7f0  formal/ChainX12F.lean
001036f29481dbb52719b7911f3e16ac30451b180df01e960fdb5d525eff9224  formal/ChainX12G.lean
110eae948370f1b9d2ac2b9860e98ab9ffabc76723625e97676281ce3338928d  formal/ChainX12H.lean
570fef04a8fed48f26aeca3fd98a62f82ac18acbfc8ca05b924bd2c13e475f55  formal/ChainX12I.lean
234c27f20764680f2a363a97917b5ec88cd58d130fa41ac3c0ce242218456285  formal/ChainX12J.lean
4a6b3427ad1103dd6b96058060f8aa8975bcf4b150fbf4797c6ff413bc82c8ae  formal/ChainX12K.lean
510566ae5c9e627c269fc13d92059d51691fd7135bc6335cc28c0f9afe13eaf1  formal/ChainX12L.lean
d1fac021d2a030a60469da030dd24baf49fd4cbf361b902fd7ffb244a7b7f0a2  formal/ChainX12M.lean
70c832ea33f1815d3fe4a6ebcdc598e0c6886ca6e2a6ceed778de96a3b05af3a  formal/ChainX12N.lean
1cfb16f3fb4896b8b282bd507536cfde65b33c68341471bc4a7e29164d23b21c  formal/ChainX12O.lean
b9b9c2922910ef06e9a6c5f876f738c526e073261c4167d7819d68f00c256aa1  formal/ChainX12P.lean
8478f3310781a461934f06a496da42f9e0b9ac7e15f568692a2aae01bd47019d  formal/ChainX13A.lean
7bb8c8daa94bbf14834a4b4f89b0dbce4d7805e642c75038a93988110ff3acfc  formal/ChainX13B.lean
33c2868098a2ad1d886a2b90c584353ddcd89c1be03fec5d2cfb6350ded03c31  formal/ChainX13C.lean
1959facbf8c987e9eeaa493bd77564c1bf467a3cc2db98a5e482a8c52937229e  formal/ChainX13D.lean
201cb7f134aa4cd4aeecdedd1ba0b2847bd9ef5227cc024946307d042c5d31e7  formal/ChainX13E.lean
144a7eb00b6b71a972186bc5d8ebe240df9a6fb7e0d098c9e643fada476a78eb  formal/ChainX13F.lean
93fc65f5695f8795fa76b574196c2b38cedef18bd9f5fd59af90a574e5e780eb  formal/ChainX13G.lean
a8d19ea44c8d52afaaa0dee09c198952b27e14d2c7f39a1cd5eb4614582f87de  formal/ChainX13H.lean
8fbcb2c884ef0a41d8cf974e755fd7f4de164eff30b442cce8785b5bbc9e6f55  formal/ChainX13I.lean
90c338bf37147fdadb27f143b88b6f3f11cab04d8f4c46bdf63d40160594d24e  formal/ChainX13J.lean
c84817641b519cd518558f19b03961b49bca25480f389d576decbf6cfa483e75  formal/ChainX13K.lean
c5594c90bfc09dbd577c622d713aeca80602f1e6b217525ed5f8d26589df9ec2  formal/ChainX13L.lean
f8b846d4cba965f9a02d608b36b594d0342f1fc0e7be01a0cd9d7b8fe7a52d16  formal/ChainX13M.lean
0d2338c9dcf85f0efbf1d68dbaf52b2fab6331caac1a267a732a34d50e5d2d40  formal/ChainX13N.lean
3069011eb40aa66c96368ad500f4231dca560075ad4eac42da168c2f845cd8a2  formal/ChainX13O.lean
8b6eb54c546fd4c3c52347dc6b319123cdbcf3f4ddd00744d6e2ca11094911ed  formal/ChainX13P.lean
4039f4602206cd1e991a150bb2b8f0f54513a4ac32266de3075086184ebe7d6c  formal/ChainX14A.lean
2947a87ea2f25de415b07598023d7026a929cc630749847a524008789c765d15  formal/ChainX14B.lean
e7f4efd21be49f27ba5ce412819c4e473aec4bb4f3cffafa39e4c385cba76d9f  formal/ChainX14C.lean
e3a53fe889829f9f624d2ad10099ece3d776be0222fc6394312e618b89cfb413  formal/ChainX14D.lean
3d2c0fc19180b91201730d1c77eff79861137ad5bb5bdc5dc72b6da6cad1c3b4  formal/ChainX14E.lean
63f45f8359f4bc00dfc50351c130a7afaa199f42af0baf37bf8912e265a27c88  formal/ChainX14F.lean
796ecc8cdf09009a0475059bd48c305d537a0da915a98efbce2d45a6e69e850c  formal/ChainX14G.lean
14b3f54f31cff8dc0f687c7491a10924f64e03adca076ce0feec84642fdb6945  formal/ChainX14H.lean
0c5208adea172b5c680f0c2597ec00a9ea2286eed0a44e0cec25fa382b76092b  formal/ChainX14I.lean
ead5001284140183681d05d362d87d03fc4425ce77106d761e734f13087910fe  formal/ChainX14J.lean
c77dbf70e6aef0cecd41df8cc4611b7ff6c925ab68a80ebd36712436fc4a0526  formal/ChainX14K.lean
c2c4b325a4ddfe82307e98cf008a867c0920fd52b0594e7bd302ab334ba3e692  formal/ChainX14L.lean
aec762579750ef36140a381058d689a31a09cec2992fe958b055fe434d8c6d7d  formal/ChainX14M.lean
de2a560a54c670b2e4c13455fc19aeb4b8d7af57f4ea655741563cc5720358ed  formal/ChainX14N.lean
af30d4e78aa622e12f01b4385ef1d822b530d0f99a77ee9f6ff3b895dc2f2d3e  formal/ChainX14O.lean
ff18629b0530010604b3bb006c2bfc5ed76a71e0ca2214e5b75a251fa1c5d47f  formal/ChainX14P.lean
03c6f7333b19be416dda3a948c52367aa34832525d7b541ea41daf18b59277b1  formal/ChainX15A.lean
4a290afdc91ebfca33431cf5c27e34b04f4d35de6c50de0faf544b622f87fdbc  formal/ChainX15B.lean
d0c44fdf01f7609db0229f6f82926008b3a5c0a1509f5fda02a13bda65f4f606  formal/ChainX15C.lean
8d3bdba762aa3988362a462898be58032c62f428c7e49f37845110a11afef9ba  formal/ChainX15D.lean
827614db23d5c2d84f8278fd07bd08e9829e76fe9b65e9410129dd455017f0d5  formal/ChainX15E.lean
62329ab17b5a3f565be5b27e961b2e94158921cedcec129694e8031a29224d5f  formal/ChainX15F.lean
7f0d8d4e03ad34ed569d2e601da136c9633f8e841b576ef189ed0bc0f64ec1e6  formal/ChainX15G.lean
d96ab624d714337c53faf64380f4f5de6951936bd46f49d1eef6e09a7136e53d  formal/ChainX15H.lean
60c9d055855947e8ba55d7438bba1e56d2d4fe9080282c6a4aadc3faf26584c0  formal/ChainX15I.lean
728ecfda37264987977e2be047e0c2ea157d206ae591d5ee6578f63a25a63f12  formal/ChainX15J.lean
dcf16078a31f226208a14a939b58c22a097d31dedf1fe9f39a4857d66ba4f504  formal/ChainX15K.lean
040c862628989626904b21202510d6d3e9c2502d6bf9af2a09fc98e3cacef868  formal/ChainX15L.lean
3e65cc959ec63d2672458f7c1c89186c9236f0d099d6d9f2fa9fc894ef4c8f3d  formal/ChainX15M.lean
2b31eb4030ebd82dcaf495d513e779923167e42413a22334982717cb0985e22a  formal/ChainX15N.lean
f8336763a2d4e36187f25d76a9cc5409c10e41da710aa523cd53121d43dc999a  formal/ChainX15O.lean
fc7e7bff6a307f040832c1201db33cbe6b688aa223c8f1b8e35086271348b790  formal/ChainX15P.lean
3ef0aa72b28934d5d510832c3182390d919fda89dea64d5cd9279e01391d8769  formal/ChainX16A.lean
33c4a6a3e2163cd578dc2bc3a8cc22e6d3a4823f27a490f1c1df1d1d82c74831  formal/ChainX16B.lean
c8f0c86be7e495d1f2cb1d14612f0b4c5ee0c4278bfa7c1a416205f32048dc6e  formal/ChainX16C.lean
11227ecc228568924a3456b85f87224ab898cc5e07843fed6906b24073045183  formal/ChainX16D.lean
63bee7c151fde80d128c64e4e60167db50e08c83d71ca99b3facaac47f4b1b03  formal/ChainX16E.lean
6607fa73ea6a216b5fdff279694467cc12c13f1f3c568169df469d0f2b3b3b95  formal/ChainX16F.lean
7b6f2e9daa145e17fa27de5f00725f2eaaeebe482f8e2e5419f95c6eece993ae  formal/ChainX16G.lean
d1120df2e2bd6287cad158f6aa0c90ec55050e59d2c7f1f63793c07d463867bc  formal/ChainX16H.lean
cf082b8def82249cd251b29f3e5b85a79cd176093efc6b95850d9fe786a5d8ed  formal/ChainX16I.lean
466924d6d71c70cf9632e7c4221038a7e313852090f9d5a0293fe238244dc0cd  formal/ChainX16J.lean
a6922901fe7ffd789330477f2ba0fb86fed329bf722e77944c2f0ab2260ffc6d  formal/ChainX16K.lean
3c2a4bb43f4e734a955202f75d9cbb740a768a472078fb51e6cb6a5178797dfc  formal/ChainX16L.lean
a0c0277ab338a96b620aecdc24fb45c504bb87ea7fe344b96e8922e8171723f4  formal/ChainX16M.lean
bc06b469f22f5f0418cbd53b03faf2857e07c7f9a7080e8bdeae0ba71635366e  formal/ChainX16N.lean
4e7852d4ad5800a5d21d77a3b9310d454f21e5c333b3c290c26aa284c3c8a855  formal/ChainX16O.lean
fd1f07345e4001ac6aada5a05ccf03f81a343cfeb5a21f767d0618f5c60aaeba  formal/ChainX16P.lean
2b7d59bdc0539b963972a774104a0f3913c99808a606fcd29e2852c858930762  formal/ChainX17A.lean
ccd59b1573f1806e32d196572f940c91b2d6d386cac6532afb99b2cbeed71d18  formal/ChainX17B.lean
e181a500d5c8660b2f0f1a3464553d332a0773bddc46f08b4803cab4b1854747  formal/ChainX17C.lean
d0e9cc1666ecfbb5d4205cb6c89d5fe4171c549a312adfd671489c255472f742  formal/ChainX17D.lean
6bc6c94b87c05880cb61bb179633944644834feeaeaee8caa142382c40994a34  formal/ChainX17E.lean
d724537942b4e5ac8eb2e8623cd57433f5cd0673e2b507a3f4ff2c80707f48ed  formal/ChainX17F.lean
41e94fcb068709f13721be63456f4e23f9deef3f3b6b305543e60ed3fcdc42d0  formal/ChainX17G.lean
c64b91a1b8f4d061c9753b847115717513fbe3e216d60577f89155602743ef4a  formal/ChainX17H.lean
f4548be404c1b0b28c4304c6bf75fc3f80417b7ecf84dce2d64ceb73392cbc76  formal/ChainX17I.lean
ef8997bdb565c625a32d7e0e058eb440abf5edaf4cd8b99f1142745477423808  formal/ChainX17J.lean
752463ef53f9f46c67ada424a9743bec5a79253e2468469e414b6d7c05af092b  formal/ChainX17K.lean
1ae776210e83e42000e01f227b5e66d6bd48139921a85275403e9ddc83857f9a  formal/ChainX17L.lean
bfdcb91f6259626361aa3215d0e5b10a565362b8559bf4a3b5345bbbc6187379  formal/ChainX17M.lean
2367cb5176c9fbb9197fd95ecdda4d227ec45aa3367407a8fba2b01219de4e5e  formal/ChainX17N.lean
358d9bf64767306794ccfb36a58426934e409674a0ecb59974224904f1e294bc  formal/ChainX17O.lean
099e4c33355276d76eccf78be5c0117edd5bba6dfa3ac234d4c62ea67e5d0d7c  formal/ChainX17P.lean
91eaedc16de41a19554536371824fa856a556dd08bc58d6c5b3b4c219232b7f4  formal/ChainX18A.lean
805badc46978bf2119037777dbe35594c6053106f7b0cd8905ae007154c73cd1  formal/ChainX18B.lean
b345bf506932dd9fa86fa80366fb46519b7bca44c7027b3c406ba7b7c855e9c0  formal/ChainX18C.lean
39f823811d7829a572033f5eac507669c1bf13fd643c6939d0eb3084b19e2951  formal/ChainX18D.lean
ee767bcadbb94c9b82ef3a612475efd79db0ea82f74abde2ef0b00a3a7dfc4ff  formal/ChainX18E.lean
7e869c4fc13f1e3f129592bc11e776ad08676ef73a28506c842ca66f0ff6b40a  formal/ChainX18F.lean
a9992abe000d63a08787081a9510dd2209212e2193e9d5184d88c58fa4c453a0  formal/ChainX18G.lean
12c4136b0d96c7ba6a57dff17602cfc7ec6f73764d5bc193d5b8542feb0dfb9a  formal/ChainX18H.lean
98da3ddc03934ef284db792002bba3c0df34c0e6fdec286807a2e709cebb3a75  formal/ChainX18I.lean
503333b31836ffc7f5d94171f16ba2415adeaf4bb1901ef63986f3702781ddc3  formal/ChainX18J.lean
e2098a4554b8ed1b427b14f1d75713b6d2e1eab03995c35130e6beddacae544f  formal/ChainX18K.lean
2600a0db3d59c33f9d300494e1665126ea889c2944681ab9f31a9913b9c9ab8e  formal/ChainX18L.lean
d02fac84cd3805693fd24eb599dffa9da6677c47eaf0a1d95876feb072be9830  formal/ChainX18M.lean
56e0abce6e434043a815db770f34aa8ed91086f710298c7d5fdc44fe5d60dfca  formal/ChainX18N.lean
286adb679b36f5f53ec65c3c723b67827041a775422031d33769a19e892e110f  formal/ChainX18O.lean
43d4c3a5a899e5b0bafec7b4724dd0f5ddaf9da4ffdb3e0c7736ed461d12c023  formal/ChainX18P.lean
e7599464c03caca4957ce7b909341d2266646f9dd490e07c7538e047da09fecd  formal/ChainX19A.lean
39cfbd67e5964296bad44adc9483b4ca57c1f28313254b5aa325929402bfbbd1  formal/ChainX19B.lean
41955cf206f72e54585aaf18abf0c02d3c04e250ca24df039c5fb006f90a8990  formal/ChainX19C.lean
5acee4c57ab586e314e471d0fc0dc0eb369c7c24907b7fb1eb0769b52cce0674  formal/ChainX19D.lean
70a2b707609bd99e6a8bad018db4c960b534ad7018eeea7fbb7e1624a34484c7  formal/ChainX19E.lean
6983ae1ff06db5e36a1148511a19c042a3d8f499a76adc4bb0da33b48ecd73a2  formal/ChainX19F.lean
1be120b83fb546806e9940949b9a955812b710ce04e3516a777301e7cb867336  formal/ChainX19G.lean
358696887e1e0706d98589d1013143572ddbae088e9a7394066a7d328737061e  formal/ChainX19H.lean
ae7dfa37d3dc71a4b70e3baeede739d43a1d106ae649d8419d7185decab652a6  formal/ChainX19I.lean
a6fb9856b49ea60ac900a04f6e9d64ad7a7f620c6e60395299164f96178a378a  formal/ChainX19J.lean
9cac3dce0fc7cec0ec546ef64379cf00caba4560450d1c247b169442eeb1f65b  formal/ChainX19K.lean
812a60a11ae2d37440ce49dfb060d4f962df67d4fa5766b531c6dcabdf076aa3  formal/ChainX19L.lean
558f584ab5e00d1fb9bd0cab9c1dc38eaed537c132253f9224ae874a3f4936d0  formal/ChainX19M.lean
58085953bf534db367ba715684b364cb263ffb7919de3346b80f9caf80a9222d  formal/ChainX19N.lean
14b2a77bdf6916de0c85ba3ea14cd178e1bdf0decd379b0b2cef3943b12f671e  formal/ChainX19O.lean
a1c5c8c9e4aa38499740d8e70e7b1b6a91711fc90d3d0603ec7b7f1ac7ca2566  formal/ChainX19P.lean
db0e53db34a71ffe5a8f75cf65b10c4988428293dba163deb07acfe72977fc7d  formal/ChainX3A.lean
ea016eea69db2c15458d7a5139c30f8f632ab2dd7d9a12136b26b78304a098d9  formal/ChainX3B.lean
45a2f0dd933a7c1193acc77dc2b026734a21759c0da677f1918bb64cceae7fa0  formal/ChainX3C.lean
7427b4783c76e500091e49317e6eeb2594848808dfbfe3cbd3ac2bdcc79ab4d6  formal/ChainX3D.lean
dc76b8d2b897bfad44f0b837966fcd0ac5c81b47292ae6afe2e3fd90c23434a7  formal/ChainX3E.lean
d134c2c45840b79622e00276dfaff74b3895a90b44ad639019d351a85384d59d  formal/ChainX3F.lean
d3f54dbc906de42cc64b984de5772f1d4f20c6459c6ad9dcac510a0ce04bc35c  formal/ChainX3G.lean
e1e009255305cc6276006759094fc23a8c346963686c68bd937a08975242b2d4  formal/ChainX3H.lean
8136311d1bc289d9864bc9ff814148326401c4146665069af2957447b0f1acee  formal/ChainX3I.lean
7265eceea427ba4ff70bbcfbf228fa1f1340d0ce255f4aab3138ac10be59f20d  formal/ChainX3J.lean
9cf909d527740b436c4a90be3e8d8595170ebf37885fb60667fb0664d69f30a2  formal/ChainX3K.lean
17af77f40abed79a9b3ce7836e75fb562e712fe544628aa3fb8d68730a583e82  formal/ChainX3L.lean
d68cbbfb35135dc057472bb9d77280fc869e186d13c74a4595596166d4686188  formal/ChainX3M.lean
92a2766dcb9c4810453a853162ece6f6110c9f6042e7479fe277cdd78de53ffa  formal/ChainX3N.lean
a72c12bf8ac9250e88c04b2d1ae5af273b54f65e7d0942edf3fa5d490c81ec0c  formal/ChainX3O.lean
184789f86df7e7b32bb9518c92293b402274662ef17f08ab3de85c98dc13cd10  formal/ChainX3P.lean
32c9ab9a4f2c1000e240797539f58f343e4cef2278a59b2f5f742ed109f9424f  formal/ChainX4A.lean
8b0444ab0c291d674cbd8f168c2a7d20c383ffc674d3bce942fb37ce750d22b6  formal/ChainX4B.lean
7b76f41cff1e4c8ce3b382d1f12e239393df08fd0e869eb30e12627d600749a0  formal/ChainX4C.lean
c3f7e23ea51b5b88d6126093702f08455904dda6350de8a5968e6d7345ec96c2  formal/ChainX4D.lean
277b7b7aa6f5a1c9511b84051b164300553778688e3a6dba1b8f2116d40ee1f0  formal/ChainX4E.lean
6c896c67fc74163ebaa902e29de23097b9141797738f520a6c715d8b2fb777b0  formal/ChainX4F.lean
48ce88ee6562945c86d1ba5b31f0453a38094ff2db4d7021b8224409c6554e9c  formal/ChainX4G.lean
f34a8e517e4eafc7d8efb388670050d9f0a50ea4e802dc553b415e2223ed0e01  formal/ChainX4H.lean
f294c01532cc5050d7d535f7938f7838bbec50b5e2084015ae2a037e5852ea9a  formal/ChainX4I.lean
6cbe3afcbc62a24eac7cce97f2c4b5c3086d918ca609ef9c8571d89e02a9d2e4  formal/ChainX4J.lean
b6b5ef8c0309e8aa07496630ca5e14962f586bfbe8b4d6d559c5cdb192a5c292  formal/ChainX4K.lean
2ec5c71b7276fc984a124a6a0330dd025ada1b5862989a1f4004fa076039bcfb  formal/ChainX4L.lean
9e39142cc55ca49d7f1e48b8263f6bde5a1487c97192bca9eaacadc87ff58d8b  formal/ChainX4M.lean
c8fe1222dd3f7a7bb987ccd1f0fb1a8914ef50e50c71604ef653c19b6ff198e3  formal/ChainX4N.lean
50dc2787a7bdeffd9d66885be58431d61e98b7c49797cdd8ac7687dafe017bc1  formal/ChainX4O.lean
8ded20f494316e2df3e2456a4fcc463e287760493cb92ec262eb881f0ba72f6b  formal/ChainX4P.lean
2498331c046626bb41171ddabf45dc213bbca61a9d0a62a125e36da6ec571a1c  formal/ChainX5A.lean
c04236ef5f16b35eb280b4ea739c539d2c03f24a4bf245f05d1c42b3b5a86f32  formal/ChainX5B.lean
942a95de6f7f0b703c3de88a2ca39b5f07e099c1b38ba8d59c464a8c053a26cf  formal/ChainX5C.lean
13df0728687df5c483c13d37baa00afc77e6b8089de2b38fabfca1e4ded06035  formal/ChainX5D.lean
98df2ea4d5ef40838358d9ae56ebdca6334b2b854b984f68230678aacbc2d436  formal/ChainX5E.lean
b71023719e9c6142da99e90dc4e47e73c2edc369638a1ccf63d8395529c56681  formal/ChainX5F.lean
6fed619d5e82625ea5eaf3b32a621c1491cef428ba4b0b547e77474d00a89260  formal/ChainX5G.lean
ef36ee5465f533a953a9e5ed643bca3624e81f401590b5b23a5ebf51f3b3f300  formal/ChainX5H.lean
c2f756dc7290ed092ce4ecd69f3e4d97e2eb1624083ddccb60a36186be157237  formal/ChainX5I.lean
7b9e3adb3e80b446f61bdc1f7c1fdd4b1d4c7538656d7196da9df52e93ccfe7d  formal/ChainX5J.lean
10261c1fc5188e49a70cebcc553d54841e202894929257f8d3f112a9b4857924  formal/ChainX5K.lean
a86ca97af4d3ef700b582a0bd3f2a097810bdc52750e678dbc87519117aa7ad5  formal/ChainX5L.lean
62eebd6c6996e57635ac7fe0217b0c9c0fabe4c515bf1aec7efbcb1eabe5b857  formal/ChainX5M.lean
e963986df264378cdd5d98236944d2b09623389b356811de527274443aeb8e23  formal/ChainX5N.lean
ff96c78c6354441a1656a2496b300a61ac8da62b11370dbe2eb82d2c2807ac2f  formal/ChainX5O.lean
a01ffa26f3fd6ab55d92bae9635f1f20ce4733cbc21f1ca9b2633ecce839c103  formal/ChainX5P.lean
4585413fc3977a8309214d73f945fc98eeef9d44cb64fefb250e62a83b6610c0  formal/ChainX6A.lean
160a025bb457a87b5983befd802e3da4bd5aae285758a04e5a674f2ef291ffe8  formal/ChainX6B.lean
b375fe63b2d8f022908956372b8cae18e28748dfc885051167ee4137913fa98a  formal/ChainX6C.lean
a95623bed2850955ab1fc1b429124ca1cf4bedcbdcd5fc1a88e1552090ba8da5  formal/ChainX6D.lean
163f845b804fc87c251418ed2b2e85ff70b4dee9416e44600734b2f9d8d53e6c  formal/ChainX6E.lean
7627ee95bbfadc32befd4c5cbe140231c52e182d5146cdc640b87cd60579def3  formal/ChainX6F.lean
b82a45b7bd27db7f09fd044054569e083d355d7f1cdb22942c6e7bb725eff55e  formal/ChainX6G.lean
638a51212c76f649ff6f4696858241328a7cce0124486317f5e1e4a1017fb0dc  formal/ChainX6H.lean
c1516da7892a71772c3388fae10aec367ff7f45dcf601d0654ba92e44e2fff95  formal/ChainX6I.lean
e2fe119fa12c673e5fd71591edb6b3dcc13b9f3b24da52d9720ef9be47714664  formal/ChainX6J.lean
5d1fcaebc7af3a39208e9047a6a846cc5ac4e63082c795eabab310addbaede7d  formal/ChainX6K.lean
90837ad65928871b5d38d9dec4c0e34691f19b8868f0e14c0355a8e65ed15a30  formal/ChainX6L.lean
b1b8d0f11f513f758a744cfcf209ed0d270bc766291b57dcc39467e87e1abb06  formal/ChainX6M.lean
d2248cac52cee45eaa3f083e60885c7ac0f505f528c89658571eca5fd61155d3  formal/ChainX6N.lean
c43938ce49b1dd0cc6c8be4a2bf210306be1c3de6ab22a030559aa36ec354ad8  formal/ChainX6O.lean
268f50b6faeedec7109c4e29c4cd2e97c6c59232be3f27b222864c9a3445c0ad  formal/ChainX6P.lean
2b5108bc89f3675edc638d7e934557f1b77d639e9a15fa150094e20db80da9f1  formal/ChainX7A.lean
103d4e321207ceab65e53ec282787e9e1296c23b767b830b28454d40df04907d  formal/ChainX7B.lean
2422d993c6704e98d286b497f4604f6c2167d2ee84a1a2af75cad65814e70259  formal/ChainX7C.lean
903bbe803f1c0526a8af5ad5e751f0395ae52bf27d629aa7a827616b6735c2b5  formal/ChainX7D.lean
d628eef1f617b84276f070f9f551d95514bb7d144abb202e43f5fcbda755529a  formal/ChainX7E.lean
28d085d0aa06433343a3a2a7317e1ace91bdb0d564e746247202b1c84a502a94  formal/ChainX7F.lean
fc938473fddb356522dff499445e3c0749f1bfc4eec2d99430421e0fbb0aa474  formal/ChainX7G.lean
682ba85d81d87d246e0924af0487aff9f51a67f43875ec2d61d7ac81ebe7f6c0  formal/ChainX7H.lean
8d5b9b0c13fb94d6a94c65175eeecab16f84453644c875bcc01f9e3b52be43f4  formal/ChainX7I.lean
09401dbfd49afff79649a725c6611d4322d9bfcf56033a703bbdc4023ca430bf  formal/ChainX7J.lean
18e7c123edada7c6c9457623e037393d09dd81edafe8c3e34f5a1662be1ca0bd  formal/ChainX7K.lean
0078bb5483b24ddee94b7d50fea4ba90a73d0dd1e1891823a126828ffcd00cf5  formal/ChainX7L.lean
4b01ac629616a001af41d5a73df34279be47f1ea288bd20f609414e2d9e04bf8  formal/ChainX7M.lean
b4cbdcc7036562632fa8b3d365bea5c5a7fe08254887aad6a1f4299bf9e7d7ce  formal/ChainX7N.lean
398fb5e8c874502b70b15d914ea7a01b6f4d3815a2806332cb1cb16748fc24bb  formal/ChainX7O.lean
2d3a873f3a33ce33ea25ef09a5cb68290e835588b1aada4cb8409eaa4e5d3285  formal/ChainX7P.lean
549d09cf2c28c178418bae46fa330f42bd9d9a9794a8fb8f823fde32532efefa  formal/ChainX7Q.lean
40d3eba74a9b8c5aa99ebeaaca692cd7ccc1bd808b27bc1184f56b3c1f7e8aa2  formal/ChainX7R.lean
6fd256f09dbe9f6f85e9836a5a8d156337cba74a8c7690d9f9c2e403b0f31b97  formal/ChainX7S.lean
e55bd3ea7cede530d89f6be6ebfdf8fed043f1ad4a2e07e366a009c55c1b885c  formal/ChainX8A.lean
f53cba3a68735f9e44dce6fa5bf649e9530fbf82336183fc5900011ad08eba6d  formal/ChainX8B.lean
584d1529e0283aac5eb80857052495f5abbd972483a6ab5b44cc188ef91e87f2  formal/ChainX8C.lean
7a9dd2918b58a197abc779094e6b107a92a7a6adb9adbdc4c286f0700aa25e44  formal/ChainX8D.lean
d1584c18ae04c8df79d7895f990bcec2305ccaef78edd1f434fb81164dd01c78  formal/ChainX8E.lean
680f32f4ecf1f280bd377de4eefe528a95bd328330bef8446db475c149632065  formal/ChainX8F.lean
daa01efcade5af9d877d0071be2863453abea20b462745dc47c6e5769af03219  formal/ChainX8G.lean
32a0a0e8fa40698eb1ced293aace73aaaf10c8506c5f0b2a928c41599fec0f8e  formal/ChainX8H.lean
f20233daa61d1a204d011990caa599c8a52ad838ecf5cd54b68c5c7fc26dba1d  formal/ChainX8I.lean
db4aecdaf7c30d37a1011cac3e249671d2c71d03f067818c7ee0ebe03788270c  formal/ChainX8J.lean
832eb94f61f86b87c6acc70f6c7deaa8e488003cc1fc0b24a0bea7843f611222  formal/ChainX8K.lean
c4ee0ffe0f90d669a6c2b770936ea5919d8054b41c3f96a989682e71cffe4efc  formal/ChainX8L.lean
0a405043621726c7685d05bc50b51297fd5280f20019012bfc825d719ef53b0b  formal/ChainX8M.lean
da14c596bc6dd0c4eec63cacf1f6d844c5ec5932c2d55ad06a5b9f8687284e00  formal/ChainX8N.lean
d1a6479e720676e6f7a0dba128864c89ce90943904e60baa430e70d638e33643  formal/ChainX8O.lean
fa15c4cb5005c5e7f294fe1bb438236465e771ad4b901601160b3b19b251b4ce  formal/ChainX8P.lean
4a85ccd4e84d4c1d27aa7562ad6e61cd8c08c4a1a47a9a2aba87b1f2018a9c03  formal/ChainX8Q.lean
47b7df9c618c96e2ed9d969ca4e590b2682dec0843929eaecb8b75b600be5f19  formal/Check8A.lean
1ab892477b3ef78f93d3da5222b23d9c4cdd5ab9c1a5a63b056e04b17a73fc36  formal/Check8B.lean
eced1d8dd8aabcf470ca9268dfb13e4654b2223df68f3398d63a64f0e4e614c2  formal/Check8C.lean
affea3da1c22db2861fbb4d731c3cc0c1b47f35641b54b16147d6a08acfdfe32  formal/Check8D.lean
ca8ebac3da588bbd16a3d36eb94bec1d9c8b2bf28ca54aca3b2e7726cb7ff893  formal/Check8E.lean
999ef8bab39c71b8bc466925c50e96808e32c71d08ee371077aac0ba49c4932a  formal/Check8F.lean
b7bba539bf8586b9b999096b539a030326ab3e9c620bbb097f7747ba37dc2fb8  formal/Check8G.lean
b379653dedf990a23ff7c4a43fd968bae1ec1137bc447af9ccc5817a5a923775  formal/Check8H.lean
6de1cc10084a4edfec699de6a28d9071e9b2c083745afcf5ecce070376241e36  formal/Check8I.lean
45dbb70682955cfc42034617947269200c6dcbb73346ec4e6535ffe3df536c42  formal/Check8J.lean
51b0b6bac0239f83274423400742463925876a00d5b11c8d6ad8c07fbd53bf7a  formal/Check8K.lean
f2068cd71de466f6c4d2c1579a5e0c1747dbdc8d0b0dc85c526dddcfe39b8ff5  formal/Check8L.lean
73ae642b5c3ece8d36c82770ec2a9ea43262a8af287617cbcf52fcdf075d8a25  formal/Check8M.lean
1f7661ecb3349c6dd85f4d08dc21ba9e9b1613e66760a2d7122329a64beac463  formal/Check8N.lean
252f50b0831e02430239e37f4296a98b582ace9ed359a528b30016fb2772350d  formal/Check8O.lean
ceb01292dc504a531cef7047621253d4bc341ca73bcb0520f120ca5c922e5506  formal/Check8P.lean
5d15c8b70c3d61ee6efc0377e47ea313b44e7083516068c24512beae88bcaaf6  formal/Clock9.lean
e2663bac73f09d4c50ea736b539aaba89f36cb9726552486bda6de1cd4da5e3c  formal/ClockTwelve.lean
d77f201d9c6ef30518b0efb55d902c10ec65cfa23568052aed61b4fc555246c3  formal/CommonTen.lean
18fa34656cc83ad5ea639c4c48672712f41f4595c77b24b02cd14c02061832a3  formal/Control8.lean
f308bf08d5c9fd90b2aebe270f55df6de6087ecf3cbd8c0e97208a65a55b701c  formal/CountEleven.lean
f4f713fca5f296e41bb95f44d437056306b035d031f0850d7230dc7804e8a5ba  formal/CountTen.lean
b1c65555c93f5f2a437ce63bf75019a4eee2762bbc7c5b71b351edd2e45f8b91  formal/Cover.lean
c359c461816e1a3fd43b9854bf0640252f4419af88632065e2e643c75c3b8034  formal/CubeTen.lean
c48bae7a15b843b211b10000ac43afcdcfb43d75eb4242e93226f3cb893fd4d4  formal/CycleTen.lean
8eede205471887d5783291ca3cb9ce9dcef4bbdf55d59e60c7a352be7eace269  formal/DataTen0.lean
9990699c96dad3d59d8ec31f7f54aee92792f823d602312d2c9292b003d84336  formal/DataTen1.lean
a28b51dd97aa90342f073dbf10012211b065e975068b8f5746c93a02d453077f  formal/DataTen2.lean
0668afa83366598f57e7bfbcf4b0ef1dd965d96b61c2b4663f6f8bd5d8c988ed  formal/DataTen20.lean
e7bb28e28dd36a7ddd4d5417404099737054f817e67421bb31b2a596d318cfd5  formal/DataTen21.lean
7378abab1f48d7d2d88408451ff9e243f1a282b382e8e9d66b2cd59928afe2d9  formal/DataTen22.lean
607cbaf7aec6b0a12374667c603db95faf66c1f8052a807428d2f986bf98b5dd  formal/DataTen23.lean
fb869cbea16fe69d80fe2b085bfc27f04beb3067b1e9aaedc5b082e888dbd331  formal/DataTen24.lean
1d1627aa6c1f7715f0eb10074483b6e607893038149daf451e322665f8d5ac48  formal/DataTen25.lean
f8b39a1a88022b79543f8c32972068a6c3b14148bab03016e2fae645688de486  formal/Decays8.lean
093c67d15816548a1e7d0a0b797ca1d5a5a23469b7188a23c40cf235d40fca2a  formal/DirectTen.lean
be24bea57ca8ad92f6bef798ca391deef7d0ff57744139d6f1827941280e9ec4  formal/DynamicsEleven.lean
76a9cd94d6f8f7d8803b7e829654cc4fd3dfe549bc2b4fc0f7f08fe2422634f4  formal/DynamicsTen.lean
00c3629d72357aa0f06a89f31275129e2b71845a43eba5f65702a09f5feb8b90  formal/ETrial.lean
9502f509bccc56023a8ee90ecc41d3436fdc2f1f8053f0e6814b16beda8fd57a  formal/Edges.lean
830a1a5fb70f62e6f2cdc37e4a1e8fce0ddd55f27ea5e9565d0ac5c752699e2e  formal/End8.lean
cd06523df824d7ae5e1b564c6ce56e01e7a8694f7eb0087ac31799815ef1a3e8  formal/End9.lean
c1c560589748978b560e1ef1af188b7a5632e8620851d7961b352907161b5f20  formal/Entropy.lean
a6a2f5822c0c87079b27bf0c38841ddea56c04d8710f5c37260f0ff8af18fa10  formal/Envelope.lean
7d6276e0db5f8bf815f0a666397d8100eb104b1e88068c15b42f6c1294021b8b  formal/EnvelopeBound.lean
509ec5e8dd4d02495f9d535e6601568cb80a7140115d5c68760466acd66a19fd  formal/ErrorFace.lean
f672fb9ba043cbfa51b0145535914fe72269a6fe340291259f308aaf0074f94d  formal/EscapeTen.lean
814b19f924a0addc9d8d80c365efa377e18ec1b7937cb16a3a6333600bbdcc2b  formal/Exit.lean
453d3cb6eac90d5c218909b3cc113bda884088ad25b07b0b429e9a2bce16b54e  formal/ExpStability.lean
71ffe67b67c4970eb0b887029f55863f2c24711c98a10ccf0e81980f491327ab  formal/Exponent.lean
de0bfc72eafc39c643fdaa0a4a411a89dd24d1890484ef356a173307415bba88  formal/FCheck8.lean
6897792fda53e87643f4b349d2b08dd94c56b0007f079da840387c630fa289ef  formal/Factor.lean
b489408c34c99a4b0e020836848faf580a9aa83887945d3786174f5d2b9489c8  formal/FastTwelve.lean
1de3c3c092d58990aaa61b570b48cbda272be47798970e0ef111036b60667739  formal/Field8.lean
e53f8a7a4617ba8b4700291edee976e418cfa8cb1ee0aa1454401b10eb536765  formal/Field9.lean
71be336547f3d3e5acfac8593ad35b984e3289341e43714bba0e68cac0d71b48  formal/FieldDefs8.lean
44e3680cf548797541924f65d6fde30f03715a0426d24e28dc3a9ee27b3931a8  formal/FieldDefs9.lean
92a83ab4352180ab1c8739f772da0f4199527624d10f95bc96717751590b05ef  formal/Finish9.lean
6f88a57392037c8d240d97d88baa6a575f6df9711943b157366a0d6c21d7866a  formal/FiniteTwelve.lean
fe0c5128260ca3e3770dc6e2212683c72f94a3c5a666ae58e14196b9cdeb9f3e  formal/FirstExp.lean
2cf13144290f762a862d3dce4a0f3371ec1f17ff58a116b0b0039e546ca877b5  formal/FirstVoltage.lean
014198cca8563274cd58bb69a0a9b08bf11755eabd3980c29073375c439a5625  formal/FlightTen0.lean
6f6a48cad5becf4a888517034b6bd2cdd5d3da9dfd4469ae419847c7bfb04391  formal/FlightTen1.lean
42cbfeb461c01a30397f7c98d93b2ff0c6ae12181f9e40ca75b42b52628200a7  formal/FlightTen2.lean
6ba887c8f4efd47e134a9988bc55836743a946eab48a7a499688a903631c00c8  formal/FlightTen20.lean
660aa950200a04977044450658394ae09e8490340ab3513a5c136a70eacd6cc0  formal/FlightTen21.lean
eafe693be733adc4c7b9e61e1d5410b62cf0450c75d49ccd8716dbd523f5313f  formal/FlightTen22.lean
04ee002950ffb199a650bcc84984c87e7057b07b6e50851df3d1fce43f27c27b  formal/FlightTen23.lean
23537d62f53ae1e490492c4f1b6004c421cc45031a0fa6ba460c6704ba590e84  formal/FlightTen24.lean
bd62215442a9c81ffb3c2ea701595e086c906f8d18ef8c87509ab5a5fb6019d1  formal/FlightTen25.lean
9e7bc010076e2e87d10e179f2935ab3531f34fbca3dd9ab89ea451ff276ca235  formal/FlightX10.lean
8c1b129f0f1dd43581e4ab70ad2c3f8dd5d987a3894256e6b6d7c8fbff3e3392  formal/FlightX11.lean
4736a215cade160a37cdef21ee866c30d9b9787f7f5dc18fd9606aa23405bf68  formal/FlightX12.lean
515730cc5844fe7251099d227482fe5cb82c7dae74dda43dc4285503f97977d5  formal/FlightX13.lean
b157882ba8fff08dc9ba117b472c794366a5b33ecdbf3b08ca7fdaf5757a13d6  formal/FlightX14.lean
03e252e999af7ef504d774c61168a7f79f4b4c7d7580b161997b65ef702523bb  formal/FlightX15.lean
0a6e5a5007c1b259657efa0207d72fd19cb743a8ce8466ffc4a13fe8868cc15f  formal/FlightX16.lean
d38050f60e33d9996260e0cb2a387efba6d7d98cdab5d33e8b21203929cf9cd9  formal/FlightX17.lean
91c75b079ab05e3b1bf10a5c9dab78d2106d1cafb758617a99a7d586ca249043  formal/FlightX18.lean
37bb17678fa20e9ee806092864165b44a97fa37d4c3a22f0d66d90c8c167daa1  formal/FlightX19.lean
293b1c3cfc9df848b8e2dfa600920c79cbccaa804ddf9c14b4d02086f2b05fa0  formal/FlightX3.lean
4a35eaf2b878fe7cb1ea4c24f374848b9a24273fdd4fbd91487dcfd1ccf51b5a  formal/FlightX4.lean
311f9bed7398d4e89b333e86105247e01d1b648fa0daa0df9dfaf3647fc92f3d  formal/FlightX5.lean
d88de5bcad67af890a6ef3bef1694129a1928f9f03120e199eeaca01bdc33080  formal/FlightX6.lean
2fec0eb3b8cd2488b2e72a11eee4bf681400c77a41e9169565bdd828c5ef6ae6  formal/FlightX7.lean
acef961fdd6af51ca0dcab089d61171ac4fbb778329e928a31d849aa0010d114  formal/FlightX8.lean
86a991d0c86b00afb1d4def035cf02654d71c59cc7d119a78d4c564dae61eb14  formal/Flow.lean
b056e92bdee7ca596b248dbec028fd32fa0866c1259fd9f674e004789419841c  formal/FlowInstabilityTen.lean
e8af795946738275e224a9a00709bfebbd48bf86e0d0553bf0bd62c0dbf9244a  formal/Fraction8.lean
269679252623b52606b0e41689d24da510e293e31f4bf1fa6c56ee4243e26263  formal/FrameTenA.lean
d53f011041ada98faa0580fe2947887d41d417063bdf610e63f3af481852bb53  formal/FrameTenB.lean
ed6f941f69d4dd6f70666aaab82d89b798830acf8eefc28f4c4390a1d04d392f  formal/FrameTenC.lean
4ef0f6ecac37683854ab38261f406f09bab3e1c2fec5bd5c77c1b8d1c6b765af  formal/FrameTenD.lean
77ce93bbceb8ec00ea22ad2d9513e320aa47ca0623bb1bf38b0f35ff3605e747  formal/FrameTenE.lean
f1efc724881cba178550216fd3c829b8c49ab24320f18ba5a73f1669c83b08ee  formal/FrameTenF.lean
8e8eda9ca6f76a6fbbca0e3989d473797b70abd7c47c56ff042d87f9c9476f09  formal/FrameTenG.lean
f066c597396b541aca9cdf6c5934b8e9ed671bcd6e49367509cc1d48db18a48a  formal/FrameTenH.lean
6847eeabd22b722cab01d605895b2381a3009ad6eaba017ce2bdc1e96a69728a  formal/FrameTenI.lean
7d91fe9e99f67d0708e6a0afc1d316420adf38b83ef94a04c2315bde9df3f8e7  formal/FrameTenJ.lean
6d633d661fe70c9c2a0836d843be05f7301c6d4fbfb79dbf9d9dbf5bfac15a57  formal/FrameTenK.lean
8aad0d33af8c67de68c0b23bac480934d7c9794b3ce4bba27d2ee21b270cca3e  formal/FrameTenL.lean
fc1579c2674b932079d1a8c59bc1d826c7b665dc5f5d7c86c734c809ae70188d  formal/FrameTenM.lean
eb9615d77e545d799a3fb90c750d0e79c72380e51b109ed9b714b4fe4505bf2c  formal/FrameTenN.lean
37feaefd0bff93eebf190c06178c8d2e7f3c8b3cad61bc1e00f669598abff569  formal/FrameTenO.lean
431a02cc66cbada5d2bc42a82b501bf4bbbf4154db44ebc6d5a0a25b998b55f6  formal/FrameTenP.lean
ff8a674a5de940fcfa9f404706c083b8e5a59e25740babc1d3e1b4a6ae47a3a5  formal/GapTen.lean
4d087741297caf3714506279a57535c55deb9dd01fc4e16d94af07411cbe17a1  formal/GapTwelve.lean
a991726439545bd166a6ffeb8b6332fae9475635225a45b84f3caa8d97a0f13e  formal/Gate8.lean
d03d0efbc4ba56fa048397214876e82dcf2fa4ad4c872bfec5b5edd4ea599806  formal/Gate9.lean
493ec9ece0f9d1c3128e82a55462b62d40f618d61b9ae9e1c513a62bca8ff6ae  formal/GateFace.lean
96096fd522f0bd30e262f42ad72227a366a835480a034e28a45f5a49eb275d23  formal/Geometry.lean
7aa873d81e4817bb437118508e21fc8d6834b261034a51fb3374046735d2b509  formal/Geometry26.lean
06d6734b22459d4765647e88b70f51215953a3710db3a787ec893ccf6de5bc68  formal/Global.lean
e6360f19dc4364ee3bc26596c6750637b03fc3af1aedaaa219602949b0eab39f  formal/Gluing.lean
a571dcd1b3d92631f8f6acd19b815a1137b45163ac2871d69c0ec8c181a1d31b  formal/GramTilt.lean
06041bfdf297257fdb785b404c86d8a2ddd15f398b7684c378ee1edad9f1b524  formal/GramTrack.lean
fa9513808f6d8845c60f308e22337d80e5ecf0970e27c74ac28052e03de42b3f  formal/Gramian.lean
0bec4f0d8a84c41ae50310c3eac9d481d448720914227607d162c9e2e6c79beb  formal/GraphBaseTen.lean
50867c03af03b45e78b959303dfa80ea52287dbb2a352869caf2a0539632edd0  formal/GraphEntropy.lean
2754ac5590185b3c9513dc8e207544de7a4e7dda6338bf9c7b55a94e2d2cac82  formal/GraphTen.lean
a2469bcade8ab48c00b582890781d5b089412edccfa14603a2101d62d325b44e  formal/Growth.lean
5b6c9c9b681a3ebcd846a3b2feb04f50e0c8317f92132796e72724dc262445f6  formal/GrowthTwelve.lean
3ce3f6162ee97dfb036951abe6d59f07b87c79e750fc75a52a135ad0cf404e70  formal/HHField.lean
a1f6a850aab822f9df3379cd36df9c876245384ec8101818029adcb09cf10c37  formal/HHIntegral.lean
51c47791cc427a3fdcfd3e74cf67ea3922472fdeddb80e33a3a5bf0e8845a123  formal/HHLink.lean
41a0b825b839ba4fe855a4877c14d883ef4abe3038bb6bea05c0116cc618dfb6  formal/HHRates.lean
773068868965270131ee76d23465237b59bc5cdecfa459d99e73839b556c57fb  formal/HHResidual.lean
5f1f008ede1ac706af6f6fba9d8b630e804a9a51277841aaba69ebef0057708b  formal/HistoryEleven.lean
20d5c71fcd16e1bed6ea62af1afd063d9b86a10485d2cac6edc342881d0a6529  formal/HistoryTen.lean
a03fee48db6d07c0c77278e6a7cfd9f44c4fb5334e870e6f7f62e5015e9949d8  formal/Hit.lean
fa8a9d2fa614641a2bc314de1d815d1dc36a8af33200416e26e300d6fbae6d98  formal/Hit8.lean
2c1e087b188edaadb194cec4c7330e8558b56a2bfeb5c913e729581bcda45cf5  formal/HitArc8.lean
8699f13612cc279d465bf267d629b0efa6e1a3d20d998a1d1ae6fe2abc53f74e  formal/HitInput8.lean
30aa7a82487364b26bbf75fe15dfad61fc18c298f757a468f7d290711f26c076  formal/HitRows8.lean
ede1232cff6facc2b372fb19feab3d1bdca563dc8fb049ec1151871912e0f6d0  formal/HitTrial8.lean
7ef0c89d0fa06ee2bc82c17cd8070142f2b9eac00c7ca76b8828e4724ccd48df  formal/Horner.lean
99047ead739ce58b22b596d25ddaa7490c9a634f01410ee311071b5fc0bf3827  formal/InitExp.lean
39b93e5e30e915c5bf0d34a2c74185bdd04a05adcc8a44cddb3ed70715a11eee  formal/InitialX10.lean
9354e05fc05e6217985399615f301fa4f35dd97762bc1eeba1ff28c86bf75c2e  formal/InitialX11.lean
3dce2f79267592b8ce036d87d535dc86bec48d7c9f3529eee5334d261719a907  formal/InitialX12.lean
66a6a63030c93c57751ced38ea6950d669d9ca2386b9e47ae9bbd699d27bba43  formal/InitialX13.lean
20f9a1ce669415d0e7abcb373345de7dd65503dadedae0df709083de7152c03f  formal/InitialX14.lean
0ac70b887a12cde0166ba8f10c3e5773cd4198e17554323a3dc075b1a39904b7  formal/InitialX15.lean
f9907c964be3413c80ccd673207dafc1f363559a6b17a04ebc2b5730a0148b48  formal/InitialX16.lean
50609c7b1df4ef5aac30aa04b59125195b211c584d9dc57b90302910db89d5e6  formal/InitialX17.lean
0d3a116eab60fa1d96382702c5aa0d7906a86f94f2e32a5a6fc59be6c55b69e0  formal/InitialX18.lean
6f15678df76adb0f69820fe1ab052ccccbd09598ee9603ddc135d05e6f3a3440  formal/InitialX19.lean
f87d7cad9769a99e2be3a33f871d1aa80128b31b172d4b02543b06c4f5d48a0c  formal/InitialX3.lean
87fbe25c1564fcbf7863c7ae8f3eef745ad568a27cd1f96ad03b8780c40fb6e5  formal/InitialX4.lean
a31cd961437670722ce598a53f0bb4a4f3aceaf2c24ead2828c9aba28e68e124  formal/InitialX5.lean
73c2f2974ffe36da566bc54f21ab4ca98f9008609b7c702b0560a46b48968b7b  formal/InitialX6.lean
008eff53912c6425eb71b4371f395648bdde21ec351e00b4fc2957e48c597c96  formal/InitialX7.lean
aa0c306d399ac020156ec582bb94c271e4c31c6e64f937016293ccff6fd8d980  formal/InitialX8.lean
edc03b4abfd500747af9e0f03c429ca39f0952e61ff633813e3e882bd8640eea  formal/Input.lean
0973090e3a7a581be10b5c9a376246992595aa3c367d112c145624c4253d2548  formal/InstabilityTen.lean
9bd8d81339bf83ee9e683a0f604399c6707e54a936fadd7d6a23b97f35165831  formal/Interior.lean
0943f1d8151c0af64aa1c09bbef43ae0ccb631cb46c14222fd1f1d095af572ad  formal/Invariant.lean
bbc73a7e226a53454db41054ea92919cf47f15bc046f22a45190085c8108f69e  formal/JBound8.lean
eebdfc4b5fa8bdc27780073ee210ac18af3e1cf4422b5cadcf70dd0be13ed003  formal/JBound9.lean
c32faa27a8b63cf8966a0efae909441f7c31ea7bb4e265457c2676754c762368  formal/JCode8.lean
59737fca7237695958e610ad44e49f5192a0bcbf6ed63586aacdb64a6786756c  formal/JTrial8.lean
0f8a893c92d942db381f2a9dec5a4c40a603e738f68214d9398329bc43196623  formal/JValue8.lean
93ced8ee7a662f35ea3ce67a7fb6f34fa19a633799c6938e34c4002fe7a78e85  formal/JValue9.lean
c2344d7248f0fb22c0a5fb1f2800a86025adee62f0c7e9a177673694aeedc7c2  formal/Jac8A.lean
3fbe7845be1cccec627ee703196d0c061430dff6b089c1600cbd6b6a728b53e8  formal/Jac8B.lean
4f0cb5550df91a1034b85ee921fecdabb414fb8e06702555ebe118c7f7155630  formal/Jac8C.lean
056175348dd518cbe661d9af4df1696a5d51937849cff33da568d39c500c5c84  formal/Jac8D.lean
7e781735d3de1ed15a8208cc21f374507800c51f43bc986c9e7f45f042666cb4  formal/Jac8E.lean
e68ea2b7cd796eb42b722048c538663c767bb2ea24afb880300672105d38a21d  formal/Jac8F.lean
6261bf7543ddd840da5e76b260e3889b9acd7cf9d75de0e5961068fd5ba0ae06  formal/Jac8G.lean
27b6e0be4255e0cf469a250b4361d275cd0ca9312491253800c588a583cc7f3d  formal/Jac8H.lean
42729ba13c1fb0297a83f532b68bca949ed8b564f46aacc05978ec1df5d4ec57  formal/Jac8I.lean
b3d9e86400f4f4589204e08a1d03e33f1de781e167557078411543fd91ebee29  formal/Jac8J.lean
7ac1ad2493a0d3513a407b0d1139b776632522d4588c448488929fdad161095d  formal/Jac8K.lean
4216a571d057ccd57b57e7a4d3c9b04c74787a2076dadb9c4d4b9c45f1e2536c  formal/Jac8L.lean
edbe587c5bf4d79a2e14ec824cfa09a1332a8ebd25f4e85d5d36398b60603284  formal/Jac8M.lean
765320f6a509402b709b5ba103104e7c93d3256bdf2c77a0aec4db968a8c016e  formal/Jac8N.lean
e11f4b8c2250ad352100501f5db5ded366c753ddfd3b1f91eab390271a0c63f0  formal/Jac8O.lean
666155608bc646e3601b6a0dcfa80cdac8fb55df312520b625df859a814daffd  formal/Jac8P.lean
55da75466aea3928d305841a993e7989389b4acc3eab9012bc26fd9b28606061  formal/JacApprox8.lean
0a2f0c79db09e2ccf2c1f9c1cc16f85896d36160d699bad4a6abd0d43fbaa5c5  formal/Join9.lean
75807ed4ceeb9dc09e3147305f227a53b124afa2099c7c408b1b5c466124cf9c  formal/Journey.lean
afc20055fdac8a98d8bab869609a248f9544c0d2950037decfcd30af83197654  formal/Last.lean
c0e8ae86802961f2e0b8e022590b81c95e3deafccafcecf11da0e9bdaba69e60  formal/Launch9.lean
c35527a5d68b31f1eb0a293acdfda383a713c749db86100c6a224015d39be626  formal/Laws.lean
3c8ca7093c4c8a1dadf947f03df77c5dfcf697408839e0c8e84036d1ee88ae85  formal/LimitEleven.lean
361516ba37af518fb483165413b92aef51f163c33b867369657a0997793f97d9  formal/LinksEleven.lean
8c37c4e4917f1ab794d833f9852bd0529c45a073c9d0b820801b57d98ea146e7  formal/Local8.lean
d24297f4e64d9ca17fddce9c6a823715988b8659b46cfe4b35d43612c33c8c8a  formal/Local9.lean
883fd877471fd423d97eb5a43ba2fd46f83236b709a69e2e488e47fbb644318f  formal/LocalCore8.lean
0378962474bf9158279913e848403a24326e33ffa191a6502ed077b4642fd205  formal/Localization9.lean
967b93e1a4290955b47820b6e5b6929d0ed00919bd8e2120f35a27e0a83f6c4a  formal/LoopTen.lean
d50b4a93da4dee9adc9c6c703599543db745a32e5e4312f9ed9db4f1b0167877  formal/MapEleven.lean
de264a63b642e8cd66374bcad5163ad620e2dc53d633bd6c3c9d45c5b73730d5  formal/Margins9.lean
5cc1342a011df09370bd0109c564d4212ec0a4b809157ce70bf989c8fca900a9  formal/Marker.lean
39ed4f2528f0a10eb44bfef3c19362177322af65514d5d9c75ddf8a9956ad5b5  formal/MarkerGrowth.lean
b01bab4fe1a8f4afe1706e27077ac2253651d04818a35eaa92e2b40e6ce1a124  formal/Mask8.lean
9deb7b184f514a9b6082f45ce0782865699894773cefa21b686ae60c9df79fae  formal/MeshTen.lean
7b7ed630816ff636b9723ed2ec48301671bdb796617c4d8913d9b8d347fc3079  formal/MirandaTen.lean
10d38437b26f336bb9d5271924102e884ddf9a150edc3afa7d9406669048c2e3  formal/Model.lean
4d66480ec55ced6f63a11dd6440413520ffd4f89a4740251eb6c60580cd9a955  formal/Moving.lean
803a2ce7c9d902d9ded20b1ca916180a960c1990e5723d6ac588b805b60a5120  formal/NSlope8.lean
7a2b4301c36c8fbc27c58ac55d477db549affec2bd4df2b386d5243bee23f259  formal/Near26.lean
581c047f3947f84edd60d0714b3c2f53302bda831f4dd6995a62a5cb18cf3300  formal/OrbitTen.lean
d9367d2cde52e4f916c2bfadc9a9658616e49a0b7ca4400459ad6aa33a2c7533  formal/PTrial.lean
f4dfba9e6b8fa1b66334192e10f242d90b28f7ef23c45e5430a5c94b9a7148b2  formal/Packed.lean
9a7fd5dcd6ce967013d9dda64eac9104475c4a08f5b06c71759e5f6d65e51139  formal/PackedExp.lean
84bf27ce4affdb0383e51358e0f056d61b8aa6d2baac7f7378df6a20349fcdce  formal/Packet.lean
de6ca21f59fb76db3fc239d6331a1e5771ce33396327cb9e7bd9c106a57e9766  formal/PacketTenA.lean
1ef462941434f78999641380bb7e4781eb4ed2953e193b01f8c72df440493fc1  formal/PacketTenB.lean
6cb3a40a0e6188c2c5440b7ecee431281d882c0ca23ec2500a557dd790e42076  formal/PacketTenC.lean
39e4664efee7123449f7141b55053aa22697828c48f33b0f69c706711e005ce6  formal/PacketTenD.lean
08965fc1a65c4822ddead229520243cd9439167e638599fb8f0d592224cc34ab  formal/PacketTenE.lean
d83908f31ac7f39f05c661f38f6688dbdba4c2608665aa491bbb1f38d5ab8099  formal/PacketTenF.lean
9441ac71671dcfae85345f60f4a03491c27f4de7c6c571fc4788e7d5a00d4062  formal/PacketTenG.lean
5ee21e1e9b6b141a5a0df8782e7170a030bd34a5dd5219a2301ed1b9b4e72d55  formal/PacketTenH.lean
f1b4f8e776c2ac2e76e3da1d384cbede29c637e8bfecbf1d7056fde2accf65ef  formal/PacketTenI.lean
7a018a2db311d11c2b595f0e991f22be9d2e6c85a9524b1352038833999993ac  formal/PacketTenJ.lean
27fd2e8319af7c3c5d8c210aeeb3ea2ad5aa7104e0f5a4854899bcd9c419ce8c  formal/PacketTenK.lean
9f6d3731167f07883be4b5398fc26bdec1267de774adc289e3b7d8a1ab8087ed  formal/PacketTenL.lean
1a0ac01f9a554e8026617f2ba0b19b34699fe6ec83cdacd39b9ab49195bd5bf6  formal/PacketTenM.lean
76e20560304856be37f86fa8a988d8bf2de08f9ccd2e8dce93452b3c2d2fe9db  formal/PacketTenN.lean
ebeb8288d20a938bd9a930d8df075e3db0a835426957f6a5336a4f9180302b0f  formal/PacketTenO.lean
552e53402122f25835ca47fb8226f7fc56373d3f839df87024917cc9c6c7914b  formal/PacketTenP.lean
f364261e50d90b236d7d1fe44c47ce3c73a2f2adc534f350cda4c635f577f4f4  formal/PassageEleven.lean
5dbcc8d11f5ffaa79159996fce38babdb38d74c1785ab87459f679ee64408ceb  formal/PastEleven.lean
e6ed6f87bb6cda9a4ebc83aed19184c2d4d71bfa91d762631a91f253acf2d097  formal/PeriodicTen.lean
c9cadf086fc9f9be0ac51d59138a9452106cf2b56502014e1fa5e61b54db941f  formal/Phase9.lean
16912ff9fd7704f00c463a1c1e3b9ea8c15c2f06b662e6bff9af152f5339267b  formal/PhaseEleven.lean
27df37fb31765ba4741334c0e3fb05407491fa8de2e26e184be89c7bfe3513bd  formal/Physical.lean
79e7711a18c604e9f54d47febd36b5649a9d368fed9b87a0d89908fb20b3e9dd  formal/PhysicalResultTwelve.lean
45c77cc28d6b0a82770bd00fa88019158a32bf8e7c5902e204e2c75ef2b8982b  formal/PhysicalTwelve.lean
81ad002b313b952f77aa2cc2a664bd0bec82c4a6a9cbccab0950fdd37daf1138  formal/Plan.lean
2bc016de283ffece88196d3e1ae81cde07b0a10e415fc4fa025fabb2aa028eb2  formal/Polys8.lean
05397d120ffab9796dc0ad86f4953a77d02e0fc54b96395c81353d80a6487af2  formal/PrefixTen.lean
02879be72ff877dad19ec5dc53ac7b9f9bfd3dc6abcdce386daa2995c7838e20  formal/Psi8.lean
1c2ddda884c2596191e61340b8e066c32d5ea26372226e7016357af7a6cfbc72  formal/Quantitative8.lean
5892dfe7f70e44378bf0fd926ca891588854a56326396e069625e5e546f596c8  formal/RateSound.lean
80427c7bdf3577861e892b70a26c9c0dcb666860299fa5c9051c64eb4e17f8cd  formal/RateTwelve.lean
5c05ece24660be05019805c8dbdb83242b95dce8fce1bd65bc1ead184bf2accf  formal/Raw8A.lean
7ebfb4199d615f4b624cf655829b1a0146024f9ce123b3f339ba1d86625091c7  formal/Raw8B.lean
e9cb5f2bb0cf6ad795fdfb446edeee4108001cb79074ce7467e9b94203b71dcb  formal/Raw8C.lean
582beb9f8d0cd4eaac34f5d53e47817f2a6967b32c09a0f395ce9e43cb560eac  formal/Raw8D.lean
f2ebe8bb48683815976715bdc3b884102afa508059ef001149a5cb03b6b27b2f  formal/Raw8E.lean
feb8b36df8f3510c4fd6f6a2492dddf22f1baa13bf9122ca7adb9f74eb742091  formal/Raw8F.lean
4483b3630e9c2c0cb201b40b56863a2bd2163d5c3c54bf0d21063fd3ab453a9d  formal/Raw8G.lean
40718b3ce6c98ce013a832576349289a4e9b56f148897bebf9e004dea52e6c90  formal/Raw8H.lean
e6147e1389149091caf23a53bf073cd965c01e79f06896e4ccb0362efe51df4d  formal/Raw8I.lean
34ac986248f5eac1b1b7a6bf246745ba2167d0dbd9823ab0c66219b1a228c8ab  formal/Raw8J.lean
bacba9de3c47590e8fa535f83c558f6d31ce6fba788aeb111e774c8893fc03d7  formal/Raw8K.lean
11183956921bcfaa7357c0e20a6910fb6b5225f773dda503b6b3eca99aad0ff4  formal/Raw8L.lean
4f9a46e9d810bf1cd249411e85f56057b6f348b1cce8683489e9c27c1d768170  formal/Raw8M.lean
2e3f71ca867a65a7c45f6130dabb0fc796cdfc3603af89947a02576b94a8c8ef  formal/Raw8N.lean
aeaf31b9430aaa10c9b677d3f19c421f8187b1a98f2a7579a32d3e0f07c6e862  formal/Raw8O.lean
33f07a7d38c3b5ddcc2cc4100da72e5d4dde04ad6f13d56769bca5b07c28ee6d  formal/Raw8P.lean
22aa07c3f09df64acd84c3865bbd779ede90ebcbc654123c4e4f936949617065  formal/RawX10A.lean
e227649089b68a76fbc69ca673d0214296839bfb39a63615f20730cdce896aba  formal/RawX10B.lean
79bbdfe664e36ca94ca0f53b67ec32a29b5755cffb7ad23f659fb13c70fb3e84  formal/RawX10C.lean
04c5550f3b20c007ccf039d8e4baae5394ca8639bc6b8923af903e7ed5d59c6e  formal/RawX10D.lean
5aef292423f6c49b2353e39704bbee62bb8ce1da7a4800a742c4fe61ba81ea65  formal/RawX10E.lean
e3e1fa92fa44d23c8f5143699c7ba7aa4aa40465752e0f6cc0442e177c4f0aa0  formal/RawX10F.lean
c514321946a021246220820fb5c9016ed208072d45d4e3007614d73dc03c30f1  formal/RawX10G.lean
8667c458a3a13153a1cc205999bea5bf6cf36e773f08d50e3c566d18a21838ba  formal/RawX10H.lean
e209c7a99e4d20370fc6802b9479209fd209a8a9fcbfc3741a4156cba6c45696  formal/RawX10I.lean
a342419f0b8c44ba9170adb4c5831d2fabf9abd17269f76178fa3592771a8fc6  formal/RawX10J.lean
741c28ac82d37ab5c3b160a77487340caa2c011a037fcef8ff542644c061b764  formal/RawX10K.lean
cd8319876e8e15ea18a998343b30526aa0153680289e8df4ac519b22b557c218  formal/RawX10L.lean
fc1a5cd54d9efec24c8d93c2f7ece4b2745a09451c0a197e2091444e86a3cd04  formal/RawX10M.lean
31e6ac1da930779f87e09c28d5173ce063753fca12a96ecf69c3378a0f7f32f8  formal/RawX10N.lean
ffd832845e1c72697fc733233d9591b8463849235fe3bc900f51ae464816c948  formal/RawX10O.lean
8a912451c180475fbcb811fd51b02f9eff254e28ac64b038c7eb37f3502744b1  formal/RawX10P.lean
fc834c8b7278cacf18e332d5c4061a3259d29fceecd9f9145ccd75e751d1be19  formal/RawX11A.lean
a5637f956955d87d7b0c634fa9a723e37109e59337fb595644a5660aec663d71  formal/RawX11B.lean
cced22796587386e2d5c4781fb9e76924cfe5bb7cf0bc4ccd989d58096403de2  formal/RawX11C.lean
c542f9eafc7d36b75e4f066165bc4e88f4eb5e1516a2e83e0fb3e5023d160f0f  formal/RawX11D.lean
346ae4f3db923992d121a97589f4d076442995e017033b0291ee714c471133af  formal/RawX11E.lean
d06edc99ca21695aa0704d53f829068e9c83bece79c34b1a47bc27f5673055d1  formal/RawX11F.lean
a686ca36a4e296ecccd652fbf6600857e3e2a078cf29e47cd0b5f6fda75de720  formal/RawX11G.lean
12a67ca9b4b9b6d6c483d67eabb78b0d371ecaf30768e7a110db338582576ef7  formal/RawX11H.lean
f79358a347c4d3bbd914a45f0a1344d6c5fe1c2abc28e8664f7031ea215a13f0  formal/RawX11I.lean
be4a62529c73675826f6d0102be4876264faa8cad736101a364a0a5413ad4cf2  formal/RawX11J.lean
2c2532f76dabca3c682cc937bbf3d3839c02c02f6733617e078d83b65afc5b2b  formal/RawX11K.lean
68c1ccb9a119d929e27d0870802a467d5ca378e9a96d57e6f8e2b4aa6c3342a7  formal/RawX11L.lean
63a6b5c9e06a61870a85148e248badf79f49507763a8cbac00ec733aa634aca7  formal/RawX11M.lean
b2e52dcabbf7dd9c113388595d5d97f1b68b8b99b29e1b28f76e05d713371591  formal/RawX11N.lean
600a9d69230d922d41b93c398f0c77dda744b2e760d727b376cd2c78e07e2085  formal/RawX11O.lean
d3747b90925fc3228bc94899e5420cd635c191f388000f1b5944259cb7873546  formal/RawX11P.lean
ff8b15277a6584fea29626ebe1008c70cdc30705331e3acee5cb0989cae726c3  formal/RawX12A.lean
f70de3730857d783297a9f5dd124a78ddf5390a7f202f8253a940bfc16804c56  formal/RawX12B.lean
86e4acf450659b7e7533b89a966f270b7b1456d574162b93d9c8d49bdba5174d  formal/RawX12C.lean
dfe28be8ad1f4d1aa4328d8bb50fcafcf0649e1eaea09943160097b5711c93ab  formal/RawX12D.lean
fa69eb0712f825b92c9570d55d2ed929c8fe02616b30bea2ab35c8280fd28dbe  formal/RawX12E.lean
451a6f723b5100be1662ac7af92478655415061d80356af97da38e396e32c481  formal/RawX12F.lean
a01e12a36a8b217a6e16c6788ef6fe8c10ea26e9ea8fbe3b7fc85887761e829a  formal/RawX12G.lean
5a012ed6ce5f620c770a322b90c708ab6502c823848842af4ada14a96e61c508  formal/RawX12H.lean
66f5f8858b5eacfa7f9c86a6a1b4acea29837f3b24a5801625cc7bca1f96b7d9  formal/RawX12I.lean
d00e690e92f7d8ee77d806462495a91376cc57ecc1f7c568f79600b22ae61df5  formal/RawX12J.lean
8293d31d4c6315479e58ab81570a03b74fff9c7b9a9af66a293b103232389910  formal/RawX12K.lean
f8f5adc503cb1eeb3f8814d7a81e0e75b0bd8573fa090c374d8cf4c1bc9206af  formal/RawX12L.lean
720f490654124de439c65290d07dbcff0104af9acc6363bc78a4d423ffbe11cf  formal/RawX12M.lean
b81ef09fce16ac06200069d04edc92fcc5282b8b46b6f76fc60c704cde975a8e  formal/RawX12N.lean
197dea1e93244b90512212afa3b7fae138ed60ff12b5af7fa381a24bb015f2f4  formal/RawX12O.lean
6cac3178d32c8624e57ea10e688bc85fc598ee20c28576dc546dfc9968140c44  formal/RawX12P.lean
aa92b0470deb007a8e9c040969db3b499ee3c7e17f4fde19e0e569564a166177  formal/RawX13A.lean
b694fe261c97e18aad9f50de9f4563fa9271badf99034ea59adefbe6838a81f0  formal/RawX13B.lean
fd95b6d87c4c16a49f86ac25e78e2afc9ee8ca016ce17e0ea11f5d1644ed85d5  formal/RawX13C.lean
3ab419615bf4be0484d7f26d631ecb36f86592342340fdaff152069dd067fc00  formal/RawX13D.lean
fef6116da6175c6bfddcca8ccdb7956068fe4c7e97fc57adad1d52cc7b90cd90  formal/RawX13E.lean
fdf6295976b7132b56455aec0ff03354412d9dd8fda9546bc79db4e47d89ca76  formal/RawX13F.lean
1ab9ff61f310bbff0258c3ec99aa9d0bc6915882d46189fa7b2e5a63c8f639e0  formal/RawX13G.lean
999da13e9cacaaef057094b67d5f845a354adb18d10584c6bc37a3bd9c4c22bd  formal/RawX13H.lean
5e35b2a6cdeed0f1d1be0106ad8fa87de32bc297de815fdcbdf0d5d8081c078b  formal/RawX13I.lean
f1be66b62ba0983ab836f6fa7ceccd0338fc69468c62178e92f4a1902013032a  formal/RawX13J.lean
bf6f4658a8beef785691c17e22a8d9fc70ac3c6ff6e42158dd6db2310602c417  formal/RawX13K.lean
b2d442c5051b94aa9c93a0f950d85b2fb70acd14d2d96cb9442260b22c15e53a  formal/RawX13L.lean
5b297bcb1931745effc97d7629c363322ef06311555634e8f01a52d41533223a  formal/RawX13M.lean
01fac7d1c6e319247afe335fa88c39df51a7dcf0ba2b8a68959d875a2f1dfdaf  formal/RawX13N.lean
10b0f0c77aef536e61b910f0826ee90b1bd30c8510b6a236d425b16c82d8ff7f  formal/RawX13O.lean
f6faf05f832529d9147590668af54c6643f32b29c8ae65cf2cfdd7ae3afc5591  formal/RawX13P.lean
48896c88bb88a7c6dc76bbdddc40e6e4218ed4c5f9544ca6a83583249775de02  formal/RawX14A.lean
3e4bdf1ae542dea682093442a5abeacc3587557af25224da3500fdee610d8288  formal/RawX14B.lean
d50e8fca9b3e69295b8e81a296d1c2fdebc000d2478ab078a5b25a41c4d5ac12  formal/RawX14C.lean
8ba275df51ac99077677f9f3355ee6cf4f41c4fadd7c46b62fff69f8a45cf5ca  formal/RawX14D.lean
536f74a63bcb7fd8156c3ea38496a98fc0e90446e379d86167dfa555077973c1  formal/RawX14E.lean
efc98bd1804e56d32b9cd9c9f9fa94b7212ae00b10bcd1df33525e121c5af603  formal/RawX14F.lean
cd307e1a624d0e937ffd002fcd3459d008dfd4fb610307738fae155bc287631a  formal/RawX14G.lean
425a2b0f08ec70c3b49e689acb168af48a951807cabab24d9ba3b900c5f85a22  formal/RawX14H.lean
4c6445f6a5b17f8538274cc9b327c5d64ca778fd200069b62c505139694094b1  formal/RawX14I.lean
4242a3cfe968fe9187b44f35a5bf1f8c25008f45a88eaf14be64e0af932c7dda  formal/RawX14J.lean
dc56773bc9c33b05ae1e075c920f4e38c17de318a833f9b58511747849eb8cea  formal/RawX14K.lean
e07de80e71bb66c1b9dbabc6ec0a01d91011924d5630cfa9f9f821f81b5798dc  formal/RawX14L.lean
afe6f841058eb10d393ace756cc259d7c70be49691873e44c3c7ed38c0b10ea0  formal/RawX14M.lean
857e35c9badc8f48b2c77cb7b2b7d08e3c8de26b322ebc1611190620a92d7250  formal/RawX14N.lean
5a2d648b7905f788de8fd1ca3a069fcd281f83594b0425e973692dca5e707c96  formal/RawX14O.lean
b958b4931783b410ad4aeab0d0b9ab641459763974d8222ec9d71b99449a41af  formal/RawX14P.lean
d01cadec81ac1457f16ed90d1ea75b7f6e9d8d2e1f247075d62cd5edcae039b9  formal/RawX15A.lean
e1389d0f2ca182ad84ed06129330cdf29db51c5c355b1de28710d5fdacb2dfdc  formal/RawX15B.lean
b16a5889624cbee8392c74fddbf268f70e5d744249bc1cd78bd200af691406c1  formal/RawX15C.lean
ee8b1727e0cadab71d2f455146baf015f5db6c45070cd81ed625caa070f69a18  formal/RawX15D.lean
ffe8140bb2a464279ac00f187c11bef0909c17a381cbc596ae326e9e848a2b0a  formal/RawX15E.lean
84112322252d824281171c332b338b911e748240d0b2220b2bfc1f3c951034d0  formal/RawX15F.lean
465e89f6c1939ec2fd6b50e4d1ce4c1e085420bd4f30e7d7b67041ef97d68015  formal/RawX15G.lean
8d136bbc9fd0b9ea7105fb44296e08960cd77e8b11ac3e449722db34093091a4  formal/RawX15H.lean
24c3245979543d32cb9387a68bd3e22f5de9bc1436882e0fe0bb63b7d4da0a2d  formal/RawX15I.lean
0459fed46ba4a7f66a21095cc8a62588b9c6f3d38b005340cbed1614e6ddc86b  formal/RawX15J.lean
88200e167cb61d1e4bc6ab55e9abff44e86fcbdcb4708e1babf4cff617770c1b  formal/RawX15K.lean
69ccc8ada0ababd584e83d673c804d7d4ad06dc6c91ce2ae028e592e7d33cc4d  formal/RawX15L.lean
9a5fe5d9f9bff35d8d4b00b48b8bb34b4060084613429dcd5d9b23e4b735cd07  formal/RawX15M.lean
3f4cc2f0d611ca137fc30e51c3bc2d1da9da5f0d458cf4395fecd70f584b826a  formal/RawX15N.lean
e0fd86b8794aec05de0e6430fa8f38ea6d0b38e183bcfde478b3d7db19f660ae  formal/RawX15O.lean
daeb5391c4c4fa1f4d2af07f341bf527f418f94ab2b92144e374bafc1f1347a1  formal/RawX15P.lean
b7a2a1da13b3e7b94545771891b576d9ea9c7ef273467fcfdc36f0c89e631a7d  formal/RawX16A.lean
4267153ad234217a4eb876b17e09e0af11e399c4d4c26def33731fd08926f0e9  formal/RawX16B.lean
d3cd7fad28b4209a7fe9641db8b827f930509bace5933c17bd28a2833eb536c2  formal/RawX16C.lean
5ff37b285dfc084a5f785bd373241005d5a1ae61c43b23a0d5e5b21956dab58a  formal/RawX16D.lean
e9c4edfd541eea24dfb891cf51dd86bc1f94902219a62cc915d3018f47e13e0b  formal/RawX16E.lean
5156b22bba364dc9e0322cedd1010ab0bfdb42f1f25d045743b70290258b0539  formal/RawX16F.lean
304827b8413290d645edc43ab04600792caefe5a6b2cd4228abce1220edaf60c  formal/RawX16G.lean
bf90ff7190bfe2c9674e70930bfd273c13dc42193fd1af8df667f53760712456  formal/RawX16H.lean
11005abaf28288a72e417a727690e5bba3dfdf98b3924b349c7ff9a0f90c8727  formal/RawX16I.lean
47df333ba6d6f23b78534ae4f89b69e87a9c646c2a41e5190f479cc6be26ffef  formal/RawX16J.lean
0e37f737cde8ad1a1fe5df7547a4ebfad8afbc6dcf103f66c5de34b7f6726bfb  formal/RawX16K.lean
4ec1a498896f21d01f9e82f5f446f718d3fd3693de164240bc0a6e83d3aed6b4  formal/RawX16L.lean
9f453f0aaab9354fc987b390485c2a01d9aecf79ba5ed9b6bef16c6fc0a70cdf  formal/RawX16M.lean
b84d01f2b4983abf1531dc13d8800d1049629675ae6e5ab960c8ba3f8680ac6e  formal/RawX16N.lean
936f656b46b273dc8d75570bcbf3a79af772d2b7427d6449354c8f428854f3fb  formal/RawX16O.lean
e0e8274e7f577010f129cb5fd9197cb046dcdb81f239b96dbe8a510dad120b5c  formal/RawX16P.lean
123174e855699b71d86fd102693d9094a6e8d71c4391f3abfb1d5b5b6c5d0e9e  formal/RawX17A.lean
1b4f77ccd4e3ca553d0d38ecb8639e51d69140b9a9669b66faf857613f24c0fa  formal/RawX17B.lean
11c290e8883247b520ba94a11026d77c87e9cf12bad02011659a781aeb48db8a  formal/RawX17C.lean
019820d49886cd12899a482f93298b55120fa3abfb92493729c3180ee2b2ca81  formal/RawX17D.lean
92f2f8382275326418979ff6f1919f0794679675abcfffa0fb760873c94c2986  formal/RawX17E.lean
8a7667c0cd17cccb3f952d14aecfc14a9733e682b358558ba37e0a68a40aba2e  formal/RawX17F.lean
8905a45a697be508df59f4e9e98265552f3c85f45590ec9bfc704e8fae17e09c  formal/RawX17G.lean
11be849aaf3be2841212dd179ff0818cd0339c5c6741fe00cbc5ef1a04f4aae3  formal/RawX17H.lean
89ae521b009ce0233035660782b63c403949e0bb01e27d20b9a4f9b7b67b9531  formal/RawX17I.lean
fc630b26de1341fcd9583fa3e51cabcaf23d36af82afd194a9c30de04b458392  formal/RawX17J.lean
1236393759eaa916e4b4eca154b89c422217e965d531cae83f8234f63d8a9f36  formal/RawX17K.lean
b65e562bbabc064207b3387d18a2483cb9c15a1e504752b4183069534f5119c9  formal/RawX17L.lean
3b2d3c1703497762e4fd0f19924936eb48b748917e74e169b524bab1dd9df9e5  formal/RawX17M.lean
3dd3abad7b7a08e16f9221c4afbab7dc7e52ea1114da5108fcd3f436d95df4f4  formal/RawX17N.lean
6cc6165771ecd1224acde81d23b29d2d28a402eb78b1815b8760e4bcae997df3  formal/RawX17O.lean
27ae719ee7012dacf28e2e2968b91ef3ccd8a65c889ab46f8b7d67d5232f622d  formal/RawX17P.lean
2271d9165e2192d01a522c1dfe807e1f36ecbe69d67149640b59eedc637b83f6  formal/RawX18A.lean
88a7e757728ca88385c8e085009b9b7a39ae8b1f468b8e002b53d3afb14697a9  formal/RawX18B.lean
973efade91536f4184ed3f1452971e386554c79214835d5daf4d4d0236cfea93  formal/RawX18C.lean
74edb3858bb17cf4876d962617512b4bb25151e466c23087a563bce5fe1b0110  formal/RawX18D.lean
fe88cae90e74ff9a2dd1e58528b11f105383c54345f74bb6472e83f3a0c06b5c  formal/RawX18E.lean
cd993564f649bb0c6bbaef3f9b2470efb5eff1f87e55043783e21cca1b9e5711  formal/RawX18F.lean
f9811b8ac94c6c725208767db39297d6750eb7442c69bd7e509ea6f1146a7a09  formal/RawX18G.lean
e9183aa813d01e99ecdae23d42df41eaff675d0d59784e6ee018e2811e6db5d0  formal/RawX18H.lean
f5f3bbf744f66e827c1967333215717201c82b00ddd11b405015393dd31f2008  formal/RawX18I.lean
e3928d355144c7c085a2640c36d4afb0bf72b3c97897a86b2229c2693bf57fe8  formal/RawX18J.lean
f80ec927c829f0be395f6c6088c872b8600b77dd3132b4d5984c51c2923b4007  formal/RawX18K.lean
2e77b6048fcd82d69f3ae0f356a93e6c88fe7ee7503263ca3c760cba5552fcd7  formal/RawX18L.lean
39e58ba4d6da8d286aaee7a7fd5ff89651d794e220285885360dce2d42a39002  formal/RawX18M.lean
ddf14ab736794003fbd1bf1501a08a1494abe9fc4faf98433f457bec37b6dacf  formal/RawX18N.lean
077695ab53bc4bd764f4f17f18aea937435b2a425f0ecd690e4d215b2aa14610  formal/RawX18O.lean
6fab2591f5ca4ec70c4d1ebbaecc34e387dac6cccf08034c44e0d720b70114cb  formal/RawX18P.lean
4487dd74b2291d23bd02e5c246c6567ebb7b4d9817f17f6356a95d95b0a32b8f  formal/RawX19A.lean
42b4ec65f0cc87ed9ecfca5d7541cbce822d365556068f04c1e140ee32b0dc58  formal/RawX19B.lean
acd79426e28401bdb03e28a4522dd4bb81c9e631c214efdaac10c666357dc8cb  formal/RawX19C.lean
79b20882937f08f9eff692090f6ed7161562fe43033596d6c3e4e72a3e972c68  formal/RawX19D.lean
d975c4f8c7e4102829201f5b586b9b19e396f0d80d678571f802c1d6f868c735  formal/RawX19E.lean
8f72c790bb2b1616c54d8cea959a2e5eae50506913e431966789926ce3340dec  formal/RawX19F.lean
ea11f664b0c9d157b28e4fee43ee7f3ec89af27f6c46d9cb06d0f148c5ea25aa  formal/RawX19G.lean
b0565775f14b5a5f863654b73b1eeb23a3bd9e62061980cfc93e153ce76d01c4  formal/RawX19H.lean
93db4d18fce7e20c159dfbca8911a627595034b4cc27caf046fdcc023020d104  formal/RawX19I.lean
8227df26ac0f5ff06a4538f1835322af669454f4dc74acaa148455480a111cd7  formal/RawX19J.lean
3cf4d4268932f0255987a877cd5a948c261ea5ca2f91baf6da3a0fe7dfbab21b  formal/RawX19K.lean
16ba34a9da31dab63abe60455aea8fd1034a7888b5e6fcb97250099a7a0e3287  formal/RawX19L.lean
c26a76c35f6b74f558780ee1ae248027afe5f3c21a4c4e5c01838bc2c1616c71  formal/RawX19M.lean
6fecca922995c8cf1630a88f43ca9f594e0b3ae2f2deda3ff0ecc51eac21de60  formal/RawX19N.lean
121264dfebba4ab1f5823cbb4b1e4f4d1a2820b4f3eac592086e9d9d6cb70b8f  formal/RawX19O.lean
726b0838b2da05e4291047bd410ecff754f099a710ef96187f95b246ad94b5f5  formal/RawX19P.lean
b1d2699b036bd5cfc2fe25672bb8abe9a7a355a28aa10bb58ca6422c1a9b3a3a  formal/RawX3A.lean
b49190a083c7eef07ca0d89e54fba81285ead80d39a192c3bc802ff35b86154c  formal/RawX3B.lean
d5b4c1b176482e99148c498c21e6143a106db3e733d98d285f88c6a22940a143  formal/RawX3C.lean
bd331bf0c7e7c10e98544214ebd316f5122d3dfdbc86961445a7cba9b45df582  formal/RawX3D.lean
e4f458ef152b065edd6d8b2e92250f6eb3a2d09975498aab05e98c85e619d61b  formal/RawX3E.lean
26b47cbbb944ed54c211a62d4bd50522e5f69817290666043a40b28934103831  formal/RawX3F.lean
c5a49d89dfadd61cac496e2830e5f34eac1c55506a179aef5ac801441b8bbd23  formal/RawX3G.lean
8bcc9186804c05180009c422d232436903f127036c211cc83897daba5620984b  formal/RawX3H.lean
0340f45ef80198d5ad2d3f5b13c3bc3315c051bae5d563417127b9b22d312636  formal/RawX3I.lean
06b1489788dc3654107963da6909698cfe9c8df504029e64b1c73a3bf749f4d2  formal/RawX3J.lean
0bbec08f0d903eba0701d752118ac9cf0c1e929ecd0ede7687ab54382d9f75a5  formal/RawX3K.lean
a6c3f23d83d2e9b4008ac39e2638f3c28f39687d25e3f36319988910994f1cc3  formal/RawX3L.lean
b493656b5f957c10f3a3888e35c4ae32d0b182f602946601ba19baff45901f22  formal/RawX3M.lean
0851c6cea1fa70f1d576545bc1c4c7ec1217387a839417a0386289fd666f773e  formal/RawX3N.lean
62bfaf2d01372b7a1e55c09c24ffecbbe9bf226d01431795588a94b51351907a  formal/RawX3O.lean
5d00745282f637694cace451b0eaae116ad229160efff37f0c8d8614a7fcb816  formal/RawX3P.lean
3597fd79d81a6c619af7dd3a3a20ecf4fbd2f75337574125801294f9ec3684d5  formal/RawX4A.lean
28ce9ae354bdb1d3152df482ff8a7a9ec2da4b7e3226c9cb6715a07df915ff4c  formal/RawX4B.lean
b5f719cbda07ef4b2ca71e6e18748348ed414e8357f1ce324f1ef577a4d740aa  formal/RawX4C.lean
4e3b85ea129528b3aedd4c33b86074553436e1008c2e03b14cc62d3bfc325548  formal/RawX4D.lean
3b0918485f64ce1a7827bc583b28057f1f45e38da524441a5bdf310683fa8c9b  formal/RawX4E.lean
7a86b1037343bc02f3df7b61a949667ecf4485bcfbb8245757ba87bbb6680dd3  formal/RawX4F.lean
a3b1fc9ad77be19ee601b2b0d8c5a607bd38893caa6f424b3901863a37a4ac75  formal/RawX4G.lean
8e9e29ca614d4484e9cdd682829f9d6ec3a937f63883754cd3b1b30e1a8f64e1  formal/RawX4H.lean
3192137ad7e450b45e8c379009480778715a99ba1dde44fccc4ddcdad3fc84ae  formal/RawX4I.lean
4a252c1576e2670d54c4dfb72119321e2e9db919122762b8d18d3ed3553eb7ee  formal/RawX4J.lean
c699231fc6ccd54e6497a74b8045ccdc455a1a8ae470d60fc3175eb350073fca  formal/RawX4K.lean
3ac00c592f6b68ea5951ec309c561f4ecf995f9ceb1a25278ffce425908705fc  formal/RawX4L.lean
f7f000290b6fdb4525d3b5bbd19a55866bd5883382da907dd35b9fb3e83f6f5c  formal/RawX4M.lean
d386bf17c41a2f174d8ec1b970952bdca6ba6e4afb5f58037c677e8df8c9ae8b  formal/RawX4N.lean
86d066ddffab7f54207705062697da96527349dd85983e0f227402bccf1d369b  formal/RawX4O.lean
825f300798bac4b6d8278f5717edf02d206000e8e5bd5b8ec2a36742ffab4dd3  formal/RawX4P.lean
8e040e1ca235829b7311c936fdc7552c626115c88f9139657ee9a1fe57f77560  formal/RawX5A.lean
8aa387f77939a4bf5ded209bd4aff31873fc200301937988ccb21cffd85cbfe3  formal/RawX5B.lean
bdb13e1555c0ae06d7e33ad8e0ef628fdb3150291ed95476a4055aa3b3c96bdf  formal/RawX5C.lean
241e5dfc0567ab2484427a2f5bf8279807dbd48e48baf6e8611faf635e8ae3c9  formal/RawX5D.lean
9b3ce4d79ed465b0515176da03b8c8329efc53a18cf38494e56a3c87b29eea28  formal/RawX5E.lean
e650fc11e68dad14ead6a760a5b5dfbe16cb1e813c25e0e14a45887fa2d509fe  formal/RawX5F.lean
a6c55219228cf31151ad57e36a698101304688c43cafd369bcda959749d6c424  formal/RawX5G.lean
5f3699c7acc07e79e35ee51e701c2eb8de409d83c7824aaa3d861cb27a103fd8  formal/RawX5H.lean
801817738c135bcaa837e9676664f3f3cda863135c7b1f93b3c4cc9c8f370fa0  formal/RawX5I.lean
36db2414f5cb56c7bfde385d91bd6273e2e1563a85abc29da238f38270089cbd  formal/RawX5J.lean
03f8d8196489fbef8de3721d598d0829ee057c5e7803c6b084691bcd80e474d4  formal/RawX5K.lean
23fe10a2ffea428ad592f01ed19f40b8f0a7ab5dc85516bddbe070e06e67c1b9  formal/RawX5L.lean
6aa38f1c9a561b6123ac2ff8374bb9bd96e42627a0913792d0aff4db2e4a75b6  formal/RawX5M.lean
d99339e47a7438c31ec4cde64158cde61bfc7ddbbaa8c5136226304f16738907  formal/RawX5N.lean
165b3fd8db3e0b046af07eececacecd5658bd444a92b5652744a755968de2666  formal/RawX5O.lean
2885d705abead25effc858b766664d45788893461f80367845a4bfa9e1d9e0fe  formal/RawX5P.lean
dade164622bcf7d3d6a84892c8c6abd47026b6cc474d1941f5836144e05720a6  formal/RawX6A.lean
80d77f1df33fa0b0184e06b084735913663a8766be24292d7026a614baefe977  formal/RawX6B.lean
47b59f5ef9c9a3493767d96705c7f1d451c47dcf60db7c91f8dc2d05c358391d  formal/RawX6C.lean
52a2ea72163d67b856873eed3b72aa1003f6d3667c3dcbe870e87c7b81024393  formal/RawX6D.lean
283e3cd3634d10e6808c13ece028421f553824f4965c55c82e060e542d64fd9e  formal/RawX6E.lean
7e7262b84218092db0d4496f53b6608bd75edfdf6cbd70dc2d33f97baa42434b  formal/RawX6F.lean
700f069fa4bdc94a83c143cfe345ae339a4d5cb0c8e71b4522e72223833b45b3  formal/RawX6G.lean
9a82c8fe619abd269b2c8e487a9c26173456096d53e568d8b0a4a48b560a1adb  formal/RawX6H.lean
e98a08b33cf534c620509394f14436a6922dc64c0a34e4f6bfa079e92043b263  formal/RawX6I.lean
44619679db33a8d5c73d7e43d00a3931a36f34f2443a4c9e513d1339fab6fd11  formal/RawX6J.lean
a9565458da9c3e3661f8163ba5b10284db542bdee009b9172887b295694b32bd  formal/RawX6K.lean
a4904874af4745837d7eb9c1396f37a69fb79e16b85f1b697364bf7c7b7c0dc1  formal/RawX6L.lean
9562bb95d75511248b1f7b2c7a8627fa5230c441234b09c7494ecb3732a117de  formal/RawX6M.lean
1bde4c150932402cfcc029cef6e2209286fffa9d19265c9b90cbb72abafe67fe  formal/RawX6N.lean
67ea10a36b0e660689e052c4e977c4c3001f8d33f94e3a20deaecc38bfbe7231  formal/RawX6O.lean
ddaf2417a903aa4afde31558a94d2a0dde919e9a7b5934794fb5d6e8d69302e9  formal/RawX6P.lean
f5a2447e3366f42bf132a421173409572745ff457b62cb59c4abe14f7db03d4e  formal/RawX7A.lean
21d72d493e2f8a66f275066b6274d1e26aa6d3eeaa7f057d77974eba88599ba7  formal/RawX7B.lean
6573bf585103579e84e2c4cc1f1ab5a8fd733aa415bf9415f1eb5f893dfba0b3  formal/RawX7C.lean
09cbff19b1f3305211f770d2e5612d0df2b207f45ecb7998ab883c12adf0d341  formal/RawX7D.lean
f65b742a8bfdefad2592e5966dfe4e29b730bbf0e3f3465ef918c04a01db86bd  formal/RawX7E.lean
1678c1f46f3344f600c161df23c380e5231ccae2c9f64854bc4b923737b0023a  formal/RawX7F.lean
580ff2702abdedc9ad93f7b1ff07be7337775d47cf968a933b6d8ff6e2dc56e8  formal/RawX7G.lean
bd5fdf8344d684a52b8d12d9f73f558f1d2edec0cecea14bbd26256d0b687859  formal/RawX7H.lean
f9e2387bce1d4685e856cc5b4e2f9c62226072927b0d01e9731f141c429c0d9a  formal/RawX7I.lean
e3291ea8f0ab2198e7b7540e06f0c175dc9ad3707810798ac66ff5194c51bfcd  formal/RawX7J.lean
5c29cd858edd7ea49e815925e0374673d11aaa1ddc68d9fdcab60765a0d15c32  formal/RawX7K.lean
f5fd36806e962809e91e9ffe9e8fc61b7ce78068a6a7ef64ace75b6c45e5de3d  formal/RawX7L.lean
30fca523c67ef579cf52bf7fe52d2e7b1d7605253fc46c69ff50758b0c9ddc83  formal/RawX7M.lean
6ec8d7196ebeb9b730c9adc42b8e00c34fd1cfd72d28911e2a9d06820cb8518b  formal/RawX7N.lean
3bf38534f6486fd0ef4fc1f184c284123204621200a1b7231a1727b4d4283783  formal/RawX7O.lean
fd6d6488047f2dae21ebed8efe2f74aa92b587536e669b4b776028852c13080e  formal/RawX7P.lean
45d2bf4dbbb43731e49777d3cb10a2dbab820e845501fc916a4bc6b7f2b8d17c  formal/RawX7Q.lean
9ce47c812f47af630a4280d26d6cf5aaee5400f86e68e613b15f118187e8519f  formal/RawX7R.lean
fcc49718d31e7761006129dde1f2fced22dab3f9a24cc0d39296ef8b3539fcff  formal/RawX7S.lean
75d6c8cc0299946835992317cad6cfba5553358aa77ebdbab0c743170e8ae7ac  formal/RawX8A.lean
5b7cd6f473f4c7b8ab5e97767193e98d125f874012f7ebabf77e4bcdff691c20  formal/RawX8B.lean
019ea89cfe45e9b0353155ab877c2e0879d0ffb495465d5458e2ddd3682eb52f  formal/RawX8C.lean
91fe8c442eb909c3c8111c89fc5f4d90c8a831b20210e157db3fade2c3c0c647  formal/RawX8D.lean
1d26294dbd9a72fd9e3608a4573fba2b6d313c5ebb780b2cedeba7c31c5acb1e  formal/RawX8E.lean
dd5f45bb63aeab6df08fea23b12a13bbd4f01ccc0b23b2514562ac468190f677  formal/RawX8F.lean
789c937ca2cf77eee2c78576fa3fc6c85ecf44ad98fd01a3437e27adb8dfae70  formal/RawX8G.lean
cce3d177fe5065acac95ae5864ea0f96b46f4064cbea6ba4a137a1f0624a2f28  formal/RawX8H.lean
b1e346d2cdfe49dfe7c4c02080edda843afc5a8915034ceb2f05ad7c2019ade7  formal/RawX8I.lean
188b6c6aaad8d57d0ef2022735f08929f129ef493c117591d3278cf17dd1b532  formal/RawX8J.lean
5c98615b1f3a8b9f77979b0731fdbb2a1f10193843a413d9d8fb601cf4c2c32e  formal/RawX8K.lean
d694d2010464932a5d79095dce12aff2d792f25848e809d029767499d356eb7b  formal/RawX8L.lean
717336eaebc4931e8bf14fb70d6fda712766f23c9bb7d99f8c46229ddd5f110d  formal/RawX8M.lean
c8e612662134cf9522eb9c1a38fa8811520d26163394d0a18b842e6d09d703a6  formal/RawX8N.lean
dc70d1295d758b396094d274c7192ebe2f4d2a5376fe1b8f3080f8b8b5724c82  formal/RawX8O.lean
c6fc28e93ab1c70daf9ab6c0275214f388df8c862ef60cb70e844aedfea9ef6e  formal/RawX8P.lean
3044fe2723efab0e3412c02b726915be516644daef1677be501490da8418f035  formal/RawX8Q.lean
1bbee253d3a78781e37f3e2e3e32e27ee47aecbe348474686c8940bd7d6ad036  formal/Reduction9.lean
80083965692cbce2dc7678bfcde9dc312fdb4faecc0f44e5af48fee1ff2f5557  formal/Reject8.lean
70a26d2e3aaa61548ea8ba341fe8e366acc10a1f45891b4d7181a4480a0430f1  formal/Residual.lean
ef0b7afcae0e11ef5cc18a763cb5165575b6b9f0ed6e5061dd7dff0eb77dd757  formal/Return26.lean
aab3a9bf4985d7c94e44c5eceb1a74e852009c22aabff6230ed0b0701c367abb  formal/Returns.lean
fe23191c68a528012410c7fda4313b1e478a029b2d80e44c5eb1c28eae018e7f  formal/Robust8.lean
e72871778cd7b80b6fcbd83874ceceb18019ee65590f9ed1865a1044de48c834  formal/RobustGraph9.lean
3d0e29fb176846c86cf4d5952c643bc6817eb083cf83e2f82757c1cb470639a5  formal/RoundEight.lean
751b20e53a67d43d0c95755c661a5cd6012196badf44dce84b37fa9f9c392ac5  formal/RoundEleven.lean
b6e22416133b8d18026a0576b2e9366526df0b119cdaafeea6fc3b1134bf6080  formal/RoundNine.lean
3abc5c8a61c8c95c6d54acdad6895cc44eddc64f1c26c61e4ea6ccf50f4c92b7  formal/RoundTen.lean
c4981f2b7d0f9128085893c8f429ecebc94c3da85a9119bcba52efab4309322a  formal/RoundTwelve.lean
25b5d29ddadfeb701873b6dbd214770bfe5308c865abc41f25d305a6aa14b9fe  formal/Route9.lean
e6999b8b37771c5baccb4194ae0023531760c402f1617b16cd30e28f9f659136  formal/RouteTen.lean
e71753e5a3f05c501eec9b7d403e83c47a2efb2ea4293d6830ac6b4586a4071a  formal/Rows.lean
dc76de32a8766989404107ba3962b53abc87b7658e5770f16f5b1c536630fe8f  formal/Rows10X.lean
7b391c42ea0e1998211c76f24336d83ebcdb3fe002a949648ce28994381a81c7  formal/Rows11X.lean
ddc2f9049ef48ad1d8f684f3bfafb12d53d09a785c3ad2bc13746eef2c93816a  formal/Rows12X.lean
8cf9f0cea4d6f758302f9e2d7442096e48125c8558b9861083c639bc7c3fa45f  formal/Rows13X.lean
dd7758f61ed5458680484ebd777553e7a6aada2e4c3bddb4f3cf399316587eca  formal/Rows14X.lean
10c88761cc4140e9416e0b74a4f767fb59d9b8f1dbce4d120b72ef1584742471  formal/Rows15X.lean
d9e4b3016474e89ba5474100172dddc24e599ca6366d925f35e47fbf1a21fd0d  formal/Rows16X.lean
15b73c9d6b615ac273654baf0fafb246fe621e92a96252d7b3b7c3a79575c9ca  formal/Rows17X.lean
8cc7f59233e07c30e4e468af8c008e3abec784ef24a0dc6201c2cb532bc7e2df  formal/Rows18X.lean
6144f584e77cd72278c3efe7a669a2928f6175c7ca731a99e4e15d62ee551d67  formal/Rows19X.lean
9a825348b911a8180dba44e066426ad9951d1f148ef95eeb22f767d3a497c48e  formal/Rows3X.lean
807cabf219b59a08e40df12028d9eb53f1399362e4817da060a50a3a6e3d4ee5  formal/Rows4X.lean
d4a2234372c0053a9facaa32303524323abd38b038cfc051189c85324c50c6bb  formal/Rows5X.lean
7fe5616455edbc824b1a3086b5ea8e9b7261f30bf505fe0af7ad06b7f60f57b5  formal/Rows6X.lean
9f3393a4c2c3924a2984c75b55087dca41c5cbbc219a8a0964bc7e844f615030  formal/Rows7X.lean
23e547f19ba295ca3d5f76b288bf5061b58f6d9c32782230348bfafe17c25fe7  formal/Rows8X.lean
fb4e372c5fbca57324bd06b86df7e63d02b903b4ed21b2c08e778ce79a4491aa  formal/RowsTen0.lean
7b5c76f92b761380cd2040ae7c27f71487aa985ad08ac54812c03b610df75031  formal/RowsTen1.lean
5ad2173601f64721a5e59f2d2f79d548ee79aba318a62053b29fbfe2d26689bb  formal/RowsTen2.lean
83a856fe4fdefd2c7107518d458a334e0cc22de680466a0d00ea3efc178ca780  formal/RowsTen20.lean
4d02ff25b1aa6023d4a1592e1f60f6077dd9fc1cc21cc27cc5022cf960d5a21f  formal/RowsTen21.lean
57e33bdd17e28379aafbd528bf0da60a1e76dd29e3c4a1617c0e57d7b828fcf0  formal/RowsTen22.lean
047420f0ae509602d8fef45c049cda9334a3ff861fe50b8ca435fb08af7f79f0  formal/RowsTen23.lean
0893e55ca8586ddb9a50f8d1c03be63e1f474df8f1110af50226e2262314c5a0  formal/RowsTen24.lean
aacf34809677e38b46676b1d7095a58450b2ed6fee7cd99eac1c12201880ab0b  formal/RowsTen25.lean
9afd138335e819976e72643f6525cf75183b6cf8bbdef140dc92405a169ca1ab  formal/Run9A.lean
17e35fb6fb2502c6d40a74970507a4d6e1412a4578618210ea0457f193b3af52  formal/Run9B.lean
00cace0ade693bd5929778c30fa2ffc526ca2104251a8e875bcb61813b90e100  formal/Run9C.lean
ba967ac74f5c2537a8bf638a762fd5ffce18b252fd946f581176f18a48cffc32  formal/Run9D.lean
08f77675d268ae16ce7ecb4dc80a435429fd21c5bd04a4824ae7e17e76e20925  formal/Run9E.lean
a7ca207a0182fc966ece16c49f7a47ec9c8a7e72d5f3ee899440917c9c8bea93  formal/Run9F.lean
396520afe9eea32e9dc74775a5488659e98df0eee8ad14e3c506c471fd8273d9  formal/Run9G.lean
ba95b3f2ed8ea7f289848311d4aa7aee118859b2d86292f8b27259a3b785eb36  formal/Run9H.lean
960232d0478aa6c15bc27b5c4f01785a07f6d2297974578f518eccc7d5b41e44  formal/Run9I.lean
1c668162b24817c5a1d112030b8661623dc6dc0654214a1c33fa8f941a1f35a2  formal/Run9J.lean
f6b3636928f577145841ab86bdd138c7ee8f9aa2557e3222511689f297d637aa  formal/Run9K.lean
f6a9014a4ec91e839077d8c66a955921e58c7c2d02487e4c4c3f96d6dd038613  formal/Run9L.lean
9306e83ab667cb14a7891591c1ce51bb67050d3923c6c1f793c3378e13134e26  formal/Run9M.lean
2aa2e8c7a50803bf4dd4252c7cd9ab65e839691c5f6b02510d10c350686cd18c  formal/Run9N.lean
db9981eab7b964b8d60cb6f8904c501ae04b5c049a0140eea45834c39e9e08d7  formal/Run9O.lean
42bafc987fb613a9015696ab367203827f40093463772d2e67d48b05850098ca  formal/Run9P.lean
41b7f90b2f65f32a9a9aaa4c59bdb7d47a6875c2f5242805b0c495d227849f5a  formal/RunTenA.lean
6645fcc6df11693eeeea87a92442480e8a1f92ab3d479691533d092a160013ba  formal/RunTenB.lean
2301258911dbbf25e72f8921bd9e02b60c30198433c0c1995ebb071c62144de8  formal/RunTenC.lean
b9d98be752bf0807923784911ae9a575d65593eb62c783623cee56ff7a340c15  formal/RunTenD.lean
6dd9a7fb226312f6928fd12f03ecf1fc01115341aeadc937883178904190e1e0  formal/RunTenE.lean
00297b66a776b584a1276866dabee2620e4479996b4249ffd615e58b1e0d7f85  formal/RunTenF.lean
1a3b844c3dbf05de4313ed491262d7e9720590548326907dcb16cfd7d72fcdf9  formal/RunTenG.lean
2d7197c8b0984aa0acf93e0e97918c845173d29f7cd0afb8fa27c63a5eaf833a  formal/RunTenH.lean
fd3209cc7a7405d803a2ae008d05546e5eac245fc31d42535c1f9231ed8a558c  formal/RunTenI.lean
1282e1f751e23deb46c135bdc8e9de9aa299cac75348e588751a69b531470cb9  formal/RunTenJ.lean
52ab9bcd6b596247210b584ec4ec6d729eb87f9b6c496370fbb706e3e5cf415d  formal/RunTenK.lean
9acdb660c05fabba3d26dde3f6e08e3476996b61c6de221933d72c86b4bc39ae  formal/RunTenL.lean
c969ae05f23388c524f9dc9377b6121afe2136ac7a4e6a825c7548427c06612e  formal/RunTenM.lean
b81bc4ace2be0a76a1f435882d57099bc767c2ad159bc66f095642fb05e598e2  formal/RunTenN.lean
f42817375d1148e66889c5243adc6ad9f7b9665c25afc40f1bd01fd0e01ca9e3  formal/RunTenO.lean
0b6b2682bc980d67d1abc0a0d612ade8d3a8bd17c8f82820624b060ec707a6d0  formal/RunTenP.lean
a96bc33a7aec80a5e3c1df4d60697e4485442eae800505c69dc19846947df8d8  formal/RunX10A.lean
ab56af024cc75311a43a7bd10e95a8ce2849fd1778a0409c21cee7cc334ee548  formal/RunX10B.lean
30088fa8cd969fcc9ef60d6f88b9465e5c21a8f1be72d6d28c3da5b5a454bd62  formal/RunX10C.lean
05e7b5a448dc370f82476b1d2945d8eefb560d82bda8444e1ec440ef353bc414  formal/RunX10D.lean
aee0d7aad764807b54c4b364feb7ad136986cf936c6f8de96c1b22f60f8d2998  formal/RunX10E.lean
001fa978ea536cc1763ec54b41639385d2aaa8ae0142b3a187e714fca050c004  formal/RunX10F.lean
571988b8b7d85fb85f97d424e8d013815278fd465448690f94fca44594eed3a7  formal/RunX10G.lean
c7a3bc32b369791ad6a791cfeec8cfcece85d8d059566761e73a85a9e686d887  formal/RunX10H.lean
1a3d85cce32d569401fee00745d156e2742588c0f5ca2536f11e908d56c9bc14  formal/RunX10I.lean
484b9bce55a9be593e18d0c1ed13eb0dcf46a0e6f4fa4e1fdf388f1711d6609a  formal/RunX10J.lean
296acdcbd4f2192f58625537942f24cda5955ca0be3dfe0d25eef98d8e09b1aa  formal/RunX10K.lean
894bdaa830728f500e7a05b274f0fe328d42afea9685b75f2aa6060c309d7ffd  formal/RunX10L.lean
087e3b2d14a6a73e44439782d2a7402473e5e87759eb9121a3060c3cd0408f30  formal/RunX10M.lean
abfc8e7bf987ad30868c60dc0f73da99f92f81ef2e65a006523326b7b5e5613c  formal/RunX10N.lean
f2db2bbb718340bec7406f1d980d3cdd66dbe03fa5a4b1cdd2c20773ee92d50b  formal/RunX10O.lean
8c12e274076c5c48f033026bc2409790aa56894443182f81f90bc7f5550762cf  formal/RunX10P.lean
afd820515e877b869d0800e026bc48a63aa5b144975e1f629749bed755494af8  formal/RunX11A.lean
8322ce52ba2caf1b5b66c691bcfda1a9ba8c4381a99dc04279a3fc6a3b015b1f  formal/RunX11B.lean
49754a78c1cff90c22dfa89aa5ce0e615d57cfb8b8a04654c48eb07894b2496a  formal/RunX11C.lean
8889c5ad87c049b74fc0c1d5d3c3c03280e74d2bd19628dc25ed9f1cbf325d61  formal/RunX11D.lean
07fbcad31a9095bbd5c76cf10e03e400c8be379b07596cbc0b037ef953b3e88d  formal/RunX11E.lean
a2fd811d403b7d04ab20b949157264e03929e3c40f4e1fa7696b6d2a708c5272  formal/RunX11F.lean
d1f634134955350e79169c64903622f997e845857eac546148e80ba037443512  formal/RunX11G.lean
d3aba86ff8661f4994e80b822f07ff80d05aa0adbfdf9baace5da4efe7764dd5  formal/RunX11H.lean
26e1738a2d966ae9b0827e68a66b29e44aba36e4530093379e5e47d3f1712626  formal/RunX11I.lean
b956c1560043cb54d6ea0a1468f0c0da6f9c7ca65fec810417ce300f1b0d82b5  formal/RunX11J.lean
2211a2b50cf94aa06c045c791e00143c4d65edc84407a932a6aae90a1b32633e  formal/RunX11K.lean
e9546f11daf055fb697ee21e51ab44080d0e59a63b38db3f0de851cead907d43  formal/RunX11L.lean
8204e587ef62aa0cf7c87c6ff9562917c5b70e2dc8a333021d30202f2d4d685a  formal/RunX11M.lean
c11a5fec55612abb87ddb9070b75a6ac46a817d88c39b165e9ea10bc2c91ac96  formal/RunX11N.lean
e66d2b4a83599b1c0ef525436957aa68cebac516ec15c704e2b6134ae1dd1249  formal/RunX11O.lean
18653142fb6d9cf1ffea7fc3c1450e75f5f3b04c8678c22925bbcba76d8e40f9  formal/RunX11P.lean
51f8a04091be3e567f9ae7062d174a09c7c8656e15be2214d08791096819b204  formal/RunX12A.lean
67428e8058dc1e22c349f8580c997fe53bde0afb1db64c1cc650a61bc5e361aa  formal/RunX12B.lean
dfdb1794dc23884ff420c70aa9c669b246443f51a88d0b52e794628954c92ff6  formal/RunX12C.lean
bb761facaf42404bc37719b27e4c342a2e5f27bc733115d20d2ecdeed58c3e58  formal/RunX12D.lean
4592fba0c52f1f6f6ed5ccd3087bbb8f8f8eb02d53cff3d7ad76cf14e0b333eb  formal/RunX12E.lean
5af8a9f7b628eed306fe1a82ee5d94e3ceb91d0e97ac0d25893bf26bbb72574b  formal/RunX12F.lean
ada83fee4756513091bfb4a035f2fcc68271ba25bbb0b8579df68f4e4e192cdf  formal/RunX12G.lean
5247bf0a98c37e766594e7b5b1442ebaac4894a09b437cfbb4875b9fb79bae99  formal/RunX12H.lean
392ebe7a999bb0d973d9112a42a563b933da7d53609465b8c1cbbaf5aebd0c5d  formal/RunX12I.lean
155370658fa9b1fbd3a6b2735d28d4071bbb8fe602864b911b5041745cbf7b76  formal/RunX12J.lean
f0e11d377b93dfaf807d9669bf27006c44d76ecc87246979d581ff7c18c82bcf  formal/RunX12K.lean
d30f9e3176001d4d946fb389d6d88ad17176202b64114f7e8f1d6a9d8c095499  formal/RunX12L.lean
04c44a46f2bc487bcab524dbe29e1233d6ceb4ba2d037ac8b55ff03964b3287c  formal/RunX12M.lean
a922e4b694f62f7bebc6a37cd31059041599a0621e9202a422400e6f2ed40d13  formal/RunX12N.lean
94126f8dba6a3b1cfac864afcc6c1ae5056c1104044dcab7935219903a13ea18  formal/RunX12O.lean
ede0717e5ba431c48d6476e9927f56e07b16cb1f4621e6bf2f5827fdf71f3d35  formal/RunX12P.lean
5e368fc9b177fd95ac8ef3af17ab7fcbeada513cbbe9d302c89468b546f4c5d0  formal/RunX13A.lean
6cd453a0836a945e91b9349586be9a71704f816608a22ed5833bbab6dc18ee7c  formal/RunX13B.lean
6b92d4b0099d3889e8c82292706fa228d371a22cd88b3e7a18c9078df8b05a2f  formal/RunX13C.lean
07846e349e415dda2ef747356f3676d3da838bb099a0cecfb9e220b926d02c0c  formal/RunX13D.lean
e4e5554db84292e4ccdcf223303f905e594398284e50f0c1e8d3f6fa2c9cde91  formal/RunX13E.lean
d76c9f9658e3fccff78e56b4fb4bd049b966ae1f7816a013584efea380bfc4d6  formal/RunX13F.lean
b6d7035713c24a691f6b0dfd02284b1b2200e3b02c17c0aa6fa970ac80fa8d86  formal/RunX13G.lean
f55c147138b0dc48159404a70fef9264d3d1d4f59a448c4fddfe896ed02beda3  formal/RunX13H.lean
d60714a605f0e2e30f0e8c0682ed5e275003644d32511e33786b66da989b412b  formal/RunX13I.lean
a3ae9f54e4e7ca225df3428f58c697a1421ffcba8ceab8932001451291d9be39  formal/RunX13J.lean
8163554e7f433f398b673ba01dfe8d79ae5700969130ac7b0331496d0a606d2a  formal/RunX13K.lean
84d0f71b487a505714d095887fb4fc651fd0fba98d98c07f61f89a83666237f3  formal/RunX13L.lean
f4994295896d395c3c2e5be7f20edadb11c4a97d1a1104acc114af57e3076878  formal/RunX13M.lean
e1c2b72d7b7803e2506594156f712821bf451cd05dcda6c1a4de62b8d4911874  formal/RunX13N.lean
0884987edb991c1ee47075ecbb33999926e30c4d4b3d746d9bcb2afcefc69390  formal/RunX13O.lean
91f2ec6be3578e69d72c21ec5ef7325637f6985fff46f2bd44ed21d87751d6cc  formal/RunX13P.lean
0108bd91628d68d6f5a861b28bbee25a4a441d610e27a45d5e5a24e6eed33e43  formal/RunX14A.lean
b6ec67b390fcd5115775805957db2bd711eabaf3ad8489f2a71d6351f2700781  formal/RunX14B.lean
c70862c93644c4e343510e8d037f9c0e4d8e645382c80d8b59ebe8c5cee01a31  formal/RunX14C.lean
f75b7c90f79ee3310a5ea69e7b11914aaafa41e2272f8fa2fc314df0c233b186  formal/RunX14D.lean
e075ba3a27edea4bd6ca6f5f5b9f82b129a6862304db7e1b4b964b84b5ac40d5  formal/RunX14E.lean
e17935c169f9ca636a3c4504c30dc96386da4f442c2bc21d6e27a51917a284d8  formal/RunX14F.lean
79dc790b6527ae6a873a43372b9232ad5a495be6c7809c7b8502c3b8f01f4ed1  formal/RunX14G.lean
bda18860db0dcba90272b03a1a15275256b308a980ede9853924ef3fe8eba68a  formal/RunX14H.lean
e8fb1630fb621ca8a5c2cea72c1a451ce9dc2d9b3be48f1760420cd050a85db4  formal/RunX14I.lean
83808b2d4cb2e0102dbb2e03939f4d09c54c9851255d1d1388f7982e75f3961f  formal/RunX14J.lean
23cc5a6c64d1dc2cdb97c6f910c6befc1e698651bde707ca0c480de2b89c3e7a  formal/RunX14K.lean
3d7837c2b465ee433a5559f8a5f0ca2d1ebfa681ccb19b4a1353a0e280a4d76b  formal/RunX14L.lean
d2c67bc7400decebe0bb4b24b43bc6dbfbfdf94542ee9eb0e1b68ab1a242c5d5  formal/RunX14M.lean
f657c8d5195dc7878437f44367e4b792c57f0db10d6d7c9510fee1f23afca37d  formal/RunX14N.lean
76cdbe9e80a2983fa29cbd3f615dbefd2a7b1c47ba91ba65c5943bb4031f2ec4  formal/RunX14O.lean
8b9e50528d88f81236eeea9145fc2eeaa061898f83401bec56b175f4f77ed53c  formal/RunX14P.lean
c0fa6e7684c97cfb9827b419ab215f949bfd65bfc150f48e03bca9ea756e269d  formal/RunX15A.lean
23549de24bb695a8a9e704eae5e104585742be8b696882e47c5a6a82233fe6a5  formal/RunX15B.lean
c345f0fd4f2d1906e79cbe7d81e0b93f2c1ae0fc2d6f82202f8fd800cde4215f  formal/RunX15C.lean
5fbcc2d26da925b24ba687b74518cba47c085e71b12d832ef21f164e3f5d33df  formal/RunX15D.lean
377313ee64e54f5752c5209ae860bf1ae7930a8b462955bda9b932b445a8c82e  formal/RunX15E.lean
33f0cbb5b536a0798214d143a68a0707dc9657462374aeade3a74ead419364b6  formal/RunX15F.lean
a4b571cb079074b7e0fe37c79e1ef2b4aaef1fd71df478e16bed1981454ba07b  formal/RunX15G.lean
5bd237807c7820035bc88c38bd4564243729b6138107684506f93f3ed8633db4  formal/RunX15H.lean
289d1bedc103dd0ce31af6c0025430d06741772c06a5c6c68f1ce60dd32897e4  formal/RunX15I.lean
34a0a7f0fed25c57298555811cc84078970a67731f0f84d00bd1040893ce5492  formal/RunX15J.lean
cee0be9a90f40538fa6d73083e578b462999992c9527810c1e642ac32f3eba82  formal/RunX15K.lean
729c16f02b6aad2d77e1f2e5d81a5ad969f19eb906216b3c6a2e0f851869a92c  formal/RunX15L.lean
c80eab640ab2be3830f3bee927113513d1349526be48bef998f89d33d43dee05  formal/RunX15M.lean
026a6e4bf9172088d3bc5e0dc1b7022985a2dc7d2c7bcc56375de97d95d6299a  formal/RunX15N.lean
e50f439abb8e54b59c03e43ed655a03f357819cc806d5b8595fd1f1ce1f0ca5d  formal/RunX15O.lean
36ccec47636a65c7b1b6ddc6200ab9085522ecadb9aca5b819c6753cd409414e  formal/RunX15P.lean
be923db347171b563284f39888b26233c463e49b7a3f8694f61ab47b3a8b4447  formal/RunX16A.lean
1f33e8fb4e017ff0b6c93d36967372b95d470a05783c2bd95623779e2eee2c4f  formal/RunX16B.lean
5daf2824b2c92c03445bceaa9128da83e0d28a68715ab96a7751f9af8f9111ee  formal/RunX16C.lean
c32580eec84cbd676dd0ab118f6b59f916a5ea9c559703746136b5d19d3acc83  formal/RunX16D.lean
7f5bd4778f5ac38b3b6047ec7b5a0aac5b5d2eecf2dfe6670533fbc25c3aa2d6  formal/RunX16E.lean
5639cab5015ed19964923ff61f753ea0abb291bc595a077c83edd39f7a349043  formal/RunX16F.lean
c6504a995dfd3fb536ce8c48b91b8d85db9b99ab4837912c0f20c888a1f09da3  formal/RunX16G.lean
f99cc34a20f7e936bf92ed85c5219ac8de1752a2ceed16a189a55041ed6aeb3f  formal/RunX16H.lean
1bbef5a5a8e1c39548f26c2052eecd9734f0d7642f27c2b4fa102876cb4d5fe2  formal/RunX16I.lean
000cb6d3fa142a08915a15d7f167d76d6a1b8cd0e2614cbffc74ee2b9b399c8f  formal/RunX16J.lean
bf073cedc673309e4ada9d81a6715c812b2c70a5fa7b95a40e184ffe4c988714  formal/RunX16K.lean
34ca3e38048add8feb6417c6a709d68e1a11ce42aba6ec0430d306152015f56e  formal/RunX16L.lean
3b4d2a7f22128c3feb1a32887c69ded521aeef1c2fc9612f695f008af1bdd26d  formal/RunX16M.lean
6e288787cc7028b4171ed70ff9a378cf3bc72ce1c9d49110c80388138c7e6f2a  formal/RunX16N.lean
d74b62078d1300cb107aca9d4a805b210c3998f7722f0a955fff8086784fed7b  formal/RunX16O.lean
75061546316eca2c7d80ed8f74dacff6199ec260b8f7455fcc877a933114e28e  formal/RunX16P.lean
7c400bc63ddab55543c1580bacf69a9eee577e68a545dc12e290f70911016ffc  formal/RunX17A.lean
d18ed82620392cac3b8f10f10f3af98726695c9ac959119f6114eec2c247d6c1  formal/RunX17B.lean
1baa09195b660a0df290c99acf5be868a2871cb0f9bf0e3543812a6dc40c594a  formal/RunX17C.lean
27e9b942e3e944bde45296279dc5c5c7a82a4a32b1b62bd84decd4fa3bbf31ee  formal/RunX17D.lean
974a1f231506924829fb0bd5c570848744daf917bf31b7eba25ae45ee6ed1bfd  formal/RunX17E.lean
c492b6f083964c443030536ff4dadc405df8dd827fcba779c16d29bc6881ed7b  formal/RunX17F.lean
5138e4373f1a3ee9ca381723346f26e4c36df30c11970a15b1e4a86afa8dae93  formal/RunX17G.lean
2f950d4872b93b8e22bd371e0dca28bfe1a5e8226d8c78ef6aadc600fe5cfb98  formal/RunX17H.lean
c83d384731b7e6cb7a44b56115cca04b60cf8b2103d2526b83aa7ed187d997aa  formal/RunX17I.lean
bf839e611e7139e5826607522532483648a1e9254c21fb1da8525084b9e030e0  formal/RunX17J.lean
656eb0a23f0a133f7101fa18e52803e2fde6811eac6133cdb43a0cf703171531  formal/RunX17K.lean
db28c653b626678df3781d61268708c04b189290a3262eec2137a867b4357753  formal/RunX17L.lean
1505d072b018e4335d6ed8208d597a8d389f6c9bb9264ea2df03374c614c6fc2  formal/RunX17M.lean
c404c7a995d0e146d3039eb750f50f37025cfbc9dc1dd2dc2e53f016862ada89  formal/RunX17N.lean
3c634183de6c3fc45f50f30c76fdadba2e0c2849f335522b6ef2534e4ce47786  formal/RunX17O.lean
8acdd80bbd4aaae34a7ea9785f80f5fec1672699e84460e7a52c2ca4dac14029  formal/RunX17P.lean
60dfe1a2412d12e61b983946803205eb06afd701c7b8bf37c8db31d973612f79  formal/RunX18A.lean
e621779259ea2dccdfda068d530f257b9e15f9324951bc0a90c4fc8942ebfb7e  formal/RunX18B.lean
de6e6aebbf7d401a7956654f432d1bf82fd83ebd8d0a9991902cee1a6c46afe4  formal/RunX18C.lean
10580775d00c1b9b257cc380cb36029b45013873f9a41aace7c747a006782710  formal/RunX18D.lean
c06460173c1ecc7acf55ebc235bb660de92d61ccc1c2eaa327a5cc492402078e  formal/RunX18E.lean
27d3be1713dd570e1a73aa958a811ab8dbab19c73e4e3f4efb60e25738537e78  formal/RunX18F.lean
f3a49453d546325e354e786021ee28699d42ba6ad071d63cbd75d232f41ae74b  formal/RunX18G.lean
75bc8ca0fdc6f7484682ff1ae6ce02af4d182a94639f5de8d032b01f4b0cf626  formal/RunX18H.lean
0ee9f5151ac891566c8d22cbd459c79a6ed1344e7c29587fc9a7b8dd3482741d  formal/RunX18I.lean
2b305b133ad61c1599ff0d07bfdfcce7252a524f3c6ad9cdcdc34874a9058451  formal/RunX18J.lean
c03ff84a0eec8472867466dbb40de02b3889c4fd455985e282b1d4645056e1d5  formal/RunX18K.lean
56273b16fcb90e3b10fd00916996b2b4f62b0b9431def6752c5f8f1728dab9bc  formal/RunX18L.lean
2a72596c2994595b7f20385789b794aa9bf893df6002bfbf48309679c7f0a0ad  formal/RunX18M.lean
9c55fa5763edc233321f8d96dc8a38fd4b5f75661f895e7b2085ec8338fc0867  formal/RunX18N.lean
a3651f94e80d993361b88c8bc49b9cc7ac789b354f02cd2d2f40ea3f0cfbfc8e  formal/RunX18O.lean
b4e7b383e86baecb61c2d2f1425e4a578cdfa8d253120bdb6aac007a3c3d7a20  formal/RunX18P.lean
641fe76139b20750ba1d274c157ddd2df6e67e955460521b2a59aaf5940b9559  formal/RunX19A.lean
e4e7357bd2aa65e37d909f85fc65049b7ef7bd9b6dca8bacf1df31e98c401030  formal/RunX19B.lean
d458fbdddecb79d18e7a8202252c40f900dc5f10082261c0ef77cefb8741e863  formal/RunX19C.lean
fa13a8bbfec3a39c8273a5125493e5ad4da8f38936863f2ef3dd17be5ea49cba  formal/RunX19D.lean
9f709d04a7338213cb14b604143556e1fa897611f1b8ab10e6f26bedff5a91df  formal/RunX19E.lean
9ac0eaa7ac5bcbbf1ca55d3cf02b5c5800b0dc73f7ebd38cf4d2834e96cef796  formal/RunX19F.lean
3d4b80dd90e714c883955db62f1c7118a4c435c9a80933013672f641ddc7d6e9  formal/RunX19G.lean
3eb583b6e2d3d52a31897d102a1b1f30c35a380831853f1df057e55c9d6fd6e1  formal/RunX19H.lean
5873aab81b245eaa19323543d85a5ed2f328ea1c0e935a86f3f3393fe0dd7015  formal/RunX19I.lean
470989b0862acfd7efb418aa1b4617a063f57ccdb57928f97eac5118e7e6bcc9  formal/RunX19J.lean
e50d49d678e673eae4be4d1e3e7e7bde89dfe0b5682607d9fbb27f6909e57e58  formal/RunX19K.lean
c3eddf2d84761034022534dcdf605c527647b15b4ec0174d4d3eff345b477b97  formal/RunX19L.lean
a60553562e4c5f69bb7a56b83b25ea11f51de1b49c73ca672ceadd3ec9348007  formal/RunX19M.lean
d25c05fe57920c9307a9f4711810d629f16f0c6a7692b6b23d61eb87c7a9c168  formal/RunX19N.lean
6806352b30c430b658c0c098d24c39723acfe28cf2239321570964eb7cad265a  formal/RunX19O.lean
69f77c68a69fec3a589131e0c24efb6d9988d2339782a0761f33cae691c9b0f7  formal/RunX19P.lean
830e0b9aaae5e1115f40e07fd2eace033a7c474b980ab3cb07e65ded7003e85d  formal/RunX3A.lean
b34ce92260ed1b1b04c76f50e3a9bdbec1b6bee796b6ebca507c1626a0674379  formal/RunX3B.lean
7391a6fd1c44ff2a85ca3519996d0d7873bcdca502107192116f4dbbbb53817c  formal/RunX3C.lean
bff7e2630739baf117ddfd6d7572e1bcac5cd434b074ced49b75f48ac13dcd17  formal/RunX3D.lean
e90de6917053d72c9407138938bddddc27b1ad03c9b8ce25fbd145f0161e732b  formal/RunX3E.lean
582923b675d3583ff2fce81bfffccc061396836fa7096674c773e35deaeb34e9  formal/RunX3F.lean
88b615932f8b809c2652d6493231938763e9ba661f19bcfa73a79cb22871647e  formal/RunX3G.lean
efa95f3163e1b69127b44a45b4396a8b1f540d58f99442a538288c93a48fa6ce  formal/RunX3H.lean
e7aabb0db7f360bb62eb90763e8a26fe760d1c6065f725a866d45117aa4a743e  formal/RunX3I.lean
93109391ea57e7f8f0cf06d0dac1e466dc3c122a2cbe69cdb079e24d5038860b  formal/RunX3J.lean
4e6980b51d33ac1da98f06585e227ecb3eed7623c27631425609a80f0067959e  formal/RunX3K.lean
ad0ac7c76dc162f79818b1682e9be767b791fe5712a6a602e74f24edc70774d8  formal/RunX3L.lean
00bed0c2e4685578b3e88e7abab9ac8d10d3a8de98ddc61daf73b3afabf64683  formal/RunX3M.lean
b793b2572beabd55a687f11eb3819601a705f4ffa6aaad3aee0bb04c819c88dc  formal/RunX3N.lean
ca43a50a639644967e286846ce3b6da349117943dea75cda45f5a9f1ce5fcb49  formal/RunX3O.lean
1d3d496f81181f5f9ce915387ad0ed753316ffe7c4b2d3f04ad965e8db9875ea  formal/RunX3P.lean
b686de7edb66bf63a49887d8e1c131fe06e73cccaaaab6e6f938a92c6c089bf0  formal/RunX4A.lean
086b3c7a3628bab5be7fe05e1f5cf971e86b721a80dca51fb0f773857547794e  formal/RunX4B.lean
647783b3bca2e90e77176b52e281b9887a67fb1e25736c9e256b393a00290a53  formal/RunX4C.lean
7de0bdf6da5a4b59851132b2b41f00a3148616ca5c3eeadbfbd90b159c7f8180  formal/RunX4D.lean
9464e8227f505007f0df299d7023b9edc4b1b650e9d88b7bbf1b960129c2c8d5  formal/RunX4E.lean
252c64fba53ab05766dbde06a1c4de1389c4caf4c50b9b06361e51dbb4336191  formal/RunX4F.lean
d67c575e25c87ade522cad4278b42e48135a9b0c259e84e55ff98c0135dc41f9  formal/RunX4G.lean
b020f5f9b2af97b42aa71d760298e4bbd47c3a92fbf64bb0b1629dddd3706f93  formal/RunX4H.lean
892f17d2984deee1b5c19d090351698bb3e8d19c61f50b52d1da809620ed1bbd  formal/RunX4I.lean
94bf6032eb096d143bfd1e6fad57d3ed79db797712cfd6c075a8e86abba3adb7  formal/RunX4J.lean
bce61095bfcdfff9a4c86defee4e60c5caf5b482237c700a1ec39b4bf6c2e690  formal/RunX4K.lean
5550495bd636575ea87753a43e62d5887c5286f49b49c28530cc78b317304d21  formal/RunX4L.lean
91356b0d54fe65a04bbdb2269642495e222d21be905f3d7a603c738b05bcb982  formal/RunX4M.lean
52a4a24bcac63329cac6b6796e9dba352b5eb15d79aa603f92b5239e7e880933  formal/RunX4N.lean
7aed1ecc59b88025aea1ef661fdef2c0d6559e29d2af6105e508ce2346907130  formal/RunX4O.lean
a5a63e324600250358af4cbbff72131c0e9ba13e3e5050c0dec90fb74691316d  formal/RunX4P.lean
6215e2aa6a3527b0deeadc03e069ec2d03cd4d88de6a873d40902c38116ec62b  formal/RunX5A.lean
b6fde7c08c4ef2d0aaeba5a39653ffd0a523e607506eea885647c5e0c5226434  formal/RunX5B.lean
652ea8a5d03ee41ce0169e86e3d2a3af921d93180e95a22e8e546fafc97038b4  formal/RunX5C.lean
3c3fce6dc710a7dbc57aa218e2874d0293d872a8a1bc6f62baa5db52eefddec8  formal/RunX5D.lean
257ba3d6bc55ea6dc972ac7331fba87b9d1d508cab5ee07dc7562e41d947c8d4  formal/RunX5E.lean
3f47f6449714ba9e617a55ac4b0dcfb2143214e1ddd013f6409240e579e779fc  formal/RunX5F.lean
cd7af7a08354ac99ab0adacce432ed625cefc12786e14f79720da0d865fe8d01  formal/RunX5G.lean
37e27020ab47e02c959da7b2f9e9e943bf80f88e525db60548f3ce31390c0628  formal/RunX5H.lean
879f92c369db53c9504a4760438a1ace1e4e494a8bba93fd2263e60d9f795ab1  formal/RunX5I.lean
a251c3ab4e40c7a59d1969593ec7a645fc01a964fff0fe2a5fb3ff08aaadabfd  formal/RunX5J.lean
e15dc82a913ae697a6f82f2b7b3f935db188283fe4fb2994f946640b9762f426  formal/RunX5K.lean
fac417147cba10b35155bfbba97de2ebc18e2b1f12f7043ca917a482d2a3ac96  formal/RunX5L.lean
4c6f2004692675d2d36ffe6b6a1a4f0abffaef1d4071d4e8a9199b38d8381ffd  formal/RunX5M.lean
5f4935891e4b48c5b5db1fe3b143583989a4ef6628ad52559630bda7587f4041  formal/RunX5N.lean
f6b21e162b29a4143ec0ef427a9caa90dcf9d89156619b59356b66d4334b1db0  formal/RunX5O.lean
191d3446a7e5a3b99e9b48abd610a98d40baabaf3ba60a6ac734ee955aaa4d77  formal/RunX5P.lean
557e5c9dec10ab46388311d8ff75dd924a8fd24a157d045b13d6a7fe941dbe1e  formal/RunX6A.lean
62bc71d83ccf6e0527ea2607383047cf1db4e33b22dc0e85f008b7ff83f831ad  formal/RunX6B.lean
5611753cc40dae852429d103aa8adfd9a02ebc8fa097866c59eab76d5ec55f01  formal/RunX6C.lean
8654c49a07824b46821b2e1ec2da5d4001eaa34cd4eb6a30d9c612b75ef20b4d  formal/RunX6D.lean
d7981f3d7b51221d20eb904f8b0e54ce133e31ad4d6f3bc38cabb4f4260d83de  formal/RunX6E.lean
277e80f82af9154f6bdbc6730f811b920a3115687b9fb314b0cb5c5a6902ea17  formal/RunX6F.lean
91014283cc0d70a0db1093d96711cf8c8c397cf5b40966a7602272e9c983c9cd  formal/RunX6G.lean
dc2ec6f0ec12b3f803e5dd4b49aa2551be74f3feb53c0d5db02ba943bef4b877  formal/RunX6H.lean
4a4038511cb265519ec0cbb578bb736fdcc718563ccca8c09633522ea0f1bd4f  formal/RunX6I.lean
0c39617ad322c1981638cda045ecf1065c52de95fc3aaca29677928d855c6a04  formal/RunX6J.lean
380f092575c37909a00095344955de33c72d1026cf0b8b4dc30d84b56206a1d4  formal/RunX6K.lean
4f7e4cf262cedeaf69890a07b884ec4589f4785c4be79804691c502f00acc786  formal/RunX6L.lean
8387be623791726b17e9bd444c5959ac0aa7fbe80385b434b13d16ec46bf9db8  formal/RunX6M.lean
15f1a9561cfa06c0b43ff63f53daf0371bdab2877acf3e773823ce0ebfe0efa4  formal/RunX6N.lean
9924b64c8d3be491902bd22c695bf8cb9abdc345a45e475bc78a4dcc90310a29  formal/RunX6O.lean
76c934883cb21f20f6f53676a8cf8e9d68f027f190c23682acdc4b82644a7d2d  formal/RunX6P.lean
0a06e386b3c3c9d39a48c5af7a1732f293edba0aec58075e1f7fa4a5a451555b  formal/RunX7A.lean
a0b4656c1a84cabde901b440cbaac35151eb0bcd7a65f8295a8a8bbb7f2d41e1  formal/RunX7B.lean
ca234d801bf06775b43a494113879741475ad87d720407e9685835249541ab25  formal/RunX7C.lean
d30d0a0502d86bb6ce2638558f1618ec0a890576351f5a722d43f258640054f0  formal/RunX7D.lean
ae79292da550908043b1dde92e4a19aa7a485958d5beffa9f7de46baf7bd6213  formal/RunX7E.lean
581b871e70ef7549a6e0de0555516d9549537a7924f54f77083a353120d043dd  formal/RunX7F.lean
0d3ff5b3d13cca77ae4e2fa377db46f8d255e4d2bca7540ded6af1d86374a6b2  formal/RunX7G.lean
1d993d0395d3354d751e20d107878fb810a7859330349d15ee040f8193529356  formal/RunX7H.lean
a6464ad47634476058e91ae552b2b4f42bd41d8f1d89f0a605b67a8da44101e0  formal/RunX7I.lean
906e312de83ca743b97bdd0e90d0b5704fad0f370ed650bf70e33bb44250e662  formal/RunX7J.lean
6ac05edd7434d7a8f7b2e117da7bb9d5c6fe14f7be78e2c1e905098fe70c30bf  formal/RunX7K.lean
1e12dab8ac3765aa06227e623996b92aca8526ea4c6ba115481de697dcb3fd2a  formal/RunX7L.lean
fc0dfec81dfb091afc4962f3754860f4032882df6a26acb5d93abbd8382bbccf  formal/RunX7M.lean
b2521b778996ea82e55bf03f11592c1ef2f8be44d02b6c84c3985bd06c4f82dd  formal/RunX7N.lean
0ff41c7b881538ec79e5c0e5e0c20367e462b415dbc5f934ddf462cd43e3c7ee  formal/RunX7O.lean
bb7e47c99c9a1f56ff891463e77f637d5950ef38422262eff79b1c9ba9f5ec26  formal/RunX7P.lean
f582e72fcb54624d567e5f432c19b18a54a6c6b9b9b2e09173bde3258ef04b45  formal/RunX7Q.lean
de9c73490c9c2941b4ce0b8e6c1ee63f42a051d8ea31cd0656b5734e575028b0  formal/RunX7R.lean
a4a612721dd2fa1049a9c830b1f153308f6a0c630f2995fb2a1a6c41c1ab3457  formal/RunX7S.lean
9c27d5acb274b5d2010e9015a9d080b7305bc5f8901ffef223e23cef9ac2bc52  formal/RunX8A.lean
655417aeb64e58ba6a0f2a0ce07b8c5cba868b9f0abcd25111987e687d1ce83b  formal/RunX8B.lean
a9b990322b35f380c9af0b367d8a4bb2c8c60e9db7db34480822d676ef2bc89b  formal/RunX8C.lean
621f8d8d1ac18e3cccab14ef9f3bf931efb98203519e59329329631ec9918b70  formal/RunX8D.lean
65a040bd869bd8406c9874737d11e4fa4ed40bc64c6abb64370783be6f425499  formal/RunX8E.lean
ded39f2ed244f5d003c03c52d6333d5c9eeda8c20e558f659553ca30feb4f9f8  formal/RunX8F.lean
b77e963d321799699e12cb0d43f0b8b5e0fe8a637d5a8dceb8837196be798234  formal/RunX8G.lean
6a882b9f48e303bec6c67b3c97c30a16cbe0d2f5806ba4fa09311529f8ecdaa1  formal/RunX8H.lean
b652cbeda2c3421c1455331ca14a148e230c66edb4b81206220fd97d3f76a4a6  formal/RunX8I.lean
a61d95318489d21d83b329758d3ea891fb8a0fe8a6740490e90576c5199b7119  formal/RunX8J.lean
54f581d139362e4a4c32ce223fa1f1492bbfb6976433f01d530ae61d0d5c69cf  formal/RunX8K.lean
5cd669345a499a9b100aef8b811e95cf98e93bd4a697014e44353b2831402425  formal/RunX8L.lean
88c0da08b3f12b23dacfd62e8a0086822ed101e513ccf8190a2669a4ba96cff6  formal/RunX8M.lean
ebbe034ab5b9b38ae2692c60c1c4fb260c7fa3e595d620fcf67b7b94dcb9f2f3  formal/RunX8N.lean
cc3a8fa07b3a8110f2da20ba9208ebd4f4481d2bc594ff175295b2dcbe6bc078  formal/RunX8O.lean
e6997b32798bdde810924543103ca061106860bf0d05f7ea53a5f5ed5f8e17de  formal/RunX8P.lean
02541644ecbd0ed3f061531d7817db4941d2b9ea56b2995a5f8b05f0bc9a78f5  formal/RunX8Q.lean
77970eeada040b0448297a049bced1750ffe8902fe00518bcb61a802ebe4664e  formal/SampleTwelve.lean
b9269b636cde62d0fc79c9a808ea86f85e1b78d712ecddb309858d0f6a2913b5  formal/ScaleTwelve.lean
f2236644e2190f48a166f591a2054d979642a4812391283f3747226ccc61e26e  formal/SeedTen.lean
970eaf67322ff48bee1b148618fbf8952b4239ce8ed34d8d9c757f0370f1b75f  formal/SeedTen0.lean
3770938cddc9bfd331b49f8659a79aecb0b639a84874c594284b8c0284666b91  formal/SeedTen1.lean
d1025874e6bf0e97d91af8de6d9f71d4fe31a5334bd1a20b69cfde554c9da8af  formal/SeedTen2.lean
38027588d40be09b866fd4f06acb3357461c47f89bc4347ea7fe9532a36ad38b  formal/SeedTen20.lean
a972b7301e351f6cef9e47d65295fb5617b1d9cc1be6c525c6f3b8f96a193730  formal/SeedTen21.lean
a2c3a74321d66cad8b1751e058de3327c193c0813bba03b8d180e25f9a2c5460  formal/SeedTen22.lean
505ef9f9cfd86b71182d8d849737f1ee87ad58b82555717f6661adbb54d22406  formal/SeedTen23.lean
7785861caa6d225372725c5765d0a34a22b0a42f751dd2abfb418ede434e9b80  formal/SeedTen24.lean
a8ea0650ab2d80f62725f6f9e7a8249605acbf169e68a35dc9f35d2c8b176d69  formal/SeedTen25.lean
3e211bae0e88235fe843283c7c97a262d9342af18f81cd89cd56b9ea1484493c  formal/Segment.lean
2c71f7ee39a9f064534cccac098b68d0c77b419abc45a9b658538763719018ab  formal/Set9A.lean
4bef61fc8994c738d812b7f8a719546d033a02c7b7a72341d0fc456b56bfc16e  formal/Set9B.lean
7491475e2cc8ebba31a28ded86bcafca0da1f7988b7bb53d08f0bed4e9be94eb  formal/Set9C.lean
c08ecbfbd0cd0eda0ca13d0fdbe92a4728ad9042557d8e36301b514026449ef5  formal/Set9D.lean
f30c9e0567fdb2b16e44121ac210eb89860f87580b18e6bd9be1d509d8d0d56e  formal/Set9E.lean
0f0486fdee2919b08348ce49058f93cf1b2f898048230a0e583308621bf96524  formal/Set9F.lean
9929a3eadde8be7e0990a31c3fcb5440a922ad70f594043e5b8f59575b68bb3e  formal/Set9G.lean
b9bfc9f97756b15ddf0d36172dcbe89d4ccac8d7caf0081b5790bb442a48f892  formal/Set9H.lean
ba0425eb2e1524ceec2a02d17a3f7adaa6fdf0f94f05885d6d4aabbd00727d37  formal/Set9I.lean
48238d14e0a1eb8ed4b498ae4417072a1130403be1708f84a8c08937a2e4c5c7  formal/Set9J.lean
333fd38cab92110ccf57d401a13914b9639d3fbac5f3feb7c7073769d1af9146  formal/Set9K.lean
41779fcfa90570669e5310324580efba98f558484658431401251d3bfcceabd4  formal/Set9L.lean
cb1de50065b53f035091ce1dcf9ce16de0c61c8073b45d8df94975df0ab81b68  formal/Set9M.lean
9e40a0fed70ff910bebb95709c7e6c71d886da6660f2e0808406ee576a0bc72c  formal/Set9N.lean
4c581d35277da8aef32215c5948bff60c4dc503f6b42aae32768f9acdc598214  formal/Set9O.lean
4d51355c8db70a136a3c9b4e7c8492a214b06b8272f6c09bdd87eba3aaa11a71  formal/Set9P.lean
0be31c69919b691a18a66cfa527ca46a3af6280405767f5a4320caa524b2526e  formal/SetX10A.lean
6812d6a470b50392453ed76cc2ff4f8db48d115766e63bef97f5b234f8dfb797  formal/SetX10B.lean
463b78a5adda9934e992b2d1f61ce30967004867f9fdf095a6aa5511e3dd65e6  formal/SetX10C.lean
17d660bf42c149cfd5ad984ffb3d4d89087997c5d45b310fa3e64fdfd2ca7231  formal/SetX10D.lean
9811a5f38d2f5fe7739b4e33e2c82331d5a1376937f6197352bee25f517ee2a5  formal/SetX10E.lean
56b1feec7ce6cde56c0f08bbed6913db6169c722791b3aff830a60340df43090  formal/SetX10F.lean
37e1b3ddf63a98e377f1f7725f20e01e0e29769308162d35f516234c246ae4c1  formal/SetX10G.lean
84f232db42d45176e6f725e79f31c88c90d1f2d7078e23ebcf80cd76367cf827  formal/SetX10H.lean
2e164f3911275c5939c2264f2cde299432a01475040c65614f0309a86dfdca63  formal/SetX10I.lean
570ec2dcf077b73b1c1d4ab2ff63d72d56b5fc87508b80b0ff81a1550020ef8d  formal/SetX10J.lean
97fcf3b1b4a0c7fa2dbf0b1975329aed78ddfe51218f60f597a97e6bee125e89  formal/SetX10K.lean
117ffdda22a59f71cb8d448652188da4c44bfaa5e41ea50f58b944c1c48b33fc  formal/SetX10L.lean
3a31adec5e83a082de5521228d509b01405b454d6fa4be651a87fba4de78c402  formal/SetX10M.lean
d3c655b7d303c1b3fbd17ba4a511bb630ad9093e5692741894f7e851d8246828  formal/SetX10N.lean
5f68315bf4c03d9cbf08b18ec8ae43514a8b5f9665f860ee578bdb6398e87e4e  formal/SetX10O.lean
b009e7fc4ff1009321c72820744a43f5205b8752f2da99a89b78ba30fe263b34  formal/SetX10P.lean
9406201f20a5d72a01c287e88c6870a69a82d0e4db2bc4243d667ea2315f64bb  formal/SetX11A.lean
2dbbd41ff184ddcb4b0ef413dc011594dfb4b2db8815bd4c1fd9bad4b2e33cf8  formal/SetX11B.lean
b2fe217e6b64d34f46f2cba3ac770303aa1870e91f190328a3dd491775796df2  formal/SetX11C.lean
321968e2365e8f29f161ef5d7218541414cfbf1bcd3ddc20a9ddcdf0b0637379  formal/SetX11D.lean
951f85224ad715b987b766f9b76dc046f731c0b1ce20ad9d0c92214e20d45987  formal/SetX11E.lean
a7e8fea617512e4fecd382bcddcfc4165db910c3f10945c09bdbe21887edee27  formal/SetX11F.lean
f15996a1fe8350f83d22486903a29b6cac054d698df27d3c3299455945033989  formal/SetX11G.lean
8946bf3e046caa3712b4b38f0342b615d044ecf969c67c9c598165a879716133  formal/SetX11H.lean
c1392632a683aa1d57f4c579161e8af56980ed597e0717b7e4a276b95ff80cb9  formal/SetX11I.lean
57b5b1df3142d0cd234477e87b8d0636f05d735b13e25a5a133ab8a0ca79b586  formal/SetX11J.lean
f4fa47d36fa664cc1e47f28d2b26b5278266b640b28619a97287703a8a945cb8  formal/SetX11K.lean
06c94042aa0b98a6f9ce2f967bbbf845c63c9a4d65fc69f97a3b3c1d4f7cf754  formal/SetX11L.lean
b27686aa4fabdab6e0c5564b8b248442dcd18d18ef3b9edc1663ad5af3cb2e97  formal/SetX11M.lean
9c9c894dad2c1529667046c537ee76045f902683b27651a69c1106178a6abe1e  formal/SetX11N.lean
d7e927c3e05ee25e9c1a68ab447583f6f381891206c70bd6a6c020c54c292548  formal/SetX11O.lean
f6921699a479ad1cce17842c744ddacccd6523f17210193d2ab3d8de0f4e0e85  formal/SetX11P.lean
4cc85a75fa3a28e7d7b03477b8e80ef9a173770f33d81e3ea4d6a9a1d67cfd80  formal/SetX12A.lean
1cde6b5ebd4ed6020b1eeba236badbd711cb786a59406077e85406272e076c04  formal/SetX12B.lean
7833eb37a323b88ed1f29dd408d59e764039f55b6c462ba681d21a84aabd7a8d  formal/SetX12C.lean
5c25b016988028ad60b271529ab7eed7f19a45aed3509310f39e41caf4cb82fd  formal/SetX12D.lean
51079856590c65a302011cdc670f656a2d9fd2698becc2a8ce423632328fd1c7  formal/SetX12E.lean
a820ac4ce7bef85d98bb74eb2b93b9bbcdc2e90885f6829e7b5642e4885b8fc9  formal/SetX12F.lean
57a11e0ac25f7bc654507c11cfffd92596bc0f2765c98deb17ce30d3e5d50985  formal/SetX12G.lean
c821936bcb467e16a3a7e50880a938fd43570525ffbbac1f8021c55f49404a8e  formal/SetX12H.lean
765aafef74061f03641fdde7ba17f38f982f8a23c8c5a9e6919db1a6c6941cff  formal/SetX12I.lean
3305d0aec4d8a3b8616a288f85c04ac909327a114781331f9b8d604e4fb20323  formal/SetX12J.lean
2888f278fc4e64a20da4e6c7c069fe24738a70a876bb9757fceceec5ba20e504  formal/SetX12K.lean
d0dda99a78ede1e4f58e88d3b3284fe1f8787de55aab3bb910c40f0c940f3ad5  formal/SetX12L.lean
5cda25ca5a495aa37bdd0087cb38424ec66241638d9211c1a5bdc55cfa4aaa74  formal/SetX12M.lean
e4e040c458ec783ef2592a41c53cfcb3ec556ae18923bbc8a9eb23a745ad7ae2  formal/SetX12N.lean
a5848f9c134d2ef6c5e19542c424e0dd23844b0e292b01179910badf0e98381b  formal/SetX12O.lean
f373effbb801eb1751fb4c0b52962662d43de0fd29bdc62dda6f1cbf56faf5f5  formal/SetX12P.lean
3f169a33c8f05cd441a22c57282234e6d2765ad6e2be2e1aea3ae4c6c6db2bf8  formal/SetX13A.lean
2b86d705435bbdec17260022f426e745594acdf8bb54a328d517092231bbc314  formal/SetX13B.lean
7f455f85015410c8edbd0bce5644231c2261ff58f9694d60117d082167b8b4e6  formal/SetX13C.lean
c51817dc551d19e76b7ae1879811d9a434237f2c0c5470f28b1a59f53b2a11c2  formal/SetX13D.lean
47f6df6fc3b4d592ece1ab6761be7b5184d4425dabfdbb52a33fc0b53dd39c47  formal/SetX13E.lean
8bc04990218eb796497680b032230018b34641fe09275f2056ff8e1dfb3907cc  formal/SetX13F.lean
f2625814fd5f3ee961553d8a3c3112dc76ce4684ec30c72d9de04af7c57e190b  formal/SetX13G.lean
0eb824fe2dbc9df870027fca5de1830ae8e80f210d3b1c1f6e79fdb4795a9154  formal/SetX13H.lean
f5e09ef6c80552ac7303e7299c9c861546a71cc3e927913bd8dba15222f1b32f  formal/SetX13I.lean
6a2b4180d0af038f6bd14c18bdd04737e355199e07a5f24951854789c32973a3  formal/SetX13J.lean
640c9f207cf7cf4db86de88a0280d5b58dce4f417a9b214aadd38ce9c9f4df19  formal/SetX13K.lean
1e26e4c12c8aa9e8f216cbdaf43d585c2f4ce90aae5b22ced63719d5cd6d12de  formal/SetX13L.lean
134092d375dc0fa3fc870a25d93bce389154a99520e7758559aaaf37e2ec0637  formal/SetX13M.lean
e8ed82e34a01194fd132e676250fa10850accb6c99df26d0d3cd027ef967ac27  formal/SetX13N.lean
188b3aa97104ce1d8d0ca017671b775d59d039a0092623c6517fc5c10b2466f5  formal/SetX13O.lean
538c77f020b92383b2b269062e26ddd16c673286ddca98ebd27345e83b0375f6  formal/SetX13P.lean
8b30f869d912b948279f1bc6b830ae06142a910198afecd3d12b0c730ad4c9f1  formal/SetX14A.lean
1682965c1b1fccd47b12f117b058a9683f9e09a70e085d7637ccf85e0bde98a3  formal/SetX14B.lean
09d476c72e1aee7bd528e4097281c7fb7fdaaa395503a88e8d3b130a50b3aed1  formal/SetX14C.lean
321fe525318caaefb09bd3d2c5659b5a472b9be6f6d68b55afc71f55e625c06b  formal/SetX14D.lean
e8e03eaa972799da158398fd29124be957002b4e7482882b89b62146ffbdaf73  formal/SetX14E.lean
5c51e116fb2f87b8dc04ae8b2fcd787a9c82bfe46b3c12cd9909c48043feb494  formal/SetX14F.lean
0154df3bf54c885549c199dac120e831de1ab8b75ec2b49984788f66bfa71817  formal/SetX14G.lean
f1174f87c4600df32071a6789f94000b68bb7ac3004cf2175edd4be68c1f61d8  formal/SetX14H.lean
d958d6e3362929d83c90c1efb470c92adc70f9b7ce4cf92075392d3e384bc79c  formal/SetX14I.lean
82e2ddee69a888fe1c26fa3df3b3831e85fc7c41a5bfabe296103790b19c188c  formal/SetX14J.lean
2df887af677a0e9847bb20f10a1d16727c8f5929248022338491df78b199eab4  formal/SetX14K.lean
d4da78649e80bd5fcef518526b24892cb9230018e9d870f186e2a7d8081fbfa7  formal/SetX14L.lean
87e70fddd49e5366179246602951d1e90384ace8ee1ebe094b3d7c8dfc61d245  formal/SetX14M.lean
6d47b0c5e9b0b41095c80f592d4454e5a93e3361f84327ec289114a0debcf854  formal/SetX14N.lean
2347b5ebc2344db64274dd4c9ff2f1683faaaa823818c6e788ad174830cb3a8c  formal/SetX14O.lean
5035a79dd05a6bcc609968f4629dc5650c2bbcbb3fc097379b2e0392ef8e3d50  formal/SetX14P.lean
b92b6ecb2a6d6f0d5ff9d5f25fa483250c966dfcbe131601e96c2f3f39b5a29c  formal/SetX15A.lean
6d03d22d5d9efbc7f7525bc54ab0dd32e6f66763bf806eb418d1f1878837b968  formal/SetX15B.lean
05ed318940daab553324cc1074288afbc2ca29482c34017b8b630a312a779c62  formal/SetX15C.lean
f80eefe4dd78b2cf1ba1afb8513d8de5d4b63fb16d8484973564ac652b4102cb  formal/SetX15D.lean
0ab1486dcf8600675d10a6b635498c18f629492166183bd15c7c2f061d63a267  formal/SetX15E.lean
1acd90cc4e09b7c4c4c17ad3a986bb85b071786ee16fd0b416842abbe9aa189b  formal/SetX15F.lean
64978e981768548e3512c3b355d3c891a98c3242a7e12bcdc5ad07dfc40c4ba8  formal/SetX15G.lean
3e05f4146b3fccda61cc5b112e8aed0e7211bf85082bbe12e346ff80b463e5ac  formal/SetX15H.lean
5672beb9085a070b824a65aa8b97999afcf8e4180401257052b2aac8f82b818b  formal/SetX15I.lean
059cb97d398a056e95211bec7749d392e6338a2193c0dd237522f2f659dc0a4f  formal/SetX15J.lean
84d8ac10ceec11199cf4e6d5663ce69668877428803b80379ea64d416ea34045  formal/SetX15K.lean
535ec9d818bd7139f2cd8ee6e5a9fd053ddfb8f3a202c69d6074a1e2dd93aa27  formal/SetX15L.lean
ff3bf56e4e4e16c82c4cc769c8fde79a1300b04e5c0f41990abf71c32a1bb6f8  formal/SetX15M.lean
2fd3f75e77dc2e2c937e49779450282441f59e944bf3a5384196cb65e8c5850b  formal/SetX15N.lean
e2be8dd410be6be58e1714d5156660fb2e9909c4dbae322229c1af72ab8900bf  formal/SetX15O.lean
1347fea5a06ae1c68d32cf5aa9267d1a579650f792ffa2f3d1cb52f5380ff47c  formal/SetX15P.lean
62284b9178a49d7778fea13cde1d2ce0faa0ff2e4618bba2bb7494a922d80d6d  formal/SetX16A.lean
e754c4bc3d09823d7904da094e49f72d458050961826520464f7511358853c21  formal/SetX16B.lean
019b868bf2a906a30645bc93acf245010420d22740927e098d15062a31c1c0c2  formal/SetX16C.lean
6ae239039fa95ac1c3e5e6604567685af22d81c72672a867dc05be933536e01a  formal/SetX16D.lean
0da50e39d99501f49aad97efecd956ac20d4e6fcc293c3d762de40ef32e1c4a0  formal/SetX16E.lean
96e4b04ce3e8e9c2af8db7e7af02718fad3b54ea0be342d8f58a9e0d3f2b5ce9  formal/SetX16F.lean
4e47ef57077c459a4fa21048c389c1f2af23df3a16d5745b40998f8a9605323e  formal/SetX16G.lean
2ea77d47029aa472357ab56a44a5674fefbd462d0139682224ceb892e0370309  formal/SetX16H.lean
99cebad6cf9e35ae063dbde09cbc1ca016bcaee0daa1c5b09af7b1a2a608e871  formal/SetX16I.lean
6ca62416821420c029103feee5bc9f059f9b2fe754349d3f0fe6950b7e42e572  formal/SetX16J.lean
9c35113c7fbaf12238745c1e2d5dfe1a9716b0f6a51e717300d40c5f192adb35  formal/SetX16K.lean
79b1a252f6093796c6f9cd422941db70fe403998355cb7edaeaa23a614292024  formal/SetX16L.lean
220efc06677fc0119b9adce2a6ebe7767d7ecddbef8bcc16d8d8deee69219925  formal/SetX16M.lean
4f2ccb9336e99872c812fd76e271e77103729b7ae70fc9717426aeed3d9720a8  formal/SetX16N.lean
fe3665d73f4ea37523681001880248ab7ab47ced12e92e6dc4c4d32eac8436be  formal/SetX16O.lean
0fa43ae17bd00f949d29b1efa07ccfd9cf3d80c8b84029160fc010e4cd22194f  formal/SetX16P.lean
bea2e5b0a18c5ca22d7d1630238214b8a6b521c289adfa83d7f2030ab73ae7f3  formal/SetX17A.lean
f1546ab777e88c478bd812369f333c65f25c551906a6bf62f0f48aca1d03c081  formal/SetX17B.lean
607768400864079f015608f296ea47a6939adb156bf6b32f50a81ac631f21cdf  formal/SetX17C.lean
c8284cc115f53a869a97e35be83b9a8db3c1fe8a5ba513692019587a2b2eae22  formal/SetX17D.lean
428d4169e5a00386e2cab6e433d43c7b4e986936e8b23ea292ca888bf066323f  formal/SetX17E.lean
8597175fc901f26f07118c726a2f78a8b89519f8bfe41e22dda1ff311ce87c16  formal/SetX17F.lean
b61c25f95740b4be57fb6e66f18fef0f31512acff94d69be2e397d846bd46341  formal/SetX17G.lean
c8a41b716125a035077555417a1ed906ace2a5c5a270cce3bcde3fea50277a08  formal/SetX17H.lean
c3f45ba28ead23439135ec4676516757c412b7ebba08c7adb5d9474b096666d5  formal/SetX17I.lean
430ca1c3322127164586f3e2fa3f9722d619a661dbcfd0bdc1e4082baf6f803d  formal/SetX17J.lean
1bf51e337e31dd18b1cb79ee6b887fd7096eaf85f13e12dbfae3fb229c81edc4  formal/SetX17K.lean
c5811316f288736252172f7ef49fac2793b2284c8c0d4be5add3fa6be0cf1ad2  formal/SetX17L.lean
758ecd07af8897abfc035bd34cf8b7afa4742c218213c2a0678749b461279bf0  formal/SetX17M.lean
7f36b242d2bcad8ce1fd2c12d40be563df58b9681510be3f9e4218146501ba46  formal/SetX17N.lean
1b79fae9c9d30c5ba88606b8b5669d3561663d1b7c3fb13f1df0dade36b6f2f8  formal/SetX17O.lean
1043ea5710bcfc4d7fad81625b92f28551ead10ed9f6657a3837da726e07db09  formal/SetX17P.lean
3e5df302697c2b68106cb5fb03022d926ddf7767eef635f96fefe9c35888df02  formal/SetX18A.lean
1f42c45bcd3e620acb4fab5730d897200f6499e6ceaaaa8910e89e3c86344c0f  formal/SetX18B.lean
2ac0dfbc64cb73fbaf70a41426e03ac62340c4ee4dd66b46c4e744c55c03e535  formal/SetX18C.lean
a61ee1a3d290efbecdf30c73a20acf2c5c05bcd317588883550c61adecf37a8b  formal/SetX18D.lean
4cde0d793575b7792b46d727209fc37e07e772b1c75c97def99e703dcb458dd3  formal/SetX18E.lean
f44d9b3578e1dae79757e64e2ae1896d633967752b766083ab09fc25175db6cd  formal/SetX18F.lean
3693ee3b959ad391360fc1cf8d18359b133bf761151c230393fe94c488440ea7  formal/SetX18G.lean
8f6c063112cef87b3c0a2b5e88a26914512a4beea0f3b7757097d002c9a417f2  formal/SetX18H.lean
20097c11e00ea0dc7fd42734dd3b9bf4456fc7ffe95fe9e6a66ba4162b5062c4  formal/SetX18I.lean
e0d7b699a6086dffaf368be1f8611a81d9216017b1a3fd24032c945c09c6b8ff  formal/SetX18J.lean
beb3871e605087060e970a970f73934e60a5d87cee9ce93ed1ff773011cb186a  formal/SetX18K.lean
623639c943c1afd175094484adb590ab8b572a576414fc6e983f36e87cd1e103  formal/SetX18L.lean
8b136291e18447278c11b2f0106467b2262bfb041d173fd385baa08c39d6df3a  formal/SetX18M.lean
43952443cfd1d4ac9798d2c2921d055a1a69747676935eb43ce668f18f81f668  formal/SetX18N.lean
9a11594aeb062adbad30e237c29349e28d53e2a82ed7928f6d060303fe188fb2  formal/SetX18O.lean
df9fbd096625954440e072f3ce4dc8331915cb70839da89a1c6c58c7ff311c4c  formal/SetX18P.lean
b61229864e140e3348114190afc7b392ec6ac722335e33712e8de0cba2703c26  formal/SetX19A.lean
548ed6ae891ac2aad96a51cb263ab63ccac870160bacbdb3fc3cbb5f13fca68e  formal/SetX19B.lean
842f19d13b54eb97d57530e05856e3430eea4c8222c8016594777a800905b586  formal/SetX19C.lean
22b7978b0227c532dcc14ba2156c40f6fb271e967c7e7d3b8d040992a7be7500  formal/SetX19D.lean
028432541248bd80ba0fe1e35e5f05e32049b335c5a7312de6d335c7aab13014  formal/SetX19E.lean
d04b0a3351896e863991c973ebc0d7e4b5c083440f7d45db8810d5980d5650f9  formal/SetX19F.lean
5850ad92f1eeddebe07b87667fdc52d57da9df63201eb1544c820271d6e1cb59  formal/SetX19G.lean
d2d2d2e8f27fe4786e574fed06486365768a4907e243317f4d0c948e62daaa44  formal/SetX19H.lean
5b6d600740c6cd204c06433f85c0056ce838493cef0bbbb09459acfc80e3648c  formal/SetX19I.lean
e638b1f9de494ad65a65a937ea4200c5e808a7568df25df311fffc4fa5ef4a9d  formal/SetX19J.lean
41f13b12ac23507f0743f91bb40a4e8544bf4acd463e9ab949c4eff12d3e5f08  formal/SetX19K.lean
9e9b51651a634ff5de39d0e67eeaaf85f0a16de2a955e79f857748634dec87ac  formal/SetX19L.lean
fc69ad5550ff34c368b40fc56df0f74e6f51b26e2ae2aa7c0689d8b5389a16fa  formal/SetX19M.lean
2924a9d5ad58835cdee117a0590c5a1261e9d8cbe965c207afc5aa9bf643c3d7  formal/SetX19N.lean
158d517cef05af09afad70888170799d36908cd83e284520b58bf27dbd7aa0ba  formal/SetX19O.lean
e93549064045f69516c10a987a5721cabbcaea0a62d5cc58b4b8e9de6ca00db1  formal/SetX19P.lean
fb15fbf49fe463773f2805e0bf7ed9bf3d83780f5b9fc279c8210b5d2d7ca360  formal/SetX3A.lean
128d040dfd48a7ff83e07909aa5b0742c82dbe27a7cd689ec8704d94a056f509  formal/SetX3B.lean
784d0c0ac930523600e066f8373cd9c6d3a4538bc1c453ac40210e15fad464e4  formal/SetX3C.lean
634cf55ded4ca3cd8d9462cbb246ea6ea9500ec09ef6f8592109999611f65ab3  formal/SetX3D.lean
f3c991f2215b8efcab0854175ffc4665ff4abbe5e28c7442af2636a861f490e5  formal/SetX3E.lean
b1be4a55a6c2c110b10a918c00e11f6710b6a55db63bcdbc53dfba2eb4e3cf73  formal/SetX3F.lean
8a219f7a011537d47d40717a78e99c76d82943012935e1aa6117fb15682b29b0  formal/SetX3G.lean
bd4d483185e36c6246350c83cbd74b448c9ab3fbf8edc497dad64336f9863231  formal/SetX3H.lean
7ff7e21269821cd159268aadb9ecacff5120391442b22281f635e0117d4a0edf  formal/SetX3I.lean
cbdf5f30796d6650b9ccdd34df4a7958016e2add4b3a03eeb21bbac84eb77597  formal/SetX3J.lean
f8be3e051e04ecd854a29c13fd41d7cd5397399350e1936527670f4f78ef2daa  formal/SetX3K.lean
1389cb5953e3c4daf1b6068287b28e16d9968d2e2f3520d33f8994ca976032a2  formal/SetX3L.lean
b29fa1d2bb61cebec4598e77902ff2c04da7d871bce29fda98360cd15ea8bd86  formal/SetX3M.lean
bcf70899b6b626867d38fb815c84246fb8cd18a6cdf1c29609f2056a679f3449  formal/SetX3N.lean
799185d61c77913e69e52461294be2a3d8fefe5622b415584906191ae244b3ba  formal/SetX3O.lean
f321bbde705688d380d2addeac3d49e92f434e73db9cf0fa93f8f4d63882f1bb  formal/SetX3P.lean
b1ad463b2c1b6d441e5071c1f75517cc0dbe0721a38245396942af304bc70a35  formal/SetX4A.lean
06b577af284f8cfe72dcac9fbd68256d3ee5c4da0052c54287bd1db83313e108  formal/SetX4B.lean
27b1b3028293f4b0ab0d9c35e96c0e0eba174cc38d5bead1396a986ad11fe19e  formal/SetX4C.lean
bc385ea51c92c2e189906ccfaa69b27ba8dc5b22bb48551f3e936e18a0b3f7cd  formal/SetX4D.lean
198fa2dbff3faf5a835ceee503c66e5c1f4070b15dacce3fd76f6708869aac9a  formal/SetX4E.lean
6cf60bf398a44377bad4a18341d93319ae6921873917c69f284d15048fa1ad65  formal/SetX4F.lean
cc19a524f5b2aea9a63636d6739a587a6d1f42cb162188c5ce08864c433da676  formal/SetX4G.lean
3972ee19c3e76f6eb598fb23a4c83fd077aa7a02c558b0405649406737b87674  formal/SetX4H.lean
4371f5ab943cdf10ff8211301f7b80f1ab477ce77c6e14a16d3de37926a1acf1  formal/SetX4I.lean
9b575e28467a8d48eb2645bc02a851b242cad01b84cd6907dea41ae639294243  formal/SetX4J.lean
8f7dc0990764f430f96532fa1ff9dbeeb64e92a0c5fd6231aadc8c9fd2099e89  formal/SetX4K.lean
58288515172e3f98e66a01771853449a67a4251f4ed3fc2011a4bb5f5e75a268  formal/SetX4L.lean
57ad114257b43352e3f5b786bbeb576957450fe7b6e2abc3f38aa919b00787c5  formal/SetX4M.lean
5f0003dd1eea70052523af5b708366c6a8c3651ea0e7af71ce1ff725408b563a  formal/SetX4N.lean
e3d8f56ad7dcd86bc4553ca34f333406ec16764bd499b8163d7635429dee7b8e  formal/SetX4O.lean
b5e08aeccaebb0b31caf8e0c70219a9094ce75f9768dc8351127c30362bdc9ac  formal/SetX4P.lean
3f87059d6db74cbac8fa9703ccc1fb8a25f7d02e3db828816d89ab9073f44f17  formal/SetX5A.lean
ae8226388c5c3c38e53e37e45c49a9116e5ca3a3bda13fd92e5e85c853e36de9  formal/SetX5B.lean
8a4a4008a276b489f390d698a8f22bfe406121fe288306345ccb5b379a60d2e6  formal/SetX5C.lean
90287547728cca2d02a2abff11a391bdf5d1b2b85b9f75f8d1f8bf692fc62e42  formal/SetX5D.lean
1f917f6c2fdc5a26893ca86ec798fc125a2a93e17383ed19524905a1292f5814  formal/SetX5E.lean
24a44d2fa860d09189a559ebc99f6224cd3e47ad1668127dc0d3f014aa39a8b9  formal/SetX5F.lean
040e3801408842fa692347c7aac5ac3293852f934aef0f9809e2634aae1bbd51  formal/SetX5G.lean
3a3ba6e9a50885bbaae2ff212646d4f30106ba69c989bffb608a631352edf3ad  formal/SetX5H.lean
b8264fda8384ae676f6ff285646b2b2d78f2e3da5809c79cdc206b736e2ae7f3  formal/SetX5I.lean
cb90be423f70b0f8cda6903565d95f9d326777234794c12f97fb51b818de584a  formal/SetX5J.lean
ead65ac42605fd4dc07358bbbc3c57919498b428f59afd958858cc762f579a02  formal/SetX5K.lean
1127f9c3e316c5d3ff600d7dd74e9a5a4c10a101ccb5ca5ff94e18a1309c16b0  formal/SetX5L.lean
202a8308f2e65fd7f8200ecc318316ec4c1920722c9ffd76ab019527032d0a25  formal/SetX5M.lean
6acb17eb87b4c4e5c0f769a1a1ac26381da05c2c532abdf11df5ffcb2715ef26  formal/SetX5N.lean
414ab56464f8ef817bf2ac95b951c27374f5f92e0d689becc58175ce926c0f99  formal/SetX5O.lean
c6b6c8c6465836d4870db76f1285e939c4855087feba6c8a768e7c067b6b850c  formal/SetX5P.lean
cadbb5a177165e42e707d9b320539a005c0b4b33a6003f19df74e9efd98664e4  formal/SetX6A.lean
adb1d917ace0f069f1cdb64eecd65aefc3fd701b5b211d73389a47c66e6c75cc  formal/SetX6B.lean
98f705e150946c7a1a994cd08dcf1781ba6a2fcb6d442138c6740149bd90a2f0  formal/SetX6C.lean
aa69033eb1321696b1d0aac2c358356ee5a89f8037ba6759e084be65608b2870  formal/SetX6D.lean
1aac88a826579cb9fa90713244fc90d7ac37d864d4b4a30f5ab06b80e503c318  formal/SetX6E.lean
cd06bdb91884932d6e902d7c27f261cda63dd3d75c73a3a5de00fef4882e4283  formal/SetX6F.lean
e234b5a33c8dff8115ebbc56c61e3578bb57534f11af35af36a2b0b1820d94fc  formal/SetX6G.lean
724b6f5ed06a83ae3a32210bfe420e870653cdc2cc6d45ec10078f26f8ac60fa  formal/SetX6H.lean
624ce742adbdcbf054454efb2a901c1bda1b1ef611acf6537d532d7a0c3fe7b1  formal/SetX6I.lean
176cd9d7b1394d88ac437abe2535eddee530d0d195f8bd144b3f879890dff6b4  formal/SetX6J.lean
a2e9fb217f97f4d8f3a39f133e19527e25d9580fa17f184901b30f6ff85522d0  formal/SetX6K.lean
c39b89385ab192f3eb30aa75f35cda81223718b94e447456adf60f71257d13e0  formal/SetX6L.lean
ff330d734b0cc462d5c6f7b95f7a6b5b08ee920095676c18870da6a7a5ffa495  formal/SetX6M.lean
abe356fa393dd716a209597778b217c622ce84a0c5b46d10ee6ccfeaf490426f  formal/SetX6N.lean
90c21846ff58738a99de0b18783051ab66535d15e9e81769ef1134e4835f4e88  formal/SetX6O.lean
838a6c184257a38a5c08ee896b58ee2ba4837001154f46156efc83f8eb68fe0a  formal/SetX6P.lean
42b0f952c24363c31ac7f8fe6d529384a185468dd0053fdae724a0a6ddcd4160  formal/SetX7A.lean
6b8e8475ba76c2b52522544d60ca8c43bba32aa554c4ada592e98a6a55668589  formal/SetX7B.lean
0a76d377b115b71571362cd9faf19dc1cd0330ded38277012a4b23864e12bc5a  formal/SetX7C.lean
7daffb01643a29546c45b15f8fd83c313ad5998f582276cfe67119e1d5b43ab8  formal/SetX7D.lean
5d43c2079c5781bb7783c5ceb4b806998cd0161a622cd45a8d3fccdbf4596380  formal/SetX7E.lean
22bb95dfea00d46be880d8b2555f7208f245c56b099e4260e2c61ba5955696a3  formal/SetX7F.lean
6b4a2c30e741edeb53a9df54a6806af4c5998ede91fd14ee3f1235ebc239ab1c  formal/SetX7G.lean
4a30eb3e35a0598e8c63f9c5094f52d46c77f54d08983baacda4fd526b44ab8c  formal/SetX7H.lean
d13321023350a493e7a41d00661263d6ed6993959a4e7f74b221e8cb66c3e88b  formal/SetX7I.lean
5d2f907606fdfc2a6359f5f4cde4e1e28e752e39ea1c65bdbf7c86c5f330e596  formal/SetX7J.lean
d6ae71e98b87dbfdbfad0ffe4b0f1cca1c30bc1e75fa95dfa3f72a6c3d43db2b  formal/SetX7K.lean
18bb07223356878a87262c4c910ae78dbfbec39c596948e2dd9daf52f680b1b6  formal/SetX7L.lean
55fa0a08b5733da2af89958e760a3ffa0b0aec247bbeaf91b35fb6b578470dd8  formal/SetX7M.lean
b0d92dd3c3103b4c22b642a3de3611506bf943af287c6c4b5845ffa01f75eb1c  formal/SetX7N.lean
446a62e196e9bda70da2b4061c3369737d884e69432e7fb57317524d8855fc10  formal/SetX7O.lean
cfe673ba9ad829223902f87904390560a5ffd9bc0b78d99f04e3aac23a02a9a1  formal/SetX7P.lean
c2cdec3a72ff432cc12ee0425ff0d82fb7977d4f88e9aa695fe9f2705e269a04  formal/SetX7Q.lean
c46f9fcfa34e2ee8b83e904ed0f0553662de43e58318a23fae077a0f5d423308  formal/SetX7R.lean
324820831a15827e983dd093a9edc9f0852b64789b154e31bc0669fa34741651  formal/SetX7S.lean
9dc088481e7f110bc9ab065a73eb8501dd7584b189e68e5777823145ae9859a5  formal/SetX8A.lean
2bbeaee6821e05e67e7169bd94e08569a52951f2372f3e66a232132e951f7395  formal/SetX8B.lean
c09c768756d8e37c07a1af2a0be9b72d2d17982c91326187e581ea606c1249fe  formal/SetX8C.lean
709641150b94f9b971c31c30ecf0a11cc295c20925ab49b70f22d9f864c09278  formal/SetX8D.lean
80a74f52a25cbac8b285e8a913ce15a1b8e1a846b8d533508cc1e996bfa811b8  formal/SetX8E.lean
67f6a9f64315f3c20404fca12ff5e788fd56a22f4b3f6276659119c2a8c0399b  formal/SetX8F.lean
cdc508dd64a57c561b90336e5405291d5b4cd8e19cea1dede0be74c1b51d87db  formal/SetX8G.lean
9df05c2e2610a89b277ad7d4dc45b24b1b2960d4da20ad795190ac53b74f7e31  formal/SetX8H.lean
6d42e7bc1b668e9d81504275bd92d921cc9c1989ff922db9b90d0e6e4ed5e4b3  formal/SetX8I.lean
7e83986c1a5c05eeed5065bec4b02e721a0b8bffda9852c181532819a38dd3b0  formal/SetX8J.lean
2db6e0b64082103bfc848e4f00b74e82681e5fdd2cba40d8fe0d669fafe79266  formal/SetX8K.lean
af41a4652bce9174ef11a568ae38fd26c68b7347969baa571021789fc06fff2b  formal/SetX8L.lean
bf5d9c8f6f3bcfd156c8f5541ab446f7fcb14ebb0d545eaf29a687fcc5b930e6  formal/SetX8M.lean
f6223dd0bd94ed3bb14788909752cd8a94800893a7fea93d1a5583ec3a96a834  formal/SetX8N.lean
c07cfa9b6555b472eabcb5298e7c41d4ea4b26dd3ae3b681897fd5219743640d  formal/SetX8O.lean
dac458b37f3c6a18f86eed0dfc31212075c6bc489da8bb3d44cc7a17f0c2f090  formal/SetX8P.lean
d65481c373632b3ab952eef73f6adcc98f6e5a01fb165932cd48d23f20275a16  formal/SetX8Q.lean
7b4b1d8da5ce063fb422ed285e3443e0a4dba993413739a31617b05c3fb01dc8  formal/SharedEnd9.lean
6d317ff7ac86bc63a7399675fce6fcfcf01df10716fc000152b89759380490a0  formal/SharedFlight9.lean
0572efde71c88141a84b0790b0a8b7be4d1523d8b00f5f0d29e7bdd12b321300  formal/SharedHit9.lean
634ca8baf0b055175fbe68a2c1a3c72c16109bb67cd775593565e0d4e60d41af  formal/SharedRows9.lean
8ace8438739fcc4424668202aaee26972329e1bd1d1d683e17e82704b83d5d48  formal/Sharp9.lean
2d14f79ce21d0cbc7d74e159abc16f79c9ff287ae9cb2ebd761f210940027ffb  formal/ShootGluing.lean
5e79840d547faffe78a3462a670ef07797fd424ff8acd7d8c11cca6169b3f297  formal/Shooting.lean
5cd44ca630717f9db087fb3eeb228ff6dd7e7ff5dfddb6254a8bbe7d76179ab5  formal/Slab.lean
1f7031ca841d741d94f2dbb390d7ffcd37f54f0a2c12605497c99cb6ec1b6728  formal/Speed9.lean
8f621281ccf9010988c2b18a1b6b8bf3a3ea74f83c7f520269fedfb2e00a4897  formal/StatementTwelve.lean
ee13f39ca596ff5e986442ddd1190000445b1080bdc953811ebc9044465472fd  formal/StepSigns.lean
ec98c69ec171b1af216c1c53821f78730f5740556e79c3230d83233599dd90d1  formal/Stitch.lean
a075e0b10f143f44eb9601d526089938f6b370fd110d31b67ac32f6609136045  formal/Stress9.lean
78b74b904277cb565dd53b70cbd8f3bcb62d6162b6da8a9dcc8dd2c0b4f1b0d2  formal/StressTen.lean
b07e1422733b5a1e420b748d03b1b68705fb9c60239357de329602a4f58814f1  formal/Strip9.lean
903eaffe270f2dcfebdf0094ee5cf610b902ff1d988c08022f7ce8d96359540b  formal/StripMap8.lean
1b7b05b7c7bdda70af73b7c6e37d3d64a4b3e7195d6cf724574bb65d8488d16a  formal/SweepTwelve.lean
4175745c7384d834d07d645fc89b97a6e1d0b2cf4dbdbae0e315a43e81479b51  formal/SyncTwelve.lean
06d39fd5e8ab8039e9c6888c98e7b11faf2efaf2013952bb5a0be53d37599830  formal/Terminal9.lean
e3b9d6b531920e3845b8a1663ab009d3b6d78aa78da1909fbf5c7b7ad534e674  formal/TestTenA.lean
e3808f3963cbf58da15922fad3b7976a78617d14e7b43f4d09f6a323ea4801f2  formal/TestTenB.lean
8f5e00695dd552a7fc09b22436b199aab495e0ac4d0a4f53a5e28e3b88b96d0a  formal/TestTenC.lean
bb6ebc943359b774b37cb0dcc62c73aa62efe663cdae5f7af7c14a8c6afadcca  formal/TestTenD.lean
9d5b10ae6651c07059138373a73bbedc6d8c326ff2421fe5f6658ec6f2922ecc  formal/TestTenE.lean
c3824d3e0e0c0a485cee044b9ec38c813f2ecdd055e5bba262da8e79ddd00fed  formal/TestTenF.lean
61675967b260c5f3d0c09a02a5e51a0b4799040898322ce67b77d995b7d037c8  formal/TestTenG.lean
8366ad0b021bd5e78d389aeb27fe04c5f5b911c2f7bc43641b14d9099304f25e  formal/TestTenH.lean
ea8002c3cff305a6616692ddcb125b529de2868cfddf9c59b9e1b25fcbe555ad  formal/TestTenI.lean
d958fb973be3819e4f7f72205a7104bc6042a6b70defcc8af7337be7739ef9f2  formal/TestTenJ.lean
1211ff8bc35364b7e8fb905fe3adb5bf70772011bbdae239e3e1e839cf4bf635  formal/TestTenK.lean
ce400727f0473e4735003753974b1d5d98bd315a422d9d9f797971c93bae016a  formal/TestTenL.lean
d29b94a4fbdcfa1c253c4982207dbc23f46fc30dff763c2c3e774993abe03dc5  formal/TestTenM.lean
262617facfb1b25ed54d6f208aac98abe6e6a27236d13a004f22eb558a5c9c4d  formal/TestTenN.lean
1472110ba4ec539b20ba4da3d36240df25bff9daba48a46eee2ff83536ded92c  formal/TestTenO.lean
4fe4ac2ccbdbe2ab553623b83c94f1389b683e461cdfae2e73c2a185f6e70a7e  formal/TestTenP.lean
ad72bdb6f79bbd6bcb62cd45ff2e84a176ca234ab25fdd53bc154bf7223ac704  formal/TestTools.lean
d0e6a13f59e97973ddbc31bdf1d65d11fced44eb7dd49f6328cd90badcfa2f39  formal/TestX10A.lean
5800b73b1c32ee1ef510c828655ad8574f1b625ef5ff94bab6c5871fb07f45e6  formal/TestX10B.lean
1b6559ffdc10b320d3c98e9cc848e68a581a62f1976ab991fda9ec3404b05b8f  formal/TestX10C.lean
3181450402564375e0ba21c3c73e774aa70f93d789099d054991849f4e6df8e7  formal/TestX10D.lean
a5b3c7a8d0ec0ed226c7b4f396fef5f33ebae21dccce9d0200bc558e078756a8  formal/TestX10E.lean
91fa297bc5105422bf97a21bc190cde8204ea209c1cf5eda1719e929b7fc285c  formal/TestX10F.lean
b5f4edb233f20ffda911fe8332c228041a77c865e997fba64740c492128d4f04  formal/TestX10G.lean
adf279cde6eaa0b2b8f199f8aec2aaa91f8fda59c80493bf9f1b6270ed81075a  formal/TestX10H.lean
4fc6a54b7a3284746ae6debab856e90ecd8d525aa8fb5c0802539bb0f1499d67  formal/TestX10I.lean
1f9e108785c73c2fa04b52494071e3202a1a9cbea1b202932a97e53c12c9808b  formal/TestX10J.lean
03838aa55e92cef01b39e1e63b4e25f899b8c5de75521975ac0cf0730cb2e815  formal/TestX10K.lean
5ec8bba3058a243f142f44c39db3d8873802557840ed49d3f1a497c13de05550  formal/TestX10L.lean
54f131d26dd3c3f3cb77874644a6f1f7ce12eec21545d1b32b92faa807046e02  formal/TestX10M.lean
781da4ca33de7fe41357c7294c6e46e4f595203b8242d41ffdda6bda2f3f6206  formal/TestX10N.lean
c51df1ef38f6ba9f8b70fa82c1a22385f67c6e0d51613b21dd109e27460394b4  formal/TestX10O.lean
71ce3e42cc5b2b84155e42a47d0bf7b1602028c0b2bd99bfb834f2db8e9858f3  formal/TestX10P.lean
44d56a02f8d84122fd3c40d34243140f6a8dc087bf3de8f3cfdf4600c83505e4  formal/TestX11A.lean
7c84db1d82514be1fa6dd1068572e00650864981b6665f735316feb439e4fc2f  formal/TestX11B.lean
285c32e33fd3fa8a48a6afd942c0f1d47ee61c2209a9346ea73298d6690f5bd3  formal/TestX11C.lean
89568ff20311ec0b5676a077cf37625666a667a05386e78ab4c0b351671c7319  formal/TestX11D.lean
c4e48b7527135af0c4b3be8bfbcffdd9849fa82769bba4fe468fb1b53da4e005  formal/TestX11E.lean
63c85689be2d66116747ecb5c06c9457b1770cbf83fa6b3a1fdc1ddf8e00cff8  formal/TestX11F.lean
4efe9c5a0ef8b46a46589d7975be89eb8efe1d2f01cafa333d9c85694eda4e3a  formal/TestX11G.lean
091a3a3ec9923f62437d6f0d4b2ce26605be0124e70afad261f55d86a941ebb0  formal/TestX11H.lean
be60285e1655aea6f270b0acefd25217095d59204d2bd37f45ad4a0f76dcc7ae  formal/TestX11I.lean
210a5098c3381c0f1741ff67f20af2b2e3e074193226528af9ca558fc42c02f8  formal/TestX11J.lean
3eea82db6a9e9f656b7cbdb84678e521d6b86c7b2bfd4311da01825bfc1e2c27  formal/TestX11K.lean
d42d289e169850fa01736594ed6adb633660723139888d14437f26a9c7914fe8  formal/TestX11L.lean
786a5596b5838de43f931b5f76544b41ddbe067e797a2634f27ef5f640a795a7  formal/TestX11M.lean
d1e9315b84a664807d80e3e841bb757251d3143f1c54a593cb482a3fa7dd3b4c  formal/TestX11N.lean
adc9e7b7b07051865102855eee4c15ab57526d18842052f23acee58167864510  formal/TestX11O.lean
21157def66c7af4140102c64a62311794fc4f80c37afdb74cd8665de6cdbd331  formal/TestX11P.lean
f15a2dd921dd4596923965fa3c7d8833feec39d525bf280de6aaaf38b30b0c54  formal/TestX12A.lean
4c25a917faf8a37bf545603b7741f47927d52bb5ab580204f30d7a6559dd4fee  formal/TestX12B.lean
834fe7fb01f2ec753774a0b586d3964a09656dd42195ab576d453ec2f47a1850  formal/TestX12C.lean
4366f169d6d119e504e168cc37780c40cf983f6907232303ae5df41afce870c3  formal/TestX12D.lean
8ffdbf3333cf6dc455a801ec3be302283620cf2096481f596e47a3b60c444ff1  formal/TestX12E.lean
67360d72613d80d9b56b5ef68fe79c062cd9ae45b246cfeae3ed8dc399d49eed  formal/TestX12F.lean
3c7e1dd86fafe4d8f49e296e223fa301efc7f4baaf806e954bef59fff9386598  formal/TestX12G.lean
6c54bbcb584e0cf2714af79199696e2f82af1debceea2eee51eecc9fc2beed19  formal/TestX12H.lean
b5342d51aed01981dd162d4c922b7624018fb1393e505bf4ca520c79d3f6796e  formal/TestX12I.lean
b6160208f2d4afa824e1f223e4acefc6610e823d27b87c37c66828be39734098  formal/TestX12J.lean
e50c2618b7be2bf300fbc7c0a1be5cf5458e1ada65634194d1b4d80256f89f14  formal/TestX12K.lean
2f8a6dd4e588a751f79213f6d4368b2fa33e310e90f9ece616274fef27cd4270  formal/TestX12L.lean
8194a12e7fa691c32cba54ee42ada4e9860948bc0663d2cff88c6cb300ee73ea  formal/TestX12M.lean
b506c433a0f692958aacf361d8861fd3bfaca2d4f484527cc9ca6da9b74b6b69  formal/TestX12N.lean
dbd16ed9e7c7b3874236d349503f35166705e1e7a669fd08d75a5350235c2a41  formal/TestX12O.lean
69742d0d6cda67c44de2d69afcde1617b47ce9e3138864a63163fb3fb20e90ac  formal/TestX12P.lean
29e0f5a737ea9f0e9bf677441e62fedbeb08ae0c130ddbb4e9ac010ec9721210  formal/TestX13A.lean
c70d95fe8215f3f487323f8a7cea57953c510aa2cff5f210823d9b987c0f8f05  formal/TestX13B.lean
d3e19e4231e5d1132d16c063d8bee66bb4123c1bd95e41223d94e9a1549d25d3  formal/TestX13C.lean
960e9ffddff6125718ec394be39f20eafaded79d4cb4b67b2ee4f1921bbfd592  formal/TestX13D.lean
c3550ea5e23a6766dcb5b7d2b7b769c213fa0900f00902e210bde76afea4cf69  formal/TestX13E.lean
68a9ae5c3ee7878fc22c887d17954d8d4529027a710e099802fa1ba6783050b8  formal/TestX13F.lean
75a00822bea9083ae703f73b6b3b8b0e1a2d87d4d7f459aed8926c4846ad6825  formal/TestX13G.lean
ef7f9a4b22dc831e0a6e57843dc12b5f00aa5e2671764b85f2b16822fb896dce  formal/TestX13H.lean
f05d007fc13f4b46ba680cc9710aea165c3969fb6845964bb6d37f23c2cc60e5  formal/TestX13I.lean
a7b3d898d3310a9160407c7c2b2c927e40780f9e91ff7f85a685512866129264  formal/TestX13J.lean
b6e19473239568a4d169a39b59390915342113f235b7c43c36a1d5e06ec12f36  formal/TestX13K.lean
adf997691e6fc80edbc39348da84b364feb0c2d5c773a6e1f4d78da886a5c90d  formal/TestX13L.lean
695c6dc09fb857b30dd4bed3d7b6f63ad61f692d24670d80d7aaf2750dd856bc  formal/TestX13M.lean
e0760ab17e92988ba3e8f2ae5bd1c33f4a5f713cf61715bfee20d0a5dc304e7b  formal/TestX13N.lean
6c8c4b687bee845b5349a28ee8ee719079ae9979587cccb47851a9c2fcd77dcb  formal/TestX13O.lean
ba2e73cff8915da3855799d7cf7cfe5019a7387721c199f34348ba1308332910  formal/TestX13P.lean
5f3fdb0b402aa10cb5a91c1b1d77998b1111867d118dcef3d9fdac8aa2c4d778  formal/TestX14A.lean
24090bfa331c590a45f4ab7584fd6dcfa178a9622565f4dcd4bd784dcd3b41de  formal/TestX14B.lean
915aedc2f7b410ce167aa4b2c3308d6f4267d79d0ca187512305bafc7a7cfe2d  formal/TestX14C.lean
22b4d816a2025d80d6ce47728ed20f4b2d6f003357f86dbe357446be24bf3275  formal/TestX14D.lean
c5f87de908b6e0f8e6e6e9fe386f0106e600866aec85d0eee7d201e280b5b78b  formal/TestX14E.lean
a4d01e8571b9f3bbb96d41553561d52040e9735a88058e52a9d23bf43e413a78  formal/TestX14F.lean
4142cbb3846b72c15660caf1d65e5cce1cb8b2b39dc90a090f63ac17eb18332c  formal/TestX14G.lean
3a5f1870e653c86b8f11dc6ad75bd56be3cd2cd92dccc24ce432fe9c2458857e  formal/TestX14H.lean
f4127b32aeb51d5cd3c623d3c036ad54d2e696f5a55ffa012b3c1a210749cbf3  formal/TestX14I.lean
90172a0b008791f173a53e5108e1b4a148a6961f0fcb17f4e6c7eed7805500a8  formal/TestX14J.lean
545507b3d9f5da2d4a9c259d7fbd0ed287c5e8c6ffdbd057d0fb03c881cc9656  formal/TestX14K.lean
385233ea4e3daced89f7ea4bc0bb16bf65b1a57bb9e7efaa5d1f02b84a43a226  formal/TestX14L.lean
773b394a9a9245a90451f8643367639b9a54aa0347cba554069cf41441ac5188  formal/TestX14M.lean
0cc32667699b259406291ed6b457adaa61e58f9b27d262777e03811f213cb330  formal/TestX14N.lean
fae3657b7dfcc65fd9a88d3e12b1e3b9ccc34d72c0650a4119de54d1f8b1795c  formal/TestX14O.lean
054ea0b2014ec69d363116be67a15acc4e269c4df5f48692c25d167e5429fdd7  formal/TestX14P.lean
c9cf08c6c2f85672686ddfadae73b1e08c1a1d74544934554e36725513b02b03  formal/TestX15A.lean
723c329f7279eb009e0b3101e3e40994da96e31a2a70541dd3f2ad481b7097d6  formal/TestX15B.lean
8bff633bf4079b9d7d70d7cf268221bab8d00aef9888d262df8c05065d7f7350  formal/TestX15C.lean
74b58d25e81b6222e44dec5551f196fe783f5388907dd506f614d4f5e888c3d0  formal/TestX15D.lean
ad97448b830b5d01939be74bcf04aa97429145f787580bd7b9e361f5d2bdcba0  formal/TestX15E.lean
5f2c9ba9e5cb70b07f37f8d9482bdae0ea8136f0bcd02410163b6a7641c3f026  formal/TestX15F.lean
b53b910c116246d04f8780498c06dad7dda077efe25e7b1f29508da58334af31  formal/TestX15G.lean
6e6e00cadf35d1261d0c17595dc1c09e7a4d698a63fd8857d38469f91c086816  formal/TestX15H.lean
f75bda1278c0c205e50ba40dbac026dd893de4a4d6c226d9a063ad2e467f2892  formal/TestX15I.lean
31ab43b96fedd4dc28964fc8868b62812aeb30cdcb865faca83f65f5134706a9  formal/TestX15J.lean
4437f232520d4d9d983988f6af3e2e70f84d4e3aac72120db37fb61bb9f3d2be  formal/TestX15K.lean
ccb778a3095dc63d4dab68091d407d0329eb7f48032e06fc6fe69395b3947869  formal/TestX15L.lean
998388800073bc8d96f256678658bdd4bdcc1dac3c6d948f258c9df62f6cb9e8  formal/TestX15M.lean
ce26210538a9a274a125a7c91c54fd81d86e836f3c2dbcd3c2d136df3e5322f7  formal/TestX15N.lean
7ee98b1a2feb7b008e57a5c8b3a81a50b43757b93f004ee78990835311d08208  formal/TestX15O.lean
c09045663dc20f7f60c0a6f368e286e22e7aff608b719bc02e99391554674924  formal/TestX15P.lean
c3bca4b87ef1e0e067b6da124fcbc61d477171e191289acaaaae574772bc8e33  formal/TestX16A.lean
f5752aeb5086410a36309bbdc8734e830643acef096288d03af696156040deb1  formal/TestX16B.lean
a10849fcfb8fc8212583e6eadd17ece56c8d8577de0a28ff92caa7bb508fae42  formal/TestX16C.lean
5e9b083a8227eeb68c132fe4aae4f6365cfa90f6fe479e286c554c680aa23f05  formal/TestX16D.lean
6fd43b301994acbfcb73d32fd5e32b16769e3763e27338a23985fa72534198dd  formal/TestX16E.lean
212afbcbae1eb5fed37fed03b68f644b6c1e0ffbfd177dee8cc92a2c86edf378  formal/TestX16F.lean
a912215ef653c15b64d9b9fa21cc50c0e3be6e04bca7a62f19f1a37d81cc9123  formal/TestX16G.lean
a8c08b884e337fb0ea0363d964ad00ef84c66162c1fdd599761c736f3ee26a70  formal/TestX16H.lean
ec95a36c2e4f29517ebd0be3476073100d8e812a2240ae742061a7d622480c28  formal/TestX16I.lean
6e520cd360a3a11926418a18d003de2ea51726ba37f1812d2c03ebab922319a7  formal/TestX16J.lean
544a8f4021c25d8157159d73c86f72db01bfcce2f989e04d898074d9f1c4adfc  formal/TestX16K.lean
8fff4592c7b93a94268d6fce7b61a0d0b79f910bc2a88c4fb8a16621770e1058  formal/TestX16L.lean
d0fc77d8f210b1d1828cbbb38195f086c1434506e0019cbb96b952d1ccb2a500  formal/TestX16M.lean
30aaf27b6196ecd528be1909a37f756bf00fd67628213befd32244b8a4a0ebaa  formal/TestX16N.lean
230686c131543fca61f77f35672ce5213d6703f2b77c09c4a5be99bb4537bb8d  formal/TestX16O.lean
d19255efad787ebd83468e3a593ba5dabcdd2c7fb37d80c378dd7929151285ad  formal/TestX16P.lean
3fb47f7ab8e9bac4f66918efdbae4d223b43e0e72b87f15f85805d42e409e252  formal/TestX17A.lean
55f6a4457319b58bb7a888b75c4472e63803761929ebd4e418b5153fd7b5d86a  formal/TestX17B.lean
99495ec8d82e06a686542e686fd8b2995b959cf1eb2e18782383ea2d5b9f4c9b  formal/TestX17C.lean
c53bcf741db8d88bb0547151bfa98a6da572c6f0e1a6b36b5fa75f7c74d3eb3d  formal/TestX17D.lean
31dea763fd3775a41949b53acf19c86e34ff435745799b7068ad34cc2c805b3f  formal/TestX17E.lean
364b4dfe432d3909795c180a27203972b36a722a6dcec29415583c3486b77cb0  formal/TestX17F.lean
107cf0fdc1662c1dcddb96d2ac40dd4cea3fe6b6f6402b8cb10ee8916d145342  formal/TestX17G.lean
fd4024c8477db59c1e85f21e71bdd5108d40bb26bce3c9bf52f981a23582a47b  formal/TestX17H.lean
4605aed6b8a6ac45b6f09d4e313dbd70ee5a48f0e5da47c00b95cf627a68ff2e  formal/TestX17I.lean
7256190630422fe0f8d938ec8e0f16649ca29831c554f49ac1a5c1802f5168b8  formal/TestX17J.lean
847967b8e7a696525eec793c5753460dd0f34f44b1178829461f7cc58e17a88f  formal/TestX17K.lean
e4528e797d05fcf938b268ccb22e2e4cc5d6198cbe86d2bec9fd5179e830a980  formal/TestX17L.lean
87b02cfc14c494d9951dc5b451936928fbb195f6932dc8ad1d7a64f108511731  formal/TestX17M.lean
35fe1b213390c26cf0f4e189e476cdeeeda48e003b4743573b51a79b4392e04b  formal/TestX17N.lean
bd479687baad8b70696d7b917bc2c310a5e7833247a3f6dd5bad0bb0637a7aac  formal/TestX17O.lean
a28db7cafe2560d3795f842d2293542c248837bb448fd0c89df0ab118c1d0023  formal/TestX17P.lean
4aa703e5ff1b4dac83c3327a14775e185638b1b532c4785af997ac2aaa6a7364  formal/TestX18A.lean
8fc8c0f4f010cfba13fed036c3926ab78bfb13dbed08ffbf06ca9888d2074538  formal/TestX18B.lean
1aedcc3279c3037045f78be7eb28649897da96c032e454165d931f6550cd4999  formal/TestX18C.lean
bfcb8bde960362a645903839b1baa321afbca7f6663aacf5211f048eeaf22984  formal/TestX18D.lean
bc6785b1e1411c0fbf4ea4459dc7c8441eb8e2efe1b95209864e5968b8698110  formal/TestX18E.lean
9c54d2fe30011a8840e91c271dcaf20b36d4598b3c9dd148ab860cd554b6cbb4  formal/TestX18F.lean
8f2821656f95cab27765bc647b4b66a70c549a659d0b2a0e7e92db700f58114c  formal/TestX18G.lean
5c6b911a221e1b5be21935fdd93f12bfefd65cce75e4033b6a62343e6a1822c8  formal/TestX18H.lean
0722924f7a520be108961d9a7578a46cd5e8ada107fff0c16d2c9adfa6453414  formal/TestX18I.lean
c6010c869cfa36b3bb9108359ee172ff84cce2831de6d102beafaf689954315a  formal/TestX18J.lean
e26ffadbd69047a4fdf592e68dbdc1078a077cc20368ffd234c81f92be649ce7  formal/TestX18K.lean
68ffc24049911106d7aaa9321639918c845ac7a198ce3510db40f05ed4c2a043  formal/TestX18L.lean
0e62ca26be668aa7de598388fe7ddd2c1e5fb562db3a862c54a33a8f2e1920c7  formal/TestX18M.lean
48d1497312a4aa130193e1f33fd15a8b99bef75990abb69627706a2520213730  formal/TestX18N.lean
1e98df90ee2550e6eb862d8c50b80f4747f3dd9d651ab35056f4ceb36061614a  formal/TestX18O.lean
6c7420a78ad6a803a6f3606d1352638ebc7eb97e5427c0f68a9d91e6320d355e  formal/TestX18P.lean
df076d02f4ea4feaf3b30d699872a98cc81e89986015dbcbea8af2e96a61b4e7  formal/TestX19A.lean
8c13544fa6aa91b08c90a3717d9400cc4674dcf406cfac5f7f05a49f4837b8aa  formal/TestX19B.lean
ca0467afd6d85437395c64100b4eac80c80ae31ba237a32eb15491145c68c409  formal/TestX19C.lean
57897410d07b6ca1c39a4b97fe2682459d14cdf1f2a01378a329ae0365235da4  formal/TestX19D.lean
7b1a4577ebac6dadc5b89fe7540eb8eaecdbce4bc864715e8fec00ac4725f57f  formal/TestX19E.lean
ed525773275f6ca689dfa0354c5f9a4d6d29d36e060ed35cc7963ed5c18fc893  formal/TestX19F.lean
6bc14895d5c2dea27569a9929c29f50e39ee2b876ac80673fe1fe4d20e2d8da9  formal/TestX19G.lean
e423eae246d95ff68554a3da0a04f8bf38bbe8f941610308116bd37f1f9dd966  formal/TestX19H.lean
9ddfab0e9d4375a76673d6bcd0004787a45237122ad220ba6c6fbfa1716e2db6  formal/TestX19I.lean
4c584741a089096c914e8b389452e6f2f651f2b36c47b7dacbb4025a293d4604  formal/TestX19J.lean
73452afa03afa5cd5d3a682544116748acfcce6d5949a852ddd9a0740a03c489  formal/TestX19K.lean
f267968522470d24b81bf94d3372fcacb2f10769c4521891693aedf856a335b8  formal/TestX19L.lean
60f3246e1f73e78267810ca0c6ff90850f95eb55a12e99fa5500134203b6b0cd  formal/TestX19M.lean
ee0315257ceceb920377c36f9854324cca6cb7e189177726fb4c108043d8c6c4  formal/TestX19N.lean
aed47e2d7fade4c12d895763e5ee04b0592c7e6c6efebcbe0086e4f70badb364  formal/TestX19O.lean
c1c648f3685eff1539409fe0b5af90906d770dd4f222b59b5abf47a86b53bc9e  formal/TestX19P.lean
050d4fb881dc355cd321a2074d1582f59a8f68b1a4dc6d21d0d7ec5c363d115b  formal/TestX3A.lean
ca218f65d2c03a3c6a64aff6c7301fdd988f6a151bc4b7b1795ef60a2820d26d  formal/TestX3B.lean
0e842b5df650cd7352438f4b59ff4340e4adf2912c4c23c8eb6afa7624c127c5  formal/TestX3C.lean
113134b833ee8bb254cb386897971ded3c34af8dd76ddb61b2ed16e7236413fe  formal/TestX3D.lean
518c8ff9c1e0c46aa77aa2f58873185e5b8a6853e7b474e1d4226d5108425e75  formal/TestX3E.lean
623b50d7628b1d71e8f28af1026bf3d1e6d6de709d1f139e093dbdb484242dd6  formal/TestX3F.lean
ab83467b04ba2c4b4b36ad7ac24023834b8aa6d68e89084e8bb089294f42ff6e  formal/TestX3G.lean
cc5c40c22c5f8ae4247e27b2a42d05a30744a2f4404795d128fed57664235bd5  formal/TestX3H.lean
bd2b6fde70b51e7049fea5f45fda9c01a4d1d80f8583f231e104ccc084733cf1  formal/TestX3I.lean
7b589b9a50dc3db57f3df91a678edfee29a4c453f303ac3c0af26a146a74efd1  formal/TestX3J.lean
134e0b5893da22474a5adb3cc04eed6d55350766f28391957c5b12995041758f  formal/TestX3K.lean
0a274eae102349be07ab6dca868f5c5cf1430d73307dca02129269fd03b6f52d  formal/TestX3L.lean
3a214792f3926b34d1dc08d6a7b5482e9e19665e76a7a94db95ea1e75050d0c2  formal/TestX3M.lean
c305e7cc7dcc76130f899960dcde4da864da887180969df960f07d96e9dd758e  formal/TestX3N.lean
63c7cbf362a54939873098b2c54d295c1842f1296632902ae77b573cdda68ab4  formal/TestX3O.lean
13af766f750eab47ae24f8bcc16af75fca835f19f2ebbd71b90767fbafccfc5a  formal/TestX3P.lean
8ea76640d414c01274b976dc9901d92f07873793c7f16be4f5a4d79e7542c60f  formal/TestX4A.lean
64e75ea24c11fb497c483bcc67926dde915289c24833f8d4e8f50531bf597b64  formal/TestX4B.lean
c2e3aa3aa9bdec5ccb65fe224e3363ca9c782689f6b03afb4b931323315d0cd9  formal/TestX4C.lean
1a89147627a995de2b346233e7cb11f8c9eea7764c19b55465a31d28aa3d6c10  formal/TestX4D.lean
03ec3c8f09da538102173a8938e236b9c48229d9151a060c54d63b34f259760e  formal/TestX4E.lean
44c67f7aa3d58e3bc174fde03472a3f0f18b79199867eda95be1ab83eaf3e4af  formal/TestX4F.lean
d2cddf16e310f94e4d027fedd565b6aa6ca9e840bd792013af7a7f8843c0d0df  formal/TestX4G.lean
63692f2b17ea569e52a298c04c4868f6d64ba0919510dc2ec97f0d17a52a0b1e  formal/TestX4H.lean
743c63bd2dfec6d9fcf9d5e78898dbf086cbc73e8da2f8e3b7d2ac15e12e27af  formal/TestX4I.lean
3d7e36439384ebbed5504f746d070e4a8c2207fcca34aeafaec181791b6885cd  formal/TestX4J.lean
5b6ab57dbacd1a21f14a527ddb6ff2d535d5d958d01240d8a2a5488ef84c4c72  formal/TestX4K.lean
efbd0dbbb4bc126668e6cef185dc90de5f83c87960dd0febbe3cf16ef85edcf9  formal/TestX4L.lean
f3bbe835e64d9fa58e7a0d8ae70eb2bf5b28d93da358dcfd8ac6e21ad16fcb59  formal/TestX4M.lean
e144c7f10ff2ed8c995f90ae46a3bce972e3841b9304f3b2308ceb23258ea132  formal/TestX4N.lean
59658bc4070d1e416712b49aef33fe79210c56f81571e44850fd3b6c35a01c1c  formal/TestX4O.lean
3b0719b45c047fabc65167b773a8ff406c4635e764d362e83684c7dd3f083aa1  formal/TestX4P.lean
a232de4e4ea33a918d642d5928a2acac1cee2f35501cf6f78aa7a865e9e479d7  formal/TestX5A.lean
d03eda74edf3219f4087f025787b896bc0f608a11c507d62b0c4824e682a6a25  formal/TestX5B.lean
b9f955b5dca9010dbfbfc5296d128bc9852559d56555f2c4198f3c4850e75110  formal/TestX5C.lean
1c2132d971544b83bc69f67af19afcc0600b88824631ea11c366e4cc46c9a988  formal/TestX5D.lean
9921cfdc10d525689ffe832054641ec0b1253a943673de9a8161fe15c1e77c83  formal/TestX5E.lean
5073aaf2ce1df68383e943e9b03537d76dc2b00dd627a1daad4850eb952af1d8  formal/TestX5F.lean
ba542137a4c945ad9fd22f00e4f245014192320de7a3f12d17be402ad39c54d4  formal/TestX5G.lean
05137055eb51bf45b7258cd5fb8099171f378d6eb21460adec24423f4fc1840d  formal/TestX5H.lean
c03c8bbc39352dfd0ef1af99268474e27a195fd1f54bcafdf6c453e308125974  formal/TestX5I.lean
f2ea8a928669b3e3bebabaa076a388628feedda340d8706da38785aa552a554c  formal/TestX5J.lean
e3d7f864677983c1e0e458e1b0cb9f55560f592b8ca9e22c91e385c93ad571be  formal/TestX5K.lean
31e104b01d190aacfec0fcc9ce5e0b1bde70f645cbe561cccb1aaeef1f432056  formal/TestX5L.lean
1681a055334782dd6cfd68fb7e045e05e001173126c9cab996146a823ccc49d2  formal/TestX5M.lean
dd2c93c0e3e8bd8916e39451dc392e5157fc90c0c30f9a71062531d1196bd75c  formal/TestX5N.lean
cf4273e62b68b9d9607aeb4e0706ee4e30047a2fd736e4cefd4a5ca70ce4c234  formal/TestX5O.lean
7a4f7333705948d7c5756d9e071ccbd95b6f0a44483c042cbdf1282632423000  formal/TestX5P.lean
bb57559de60cb8b908e87ab79299f486add6a2f0ca54174e1cbbdca2481ad45e  formal/TestX6A.lean
4b7c807f7c351b2cb431934a9670a110c0e9c7c775f887f000f6e82df2cae319  formal/TestX6B.lean
2a0b9525a31f435e75c25368ec3165a4f17f956a767891a9857b4e0fd55b2db4  formal/TestX6C.lean
a8a6e0f011c2f5fe525d18893e10212d7bb78435271c365ff231eadf339c88bb  formal/TestX6D.lean
1f8551e8dab369b32252a4103f8f1ac1ff86c251d7963ab2efddcf7ca4466297  formal/TestX6E.lean
53b1e5e4df8d7bde38c303962b8d6724e93bc99e51ea2d5f4c823f185c82cf56  formal/TestX6F.lean
7c551713f9230f6b326e6949993b6fc415323c1728959953fbf19f1f8ba99f4e  formal/TestX6G.lean
d04372b23c5c7d027011d6171178893611c9626404c7311db709ed26ba7cfd15  formal/TestX6H.lean
2343c8104964cb15e8a685638d415bece41a81535bb221f43e3b11a0c2ca13be  formal/TestX6I.lean
c039950d2d4213932f9b93d316f28b606a6bfc02e7a2138e80d7c86f61523454  formal/TestX6J.lean
111e0a6cdf75ffec63082605e582afc6b83d1ffdaa691f48094205fd145d66d8  formal/TestX6K.lean
c97cf3afd005921ac7b2151aeb811dce2a91a5c556577f52cfe524d3a886287a  formal/TestX6L.lean
9debde3dba0a446f8af0c1025477f598acfd22700320ebe0bc03b9ad008cc3eb  formal/TestX6M.lean
320dd1241241722e395f469431ce806305dae76985a1477debe30913cac5d312  formal/TestX6N.lean
8edfb29db0e0d76ed2e8ef328cc54d59d0a86733eb5b3a7687f9e9fe405fae79  formal/TestX6O.lean
1dd53c9c6c5a5f3adc5b520494f576ef93d12c9bf959568dba5750561ff7c7c1  formal/TestX6P.lean
68497483d33817a44ac323c31887cef194995d188b9e9759feeda4be284282bd  formal/TestX7A.lean
6c92c4b88deca98798ab622f879c9ee39ec4c6524c6a0856053c3019ce6a3509  formal/TestX7B.lean
375163601e8a4307765354ee0a1aa7e20565f8cd45a149e28968e8015ffe260f  formal/TestX7C.lean
015a476d2922c308edcc96c9c476760cea44ac7209ede1163a5e83169d2dd769  formal/TestX7D.lean
a5ef810d6995f3eff1981e42a8824e998e73a5a63add202e0bb31d4224a777f7  formal/TestX7E.lean
12d0baee15e420c1dcdce805e03588e9aa96a8cbeaa364e032530434e86281cf  formal/TestX7F.lean
ef7ad3ca7341ce7a5e935876a4089c3d770a2d072b877624640e2d96de268356  formal/TestX7G.lean
c4018e988a1ccc7bf0f9896589da91e6f6e77b5ddf6055832820bad321597739  formal/TestX7H.lean
d44749e79c6d1a1f954612e84c31993961673761005a9e14083c56397b88756c  formal/TestX7I.lean
1020f26b767044e53877b7337b308d60dbaa1af6272bef06d063085e6703a587  formal/TestX7J.lean
d76cb64bddd415d4a7d3085300a781f78b140971e5373b78b44a59179a4d3142  formal/TestX7K.lean
a2cf2a869428fe784214a23287c35d3b6b0166338e29e4d94171d7f5c3faebe6  formal/TestX7L.lean
2e6ab20393a8674ef74e3fd045aea43623d0ac9c669fa11be646e7b71c8905ab  formal/TestX7M.lean
cb1be2c4f7104a51124733a2df9a7f72e52b307b0f8730012d7f0c92f93ca1ab  formal/TestX7N.lean
e58fb949969b79d121ad6df207306744a18951dc6a4331fd5a92cd7bf00e2d6c  formal/TestX7O.lean
22e1983aea5adfc745d8c19fd7d3c34a772547dea5b6b4325ebb6662539f0a61  formal/TestX7P.lean
72698db2dbfec7485d5c82d644f7f00406a1b48204fbe3596d7c78c8364f9adf  formal/TestX7Q.lean
c10308594c1942fd339a1517eaf4f4921292a247379d5e95f9fa0ef0df16b2e3  formal/TestX7R.lean
27876a9a1a4cb7ec9748eede72f18df9f0dcecc63ab93331ec7ec5f40a3e5cc9  formal/TestX7S.lean
8d6caa3c520249a3d2ce252c8f1cb9b7b3cbf3813069c4f7b195cc3b742b6fed  formal/TestX8A.lean
e548209932a1e3eb8c3d8f92f85d9c9cfb8af09d34154a8159c7aa579d4d4b2e  formal/TestX8B.lean
a0405fa23043c23b73ed1310552e50e745f516c3e15689f7e85f281da0cb564e  formal/TestX8C.lean
d37c70fe065ed05d6bbc1c5a9dcffa8e30bbd91f22b15eae9b74dc5a295ab162  formal/TestX8D.lean
5ee715da459904d1d7e37679818dfb3b8d9b740e98ce8124e39a154ec0efa56a  formal/TestX8E.lean
d29e594deaa26ffee5702d87c9c21a1c939d78752689a418620ca9465781f81e  formal/TestX8F.lean
5926116f8add3c3059d9116c1723dde0324b831017c6519e5379303a2a24f3db  formal/TestX8G.lean
04e69732e47d52db5f606f6fb86eea3cf50c060e8763837226262c5e1d1d65b0  formal/TestX8H.lean
c09ce700a3e0b1f3da05b60bf79ceeeed7d51639d33c75b4e39829cc6b1beec5  formal/TestX8I.lean
227e4f499177dba0a5d920701cbabe71c991a17428a69307e9811d372c3f3ace  formal/TestX8J.lean
bdb4e8bed51dc4b9b15f7f25dac0991eaeb8b89792b68c2e704fb59ddfa1dc7a  formal/TestX8K.lean
ee032ec1f4fe7e049fdc8c5f309785a89b0d926b2247b3079eec7106da97647c  formal/TestX8L.lean
5b62b86f58d148daf282d367b0b074c21f6b6fa59d0b01acb4c57c3ffe43a138  formal/TestX8M.lean
1a9bfb456c4f074d7563f11984e9cf10e4fc0bbda68e35e0cc7c1b0a2425a82d  formal/TestX8N.lean
0f327c74a44fdb46bab2aa6009f89725f9158333f13a5dc7a6e02e48f223fc6f  formal/TestX8O.lean
626819b2f798980c973a7104dce931082bc5e8c3a40a599d3456fba18b2d7b0a  formal/TestX8P.lean
32f1e15af9d814fc5d4bb8276a753b9585e3fccabb38166ad8aa0f36df84083f  formal/TestX8Q.lean
b7f17d2a429a61e1cbdd14d1998fee644d033e7abc32cc3aa9915e1a09b422e6  formal/Tiles.lean
1e7fe69e69131b8aa279dbc1b43e0ef72c71af6d240f198afdf8d651703859bd  formal/TiltChart.lean
a59fd0c593804d71f92d439231d660551788b96eb87eb5c7400f89791cb92917  formal/Tilted.lean
f53e3a0b8a0bae69932df9a27e64eb1754f3beba8271d7345809d4b2653fa18c  formal/TimingAllTen.lean
9924740f10f64fda1f9bef31030ab46127b89daa6cd8c43f511d8da5663c076e  formal/TimingEleven.lean
623e41c4d80779431110ae98f2d933fdb1c89baf7d4398a4f164434cd8186edc  formal/TimingOrbitTen.lean
fece5de2796b7bcf0b7a7661dc11b7e12ac417a644878cd4ec7984f30dfcd437  formal/TimingRouteTen.lean
77124907e44fdab94ab4c972e08af3d25f18340fb56d57b8b7358847e1eda11a  formal/TimingTen.lean
0049fb6ce4ab771a639d671ff8c63bf80d7aa4ad32e557b53c26391150bd9767  formal/TimingTen0.lean
31fda52751952de84357bd1c10e55698c7f0a9aa71faec289b9b7b150166b0c4  formal/TimingTen1.lean
724991ba7faaf135db8a2ffb2a29ecc19fc04a82a9d37a27fa64a86ea1b0b326  formal/TimingTen2.lean
d596e6ebd469c9d5036507643d00c583bef04a7ff0a8f910bd9f681f18b1eebe  formal/TimingTen20.lean
5e9e66189b6cd48be18d0cdbe25aba1937d6d14e081cebd8431086f2ac4ee6cf  formal/TimingTen21.lean
e1604733b375c439623074125e1dcf75bbbb586b7a000414597a4098db8316a4  formal/TimingTen22.lean
48ef342c81f1597d7b01452eceb12d90d7c80d936a894ea0491212c22fbd505e  formal/TimingTen23.lean
0da8914fa606da1c951241690274ffa5b919882901a05d61ad0c57d56b73d3eb  formal/TimingTen24.lean
ff0b785ca591685d7ef7b0d8a6d91febe28311c5bb2b1207b4ab77c890b715ea  formal/TimingTen25.lean
b606be0deef69a4a660b6ee31cb4c838f723543e240b0c341d03055deec7c137  formal/Tol8.lean
740879e91b290805e791099ced2bf84cd2dbd74b91ad6de5197bce0f8263acbe  formal/Trace.lean
7cb7e43738e550f281e7e319e91004b0c5ef5dd2c744577d87b769a9f51fe3a7  formal/Transit8.lean
767b49fcac42fa69d9e24784f71087a51cea8a64210e093b7872b4653bde01db  formal/Translate9.lean
936044dba2c408b010d2ca496f45ad39267d239a3a6aa218cc0a50c4778d03d0  formal/Transport8.lean
663c221070305076ea011c6ed49b7c44063a55fc771c06ab8b22819c5b5b5577  formal/Transport9.lean
4262b4d1a08a7ad1e36e37af08db74d54852db516bf0f49f744f0a1cc79a2b67  formal/Tube.lean
10e8a4705a745f8e0f43f58ce640c9ce419da93eb9851a2742b8423855fb215a  formal/Tube8.lean
c2cec97841831575514842ee568c83ef7ebffa04c9507e7ce123be7a8eb63b46  formal/Unchart.lean
a4d9d7d967269ba58a67bbbd7a9aaac5bc117e25b12dd98e792b4fd8307b3d74  formal/Vel.lean
13169c5540faf0aba661bb92674ee2f52eb6724fd636ed0f5e88afee16315113  formal/Verified.lean
cb187fa673095befe70536742120e69481bc61f07335b0df4605d2a4508cad7d  formal/Vertices.lean
92714c432c30123b72b9fec535b7ac1e12ccf4e1cc473bc5a06d0f81547e4928  formal/ViaWindows.lean
0b87bfd684cd8b743cf68c28105aa2ef193c979bab6cd4e2592b1ea92185f29a  formal/Voltage8.lean
5108543776393d4c1c31d01ef1e1762cdbe0226b3c4e69e7dabad2749602ba28  formal/Voltage9.lean
b4da7235f0e83facfcf6fc1ce6eb4bec728ab9453d19b62b8d69526ea31466d7  formal/VoltageFace.lean
b692080ec8ea6dec1b8dc90022eab52b361373cabe1ba8e97aa7b83f1d48470d  formal/Walk.lean
0cef071c279d5ded67b38e86ff59a464fc63e381fdd2e02083ce4cf87185f6a6  formal/WitnessEleven.lean
07702a097c12713aa88663dd758525d98369553b0c4fdf8d9b6bf58fab34aeac  formal/Wrap8.lean
f0135cdb3a4cbdd871558bf008aaadbbd2b338418d25d0d581b0a39aa923a8e5  formal/WrapEnds8.lean

````

### `source.sha256`

````text
<!-- R12 source.sha256 1870 1873a1a51546ba76c95d333153ac320fc742b6ae0b249b0be797cf101a825214 -->
6dafe50c3234071887b366a3f69dc8ade43a8325e80e381d7e5988c806ab9cf0  check12.py
70495ef06ad8ad4fc9001febedef8845105aeb4ecf94d2add9c14922d858168d  formal/AllTimeTwelve.lean
3f9eed5fa870c2c38d38630b1f81e5408e7aee394bf77cc4e51233267180aaf2  formal/AssemblyTwelve.lean
e9519404e4f5e5e740cb0983ac9a83f8a0ddbac51502ece66291019d0b994309  formal/BoundsTwelve.lean
e2663bac73f09d4c50ea736b539aaba89f36cb9726552486bda6de1cd4da5e3c  formal/ClockTwelve.lean
b489408c34c99a4b0e020836848faf580a9aa83887945d3786174f5d2b9489c8  formal/FastTwelve.lean
6f88a57392037c8d240d97d88baa6a575f6df9711943b157366a0d6c21d7866a  formal/FiniteTwelve.lean
4d087741297caf3714506279a57535c55deb9dd01fc4e16d94af07411cbe17a1  formal/GapTwelve.lean
5b6c9c9b681a3ebcd846a3b2feb04f50e0c8317f92132796e72724dc262445f6  formal/GrowthTwelve.lean
79e7711a18c604e9f54d47febd36b5649a9d368fed9b87a0d89908fb20b3e9dd  formal/PhysicalResultTwelve.lean
45c77cc28d6b0a82770bd00fa88019158a32bf8e7c5902e204e2c75ef2b8982b  formal/PhysicalTwelve.lean
80427c7bdf3577861e892b70a26c9c0dcb666860299fa5c9051c64eb4e17f8cd  formal/RateTwelve.lean
c4981f2b7d0f9128085893c8f429ecebc94c3da85a9119bcba52efab4309322a  formal/RoundTwelve.lean
77970eeada040b0448297a049bced1750ffe8902fe00518bcb61a802ebe4664e  formal/SampleTwelve.lean
b9269b636cde62d0fc79c9a808ea86f85e1b78d712ecddb309858d0f6a2913b5  formal/ScaleTwelve.lean
8f621281ccf9010988c2b18a1b6b8bf3a3ea74f83c7f520269fedfb2e00a4897  formal/StatementTwelve.lean
1b7b05b7c7bdda70af73b7c6e37d3d64a4b3e7195d6cf724574bb65d8488d16a  formal/SweepTwelve.lean
4175745c7384d834d07d645fc89b97a6e1d0b2cf4dbdbae0e315a43e81479b51  formal/SyncTwelve.lean
1401c6348ee1888d8f91242a52d986d2047111c0f1bacaa94fb9d28c5e14e327  num/audit12.log
52aecc92f71dd4ade65c8f61519b200ccb814bca57d47f23191a93a9437f1a6d  num/audit12.py
4893aa757105995728bbfcf4270b78c3f91e703a024715fd0105cbe062d4f58e  twelve.sha256

````

