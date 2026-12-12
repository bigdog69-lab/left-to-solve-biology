# A connected family of escaping solutions and 17 crossings for the Hodgkin–Huxley return map

This is partial progress on the **chaos stretch goal** of [hodgkin-huxley-fold-of-cycles](https://lefttosolve.com/biology/p/hodgkin-huxley-fold-of-cycles). The four new crossings join the two passages proved in earlier rounds. Together they give a single sequence of sixteen successive first returns. There is also a self-loop. **The positive-entropy conclusion still depends on ten missing crossings.** The primary problem, the nondegenerate fold near 6.26, remains separate.

## A single physical trajectory through both passages

Use the space-clamped 1952 equations at 6.3 °C, leak reversal $E_L=10.613$ mV and constant applied current $J_0=78575827403/10^{10}$ µA/cm². A state is $(u,m,n,h)$ with $u$ in mV of depolarization. The section is $u=9/2$. A first return has positive elapsed time and positive voltage derivative. At every strictly earlier positive-time contact with the section the derivative is negative. Times below are in milliseconds.

The previous passages ended at 3 and began at 7. **`HH11.bridge`** proves the full-strip estimates $3\to4$, $4\to5$, $5\to6$ and $6\to7$. The resulting passage is

$$20\to21\to22\to23\to24\to25\to0\to1\to2\to3\to4\to5\to6\to7\to8\to9\to10.$$

`HH11.four` and `HH11.passage` give the four- and sixteen-return passages. For every continuous path joining the marked faces of the initial patch, there is a closed subinterval whose launches visit all indicated intermediate patches and whose terminal image joins the two marked faces. The flights for each launch concatenate along the same solution. A covering estimate controls every point of its source, including the boundary. Only a subset needs to land in the target patch.

`HH11.exact_paths` permits fixing both transverse coordinates $b,c\in[-1,1]$ at launch and prescribing any first coordinate $r\in[-1,1]$ at the terminal visit. One can start in 3 and end in 7, or start in 20 and end in 10. In the latter case one may choose any number $d\ge0$ of additional returns in patch 0. For $d=0$ the two respective strict bounds at $J_0$ are

$$63.418060602435 < t_{3\to7} < 63.418060616386,$$
$$256.738787681498 < t_{20\to10} < 256.738787745339.$$

The four-return bound also holds within the longer itinerary for every $d$. Relative to the sum of the corresponding reference times $T_i$, the sixteen-plus-$d$ elapsed time has error less than $(31.920+1.845d)$ ps at $J_0$. For a common closed interval $|J-J_0|\le\delta$ of positive radius, the error is less than $(80+5d)$ ps. The interval radius is existential. For two distinct delays, even at different currents on this interval, if the smaller delay is at most $10^9$ the larger one arrives over 5 ms later (`Nearby.ordered`). There is no cap on $d$ for existence.

## A connected set of trajectories with an infinite past

`HH11.dynamics` supplies one positive current radius for all the following statements as well as the earlier periodic-orbit and instability results. Fix any current in this interval.

* **Connected exits.** There exists a compact connected set $K$ in patch 10 whose first chart coordinate covers exactly $[-1,1]$. For each $v\in K$ there is a solution $y_v$ defined for all real times. In the sequence of consecutive upward returns, all visits with integer index at most zero are in patch 0. The next ten visits are in patches 1 through 10, with the last state equal to $v$. Visit 3 is at physical time zero. No itinerary after visit 10 is required.
* **Disjoint complete solutions.** The map $(v,t)\mapsto y_v(t)$ on $K\times\mathbb R$ is jointly continuous and injective. Its restriction to each closed bounded time interval is a closed embedding. Each trajectory is regular, aperiodic and disjoint from every other one even after time shifts. The parameter is the full terminal state. The proof leaves open whether a continuous choice by the first coordinate alone is possible, or whether $K$ is an arc.
* **Uniform approach in backward time.** Let $S_J$ be the compact invariant set formed from the two-sided section histories in patch 0 together with the intervening flights. For each $\varepsilon>0$ there exists a time $T$ such that for every $v\in K$ and $t\le T$, the distance from $y_v(t)$ to $S_J$ is less than $\varepsilon$. At every finite time the trajectory is outside $S_J$. This does not identify an individual limiting periodic orbit.
* **Separation at equal physical times.** On every continuous path between the marked faces of patch 20 there exists a launch whose returns from the sixth onward stay in patch 0. Arbitrarily close to this launch there are whole positive-length parameter intervals that each realize a common, arbitrarily large delay and cover all terminal levels in patch 10. For each launch on such an interval, at its visit to patch 7 it is farther than a common $\sigma>0$ from the trapped trajectory observed at the **same physical time**. These events can all occur after any prescribed deadline. The exact time may depend on the launch. The separate $10^{-6}$ bound in `HH11.separated` compares equal return indices for distinct delays.

For the connectedness argument, let $A_n$ be all possible terminal states at visit 10 satisfying the section links from visit $-n$ onward through 10. These are nested compact sets. Each contains a connected crossing given by the image of a successful parameter interval. The individual crossings need not nest. `HH11.spanning` finds a component in the intersection that meets both faces. `Back.lift` then fixes each terminal state and recovers a consistent past by compactness in the product of the section patches. `Nearby.of_links` supplies the strict physical first-return conditions at every link. The orientation and uniqueness of past returns let `Nearby.bundle` reconstruct the earlier states continuously. `HH11.past` uses compactness and bounded flight times to extend section convergence to all sufficiently negative real times. `HH11.continuum_at_center` specializes the result to $J_0$.

## The four numerical certificates

In the tilted source coordinates $(\nu,b,c)$, write $(a',b',c')$ for the ordinary inverse target coordinates at the actual first hit. The entries below are strict bounds at $J_0$. The first three allowable limits are $1/2,1,1$ respectively. The last column is an error relative to the dyadic reference time for that source.

| Crossing | $\lvert a'-3\nu/2\rvert$ | $\lvert b'\rvert$ | $\lvert c'\rvert$ | Time error (ps) |
|---|---:|---:|---:|---:|
| 3 → 4 | 0.042521 | 0.287235 | 0.012197 | 1.735 |
| 4 → 5 | 0.042522 | 0.287240 | 0.012197 | 1.735 |
| 5 → 6 | 0.042522 | 0.287394 | 0.012197 | 1.736 |
| 6 → 7 | 0.042556 | 0.292670 | 0.012199 | 1.769 |

Each flight has 253 full time steps of $1/16$ ms and a terminal window. The Round 10 proposal code folds discarded high-degree state coefficients into the last retained coefficient, preserving both endpoint values. For each of the 1,016 windows Lean checks the scalar equations, derivative bounds and transport of the full launch strip. In the terminal window, bounding the actual section time and combining signed contributions before taking absolute values gives the three projection bounds. `HH9.S3.certificate` through `HH9.S6.certificate` carry both the sharper estimates and the first-return assertions. The model and analytic proofs are inherited from the prior rounds.

The separate Python audit reads the emitted literals, recomputes the physical polynomial identities, checks 1,012 links, 16,256 residuals in each of three families, 1,016 transports and four terminal projections. It rejects 68 targeted mutations. On the 1,012 nonterminal windows, all 21,561 smaller positive degrees fail under this specific endpoint-preserving truncation and the fixed scalar tolerances. The test makes no optimality claim for other approximations. The audit shares the inputs and some earlier arithmetic routines with the generator. Lean supplies the proof for the continuous differential equations.

## Exactly what is left

`HH11.seventeen` counts and proves all seventeen listed edges, including $0\to0$. `HH11.remaining_iff` equates the full graph hypotheses with the ten successor estimates whose sources are 10 through 19 inclusive. `HH11.conditional` takes those ten estimates as a premise. It would yield a lower bound of $\log(1.097561494232327)>0$ on the topological entropy of the first-return map, and a continuous surjection from a compact invariant return set onto the two-sided binary shift intertwining the 26th iterate and the shift. The single long passage established here cannot yet be repeated at will. The equivalence is specific to this graph argument.

### Feasibility test for the remaining ten

The optional script in `round11/pilot` reads prospective certificates for all ten remaining successors. Their 2,541 windows and 2,531 links pass the separate arithmetic checks, including 40,656 residuals in each family. Source 10 needs a 255th window. Source 11 has the tightest scalar budget, with the exponential term for the $h$ gate at step 184 using at most 99.3130% of its allowance. The smallest margin for the first coordinate is 0.457360. These calculations are outside the count of proved edges. For reproduction from the complete source archive, create an empty `round11/work` directory and run the two commands in the header of `round11/pilot/plan11.py` from `round11`.

## Reproduction

Use Python 3.12, Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The Python scripts use the standard library. The full archive includes `r9`, `round10` and `round11`. The raw standalone note also contains an extractor for recovering those inputs from public notes. Set `KIT` to the absolute directory containing the three subdirectories and `WORK` to a fresh absolute path. From the pinned, built Mathlib checkout, run

```sh
lake env python3 -I "$KIT/round11/check11.py" "$KIT/r9" "$KIT/round10" "$WORK"
python3 -I "$KIT/round11/num/audit11.py" "$KIT/r9" "$WORK/formal"
```

The first command reconstructs the 603 earlier modules and the 332 new flight modules, adds 15 handwritten Lean modules and checks all 950 source hashes. It compiles with warnings as errors and uses `leanchecker` to replay all 347 new modules. Add `--all` to replay earlier modules as well. Use `--stage-only` for reconstruction and hash checks alone, or `--resume` only with a trusted interrupted build. `JOBS` controls parallel compilation. The second command should reproduce `round11/num/audit11.log`. The proof entry point is `round11/formal/RoundEleven.lean`.

The coordinates derive from [Chase Hendrick's hh-dynamics](https://github.com/ChaseHendrick/hh-dynamics/tree/7c19e93d2c24bfd289e62b82dcbe0047a17dfe5e), copyright 2026 Chase Hendrick, Apache-2.0. See `r9/full/NOTICE.txt`. This extends the earlier work in [#287](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/287), [#292](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/292), [#297](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/297) and [#304](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/304).

## Extracting the Round 11 sources

Save [the pinned Round 5 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/57fc0f28c803768bbd9a9071d11a893dcdf441b5/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-5.md), [the pinned Round 6 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/1241da58bc56a90627db06f5f3de34b2fa7adf78/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-6.md), [the pinned Round 7 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/1c5af8d6cbe328bd1e90af3365bce68b824b5a3c/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-7.md), [the pinned Round 8 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/e96d60d22f869cca08f6cd73df36adb7f13c6837/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-8.md), [the pinned Round 9 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/815b5011fc0095238af4a1c9418e386ee57e9afe/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-9.md), [the pinned Round 10 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/b9ae20975269eb81bd3a6f1507e2b0b3016ab977/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-10.md) and this standalone raw note as `R5.md` through `R11.md`. Preserve the UTF-8 bytes. Save the extractor below as `extract11.py`. Run `python3 -I extract11.py R5.md R6.md R7.md R8.md R9.md R10.md R11.md kit`. It writes `kit/r9`, `kit/round10` and `kit/round11`. Inspect the sources before running the reproduction commands.

```python
"""Copy the seven raw notes to the paths passed below. This runs no extracted code."""
from pathlib import Path
from hashlib import sha256
import re, sys
r5,r6,r7,r8,r9,r10,r11,root = map(Path,sys.argv[1:])
sha = lambda buf: sha256(buf).hexdigest()
pins = ('603d1028b056e4e4e1fabbe281200d9aeb03ec903a79d240c785198239c5d3e5',
        'f46e9924a125bdb25206f5f6f343899bda80c8d855bfae991e3f534f5eb6a554',
        '4a1d31ecc7e0f1dd30f469fc9b807f1acbf435704dc6a983109eb6485a8e81ca',
        '30dac0563819a6f5fd28123cf6ae146b033414b5ddfd7bd7d8046b0e7e8d7644',
        'f879609c2defa0ded77d64315ff805a8b87528e15468bfeccc65d8f1c6f4ff14',
        '150974e403cdafcd4f5651deab62d1abe585fc4ac09ba587f00140eccc7a81eb')
if tuple(sha(p.read_bytes()) for p in (r5,r6,r7,r8,r9,r10)) != pins:
    raise ValueError('check the pinned raw notes')
root.mkdir()
old, new, latest = root/'r9', root/'round10', root/'round11'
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
for src,dest,tag in [(r9,old,9),(r10,new,10),(r11,latest,11)]:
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
for folder in (old,new,latest):
    for s in (folder/'source.sha256').read_text().splitlines():
        val,name=s.split()
        if not re.fullmatch(safe,name.encode()) or sha((folder/name).read_bytes())!=val:
            raise ValueError(name)
    print('PASS source checksums',folder)
```

## Round 11 source appendix

### `formal/RoundEleven.lean`

````lean
<!-- R11 formal/RoundEleven.lean 2572 751b20e53a67d43d0c95755c661a5cd6012196badf44dce84b37fa9f9c392ac5 -->
import RoundTen
import CountEleven
import FlightX3
import FlightX4
import FlightX5
import FlightX6
import WitnessEleven

/-!
# Seventeen verified crossings for the Hodgkin–Huxley first-return map

The four full strips from 3 through 7 join the runs from 20 to 3 and
from 7 to 10. The other available edge is the self-loop at 0.
Only the last implication assumes any unproved crossing.
-/
noncomputable section
namespace HH11
open HH26 HH9

theorem bridge : Bridge :=
  ⟨S3.crossing,S4.crossing,S5.crossing,S6.crossing⟩

theorem verified : Checked := combined bridge HH10.verified

theorem seventeen :
    covered.card = 17 ∧ pending.card = 10 ∧ (covered ∪ pending).card = 27 ∧
    (∀ i j, (i,j) ∈ covered ∪ pending ↔ HH.Edge i j) ∧
    ∀ i j, (i,j) ∈ covered → TiltedEdge i j := by
  refine ⟨count.1,count.2.1,count.2.2,listed,?_⟩
  intro i j h
  obtain ⟨e,a⟩ := (mem_covered i j).mp h
  exact verified i j e a

theorem four : HH9.Joined (fun k => 3 + (k : ℤ)) 4 := bridge_route bridge
theorem passage : HH9.Joined (HH10.delayed 0) 16 := route verified 0
theorem delayed (d : ℕ) : HH9.Joined (HH10.delayed d) (16+d) := route verified d

theorem precise : Clocks :=
  clocks S3.certificate S4.certificate S5.certificate S6.certificate

theorem exact_paths : FourAtCenter ∧ LongAtCenter := witnesses verified precise

theorem dynamics :
    ∃ δ ρ σ : ℝ, 0 < δ ∧ 0 < ρ ∧ 0 < σ ∧ DynamicsOn δ ρ ∧ Instability δ σ :=
  uniform verified

theorem continuum_at_center : Continuum J0 := by
  obtain ⟨δ,_,_,d,_,_,h,_⟩ := dynamics
  exact h.family J0 (by simpa using d.le)

/-- Equivalence for this graph, without asserting necessity for entropy. -/
theorem remaining_iff : HH11.Remaining ↔ Tilted := exact_remainder verified

theorem conditional (h : HH11.Remaining) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
      ∀ J, |J-J0| ≤ δ → ChaosAt J ∧ BinaryFactor J :=
  HH10.conditional (HH10.remaining_iff.mpr (remaining_iff.mp h))

end HH11
#check HH11.bridge
#check HH11.seventeen
#check HH11.four
#check HH11.passage
#check HH11.exact_paths
#check HH11.dynamics
#check HH11.continuum_at_center
#check HH11.remaining_iff
#check HH11.conditional
#print axioms HH11.bridge
#print axioms HH11.verified
#print axioms HH11.seventeen
#print axioms HH11.four
#print axioms HH11.passage
#print axioms HH11.delayed
#print axioms HH11.precise
#print axioms HH11.exact_paths
#print axioms HH11.dynamics
#print axioms HH11.continuum_at_center
#print axioms HH11.remaining_iff
#print axioms HH11.conditional

````

### `formal/WitnessEleven.lean`

````lean
<!-- R11 formal/WitnessEleven.lean 3171 0cef071c279d5ded67b38e86ff59a464fc63e381fdd2e02083ce4cf87185f6a6 -->
import DynamicsEleven
import PhaseEleven

/-!
# Explicit witnesses for the intermediate and combined passages

Include all the first-return facts and the physical clock of a
successful launch in a single statement.
-/
noncomputable section
namespace HH11
open HHHit HH26 HHSection HH8 HH9 Set

def Realizes (p : ℕ → ℤ) (n : ℕ) (x : State) (r : ℝ) : Prop :=
  (∀ k ≤ n, visit k (J0,x) ∈ patch (p k)) ∧
  (∀ k < n, FirstAt J0 (visit k (J0,x)) (intervalTime k (J0,x))) ∧
  (∀ k ≤ n, flow J0 (x,totalTime k (J0,x)) = visit k (J0,x)) ∧
  ν (p n) (visit n (J0,x)) = r

private theorem realize {δ : ℝ} {p : ℕ → ℤ} {n : ℕ} {x : State} {r : ℝ}
    (h : History p n δ) (live : (J0,x) ∈ stays p n δ)
    (level : ν (p n) (visit n (J0,x)) = r) : Realizes p n x r :=
  ⟨live.2,fun k hk => (h.first k hk _ live).1,
    fun k hk => (h.physical k hk _ live).2,level⟩

def FourAtCenter : Prop :=
  ∀ b ∈ U, ∀ c ∈ U, ∀ r ∈ U, ∃ s ∈ U,
    let x := tilt 3 (s,b,c)
    Realizes (fun k => 3 + (k : ℤ)) 4 x r ∧
    63418060602435/10^12 < totalTime 4 (J0,x) ∧ totalTime 4 (J0,x) < 63418060616386/10^12

def LongAtCenter : Prop :=
  ∀ d : ℕ, ∀ b ∈ U, ∀ c ∈ U, ∀ r ∈ U, ∃ s ∈ U,
    let x := tilt 20 (s,b,c)
    Realizes (HH10.delayed d) (16+d) x r ∧
    (256738787681498 + d*15850307652787)/10^12 < totalTime (16+d) (J0,x) ∧
    totalTime (16+d) (J0,x) < (256738787745339 + d*15850307656478)/10^12

theorem witnesses (h : Checked) (t : Clocks) : FourAtCenter ∧ LongAtCenter := by
  obtain ⟨δ,pos,near⟩ := interval h
  have hj : |J0-J0| ≤ δ := by simpa using pos.le
  constructor
  · intro b hb c hc r hr
    obtain ⟨s,hs,live,out⟩ := near.bridge_history.lines J0 hj b hb c hc r hr
    exact ⟨s,hs,realize near.bridge_history live out,t.standalone live⟩
  · intro d b hb c hc r hr
    obtain ⟨s,hs,live,out⟩ := (near.long d).lines J0 hj b hb c hc r hr
    exact ⟨s,hs,realize (near.long d) live out,t.bounds live⟩

/-- One trapped launch per spanning path is a limit of whole exit intervals.
The two trajectories are observed on the same physical clock. -/
def Instability (δ ρ : ℝ) : Prop :=
  ∀ J, |J-J0| ≤ δ → ∀ g : ℝ → State, ContinuousOn g U → MapsTo g U (patch 20) →
    HH.Ends (ν 20 (g (-1))) (ν 20 (g 1)) →
    ∃ x ∈ U, (J,g x) ∈ HH10.trappedSet δ ∧
      ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ d u w, CrossingInterval δ J g d u w ∧
        ∀ s ∈ Icc u w, dist s x < ε ∧ dist (g s) (g x) < ε ∧
          let t := totalTime (13+d) (J,g s)
          L < t ∧ flow J (g s,t) ∈ patch 7 ∧ ρ < dist (flow J (g s,t)) (flow J (g x,t))

theorem uniform (h : Checked) :
    ∃ δ ρ σ : ℝ, 0 < δ ∧ 0 < ρ ∧ 0 < σ ∧ DynamicsOn δ ρ ∧ Instability δ σ := by
  obtain ⟨δ,ρ,d,p,dyn⟩ := consequences h
  obtain ⟨σ,s,all⟩ := dyn.nearby.phase_instability
  refine ⟨δ,ρ,σ,d,p,s,dyn,?_⟩
  intro J hJ g ct mem ends
  obtain ⟨x,acc⟩ := dyn.accumulate J hJ g ct mem ends
  exact ⟨x,acc.inside,acc.trapped,all J g x acc⟩
end HH11

#print axioms HH11.witnesses
#print axioms HH11.uniform

````

### `formal/DynamicsEleven.lean`

````lean
<!-- R11 formal/DynamicsEleven.lean 2839 be24bea57ca8ad92f6bef798ca391deef7d0ff57744139d6f1827941280e9ec4 -->
import BranchEleven
import BundleEleven
import PastEleven
import AccumulationEleven
import TimingEleven

/-!
# An entire family over a connected crossing

Time zero is the visit to patch 3. The parameter is the state at visit 10.
All histories approach the swept kernel in backward time with one cutoff
per current and tolerance. The parameter set need not be an arc.
-/
noncomputable section
namespace HH11
open HHHit HH26 HHSection HH8 HH9 Set Topology

def Continuum (J : ℝ) : Prop :=
  ∃ K ⊆ patch 10, IsCompact K ∧ IsConnected K ∧ ν 10 '' K = U ∧
    ∃ (X : K → ℤ → State) (Y : K → ℝ → State),
      (∀ a : K, Escape J (ν 10 a) (X a) ∧ X a 10 = a ∧ EscapeSolution J (X a) (Y a) ∧
        ∀ t, field J (Y a t) ≠ 0 ∧ Y a t ∉ HH10.swept J) ∧
      Continuous (fun p : K × ℝ => Y p.1 p.2) ∧
      Function.Injective (fun p : K × ℝ => Y p.1 p.2) ∧
      (∀ s t : ℝ, IsClosedEmbedding (fun p : K × Icc s t => Y p.1 p.2)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ a : K, ∀ t ≤ T,
        ∃ z ∈ HH10.swept J, dist (Y a t) z < ε

theorem Nearby.continuum {δ J : ℝ} (h : Nearby δ) (hJ : |J-J0| ≤ δ) :
    Continuum J := by
  obtain ⟨K,sub,cp,cn,cover,realized⟩ := h.branch hJ
  obtain ⟨X,Y,all,ct,inj⟩ := h.bundle hJ K realized
  have p := past h.old hJ
  refine ⟨K,sub,cp,cn,cover,X,Y,?_,ct,inj,embeddedInterval cp ct inj,?_⟩
  · intro a
    obtain ⟨e,endpt,s,reg⟩ := all a
    exact ⟨e,endpt,s,fun t => ⟨reg t,p.outside _ _ _ e.old s.old t⟩⟩
  · intro ε he
    obtain ⟨T,close⟩ := p.physical ε he
    exact ⟨T,fun a => close _ _ _ (all a).1.old (all a).2.2.1.old⟩

structure DynamicsOn (δ ρ : ℝ) : Prop where
  nearby : Nearby δ
  previous : HH10.DynamicsOn δ ρ
  four : History (fun k => 3 + (k : ℤ)) 4 δ
  long : ∀ d, History (HH10.delayed d) (16+d) δ
  accumulate : ∀ J, |J-J0| ≤ δ → ∀ g : ℝ → State, ContinuousOn g U →
    MapsTo g U (patch 20) → HH.Ends (ν 20 (g (-1))) (ν 20 (g 1)) →
    ∃ x, Accumulation δ J g x
  backward : ∀ J, |J-J0| ≤ δ → Past J
  family : ∀ J, |J-J0| ≤ δ → Continuum J

theorem consequences (verified : Checked) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ DynamicsOn δ ρ := by
  obtain ⟨δ,d,h⟩ := interval verified
  have old := h.old
  obtain ⟨ρ,p,e⟩ := old.uniform_escape
  have previous : HH10.DynamicsOn δ ρ :=
    ⟨old,old.short,old.long,fun _ hJ => old.whole HH10.miranda hJ,
      fun _ hJ => old.loopCore hJ,fun _ hJ => old.flowInstability hJ,e,
      fun _ hJ => old.escapeFamily hJ⟩
  exact ⟨δ,ρ,d,p,h,previous,h.bridge_history,h.long,fun _ hJ _ => h.accumulation hJ,
    fun _ hJ => past old hJ,fun _ hJ => h.continuum hJ⟩

end HH11

#print axioms HH11.Nearby.continuum
#print axioms HH11.consequences

````

### `formal/MapEleven.lean`

````lean
<!-- R11 formal/MapEleven.lean 3706 d50b4a93da4dee9adc9c6c703599543db745a32e5e4312f9ed9db4f1b0167877 -->
import RouteTen

/-!
# Joining the two verified runs using four full launch strips

The only edges outside the enlarged run are ordinary successors with
source in the inclusive interval 10 through 19. We obtain a single
neighborhood of currents for all finite and infinite itineraries using
the verified crossings by taking a finite intersection first.
-/
noncomputable section
namespace HH11
open HHHit HH26 HHSection HH8 HH9 Set Filter Topology

def Uncovered (i : ℤ) : Prop := 10 ≤ i ∧ i ≤ 19
def Remaining : Prop := ∀ i, Uncovered i → TiltedEdge i (i+1)
def Checked : Prop := ∀ i j, HH.Edge i j → ¬ Uncovered i → TiltedEdge i j

structure Bridge : Prop where
  e3 : TiltedEdge 3 4
  e4 : TiltedEdge 4 5
  e5 : TiltedEdge 5 6
  e6 : TiltedEdge 6 7

theorem combined (h : Bridge) (old : HH10.Checked) : Checked := by
  intro i j e done
  by_cases gap : HH10.Uncovered i
  · unfold HH10.Uncovered at gap
    unfold Uncovered at done
    unfold HH.Edge at e
    have step : j = i+1 := by omega
    rw [step]
    rcases (show i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with rfl|rfl|rfl|rfl
    · exact h.e3
    · exact h.e4
    · exact h.e5
    · exact h.e6
  exact old i j e gap

theorem bridge_route (h : Bridge) : HH9.Joined (fun k => 3 + (k : ℤ)) 4 := by
  apply HH9.join
  · intro k hk
    unfold Valid
    omega
  · intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl
    · exact h.e3
    · exact h.e4
    · exact h.e5
    · exact h.e6

theorem exact_remainder (h : Checked) : Remaining ↔ Tilted := by
  constructor
  · intro rem i j ed
    by_cases src : Uncovered i
    · have eq : j = i+1 := by unfold Uncovered at src; unfold HH.Edge at ed; omega
      rw [eq]
      exact rem i src
    · exact h i j ed src
  · intro full i src
    apply full
    unfold Uncovered at src
    unfold HH.Edge
    omega

structure Nearby (δ : ℝ) : Prop where
  small : δ ≤ 1/1000
  all : ∀ J, |J-J0| ≤ δ → ∀ i j, HH.Edge i j → ¬Uncovered i → StripAt J i j

/-- Use finiteness of the graph before quantifying over route length. -/
theorem interval (h : Checked) : ∃ δ : ℝ, 0 < δ ∧ Nearby δ := by
  have all : ∀ᶠ J in 𝓝 J0, ∀ i j : Fin 26,
      HH.Edge i.val j.val → ¬Uncovered i.val → StripAt J i.val j.val := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : HH.Edge i.val j.val ∧ ¬Uncovered i.val
    · have v : Valid i.val := by unfold Valid; omega
      obtain ⟨d,pos,_,good⟩ := robust v (h _ _ e.1 e.2)
      apply Metric.eventually_nhds_iff.mpr
      refine ⟨d,pos,?_⟩
      intro J hJ _ _
      rw [Real.dist_eq] at hJ
      exact good J hJ
    · exact Eventually.of_forall fun _ a b => (e ⟨a,b⟩).elim
  obtain ⟨d,pos,good⟩ := Metric.eventually_nhds_iff.mp all
  refine ⟨min (d/2) (1/1000),lt_min (half_pos pos) (by norm_num),min_le_right _ _,?_⟩
  intro J hJ i j e ok
  have bounds : Valid i ∧ Valid j := by unfold Valid; unfold HH.Edge at e; omega
  obtain ⟨hi,hj⟩ := bounds
  unfold Valid at hi hj
  have sm : dist J J0 < d := by
    rw [Real.dist_eq]
    exact (le_min_iff.mp hJ).1.trans_lt (half_lt_self pos)
  have g := good sm ⟨i.toNat,by omega⟩ ⟨j.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg hi.1,Int.toNat_of_nonneg hj.1] at g
  exact g e ok

theorem Nearby.old {δ : ℝ} (h : Nearby δ) : HH10.Nearby δ := by
  refine ⟨h.small,?_⟩
  intro J hj i j ed prev
  exact h.all J hj i j ed fun u => prev (Or.inr u)

end HH11
#print axioms HH11.combined
#print axioms HH11.bridge_route
#print axioms HH11.exact_remainder
#print axioms HH11.interval
#print axioms HH11.Nearby.old

````

### `formal/PassageEleven.lean`

````lean
<!-- R11 formal/PassageEleven.lean 3690 f364261e50d90b236d7d1fe44c47ce3c73a2f2adc534f350cda4c635f577f4f4 -->
import MapEleven
import LoopTen

/-!
# Joining all verified crossings on one physical orbit

Follow 20 through 25, enter 0, make d additional returns in 0,
then follow the successive patches through 10. The current interval
is independent of d. The positive width of a launch subinterval
can depend on d. Patch 7 marks exactly one visit, at index 13+d.
-/
noncomputable section
namespace HH11
open HHHit HH26 HHSection HH8 HH9 Set
open HH10 (delayed)

def exits (δ : ℝ) (d : ℕ) := stays (delayed d) (16+d) δ

theorem delayed_valid (d k : ℕ) (hk : k ≤ 16+d) : Valid (delayed d k) := by
  unfold Valid delayed
  split_ifs <;> omega

theorem delayed_edge (d k : ℕ) (hk : k < 16+d) :
    HH.Edge (delayed d k) (delayed d (k+1)) ∧ ¬ Uncovered (delayed d k) := by
  unfold HH.Edge Uncovered delayed
  split_ifs <;> omega

theorem last_index (d : ℕ) : delayed d (16+d) = 10 := by
  unfold delayed
  split_ifs <;> omega

theorem at_marker (d : ℕ) : delayed d (13+d) = 7 := by
  unfold delayed
  split_ifs <;> omega

theorem route (h : Checked) (d : ℕ) : HH9.Joined (delayed d) (16+d) := by
  apply HH9.join _ _ (delayed_valid d)
  intro k hk
  obtain ⟨e,src⟩ := delayed_edge d k hk
  exact h _ _ e src

variable {δ : ℝ} {d e k : ℕ} {z w : Aug}

theorem Nearby.follows_all (h : Nearby δ) (d : ℕ) : follows (delayed d) (16+d) δ := by
  intro k hk J hJ
  obtain ⟨ed,src⟩ := delayed_edge d k hk
  exact h.all J hJ _ _ ed src

theorem Nearby.long (h : Nearby δ) (d : ℕ) :
    History (delayed d) (16+d) δ :=
  history ⟨delayed_valid d,h.small,h.follows_all d⟩

/-- A launch that succeeds through 10 also succeeds on the earlier route through 3. -/
theorem before (δ : ℝ) (d : ℕ) : exits δ d ⊆ HH10.exits δ d :=
  Route.shrink (show 9+d ≤ 16+d by omega)

/-- The level can be prescribed on every transverse launch line, including its boundary. -/
theorem Nearby.line (h : Nearby δ) (d : ℕ) (J : ℝ) (hJ : |J-J0| ≤ δ)
    (b c r : ℝ) (hb : b ∈ U) (hc : c ∈ U) (hr : r ∈ U) :
    ∃ s ∈ U, (J,tilt 20 (s,b,c)) ∈ exits δ d ∧
      ν 10 (visit (16+d) (J,tilt 20 (s,b,c))) = r := by
  obtain ⟨s,hs,live,out⟩ := (h.long d).lines J hJ b hb c hc r hr
  rw [last_index] at out
  exact ⟨s,hs,live,out⟩

theorem marked_visit (hz : z ∈ exits δ d) (hk : k ≤ 16+d) :
    marked7 (visit k z) = decide (k = 13+d) := by
  rw [Coding.on_patch (delayed_valid d k hk) (hz.2 k hk)]
  have eq : delayed d k = 7 ↔ k = 13+d := by
    unfold delayed
    split_ifs <;> omega
  simp only [eq]

theorem marker (hz : z ∈ exits δ d) : visit (13+d) z ∈ patch 7 := by
  rw [← at_marker d]
  exact hz.2 _ (by omega)

/-- Compare equal return indices. The two physical clocks need not coincide. -/
theorem separated (lt : d < e) (hz : z ∈ exits δ d) (hw : w ∈ exits δ e) :
    1/10^6 < dist (visit (13+d) z) (visit (13+d) w) := by
  have hi := delayed_valid e (13+d) (by omega)
  have ne : delayed e (13+d) ≠ 7 := by
    unfold delayed
    split_ifs <;> omega
  rw [dist_comm]
  exact separation hi ne (patch_sub hi (hw.2 _ (by omega)))
    (patch_sub (by norm_num [Valid]) (marker hz))

theorem disjoint_exits (δ : ℝ) (lt : d < e) : Disjoint (exits δ d) (exits δ e) :=
  Disjoint.mono (before δ d) (before δ e) (HH10.disjoint_exits δ lt)

theorem trapped_disjoint (δ : ℝ) (d : ℕ) : Disjoint (HH10.trappedSet δ) (exits δ d) :=
  (HH10.trapped_disjoint δ d).mono_right (before δ d)

end HH11

#print axioms HH11.route
#print axioms HH11.Nearby.long
#print axioms HH11.Nearby.line
#print axioms HH11.marked_visit
#print axioms HH11.separated
#print axioms HH11.disjoint_exits
#print axioms HH11.trapped_disjoint

````

### `formal/CountEleven.lean`

````lean
<!-- R11 formal/CountEleven.lean 2765 f308bf08d5c9fd90b2aebe270f55df6de6087ecf3cbd8c0e97208a65a55b701c -->
import MapEleven

/-!
# Counting the graph obligations

These finite sets record the allocation of estimates to this proof.
The open list describes the missing inputs to the graph argument.
It makes no assertion that those estimates are false.
-/
namespace HH11

def covered : Finset (ℤ × ℤ) :=
  ⟨([(0,0),(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(20,21),(21,22),(22,23),
   (23,24),(24,25),(25,0)] : List (ℤ × ℤ)), by decide⟩

def pending : Finset (ℤ × ℤ) :=
  ⟨([(10,11),(11,12),(12,13),(13,14),(14,15),
   (15,16),(16,17),(17,18),(18,19),(19,20)] : List (ℤ × ℤ)), by decide⟩

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem mem_covered (i j : ℤ) :
    (i,j) ∈ covered ↔ HH.Edge i j ∧ ¬ Uncovered i := by
  constructor
  · intro mem
    simp only [covered,Finset.mem_mk,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    unfold HH.Edge Uncovered
    rcases mem with m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m <;> omega
  · rintro ⟨ed,src⟩
    unfold HH.Edge at ed
    unfold Uncovered at src
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [covered] <;> omega

theorem mem_pending (i j : ℤ) :
    (i,j) ∈ pending ↔ HH.Edge i j ∧ Uncovered i := by
  constructor
  · intro mem
    simp only [pending,Finset.mem_mk,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    unfold HH.Edge Uncovered
    rcases mem with m|m|m|m|m|m|m|m|m|m <;> omega
  · rintro ⟨ed,src⟩
    unfold HH.Edge at ed
    unfold Uncovered at src
    have choices : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [pending] <;> omega

theorem listed (i j : ℤ) : (i,j) ∈ covered ∪ pending ↔ HH.Edge i j := by
  rw [Finset.mem_union,mem_covered,mem_pending]
  by_cases h : Uncovered i <;> simp [h]

theorem count :
    covered.card = 17 ∧ pending.card = 10 ∧ (covered ∪ pending).card = 27 := by
  have hd : Disjoint covered pending := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ l r
    exact (mem_covered i j |>.mp l).2 (mem_pending i j |>.mp r).2
  have hc : covered.card = 17 := rfl
  have hp : pending.card = 10 := rfl
  exact ⟨hc,hp,by rw [Finset.card_union_of_disjoint hd,hc,hp]⟩

end HH11
#print axioms HH11.count
#print axioms HH11.mem_covered
#print axioms HH11.mem_pending
#print axioms HH11.listed

````

### `formal/TimingEleven.lean`

````lean
<!-- R11 formal/TimingEleven.lean 14148 9924740f10f64fda1f9bef31030ab46127b89daa6cd8c43f511d8da5663c076e -->
import PassageEleven
import TimingAllTen
import RoundNine

/-!
# Elapsed times from 20 to 10, with any number of extra turns in 0

All time bounds are expressed in milliseconds. For a segment of a
physical launch, sum the errors just on that segment. In particular
the bound on the four flights from 3 to 7 is independent of how many
returns preceded the visit to 3.
-/
noncomputable section
namespace HH11
open HH8 HH9 HH26 HHHit
open HH10 (delayed)

def tol (i : ℤ) : ℝ :=
  (if i = 3 then 1735 else if i = 4 then 1735 else if i = 5 then 1736 else
    if i = 6 then 1769 else if i = 7 then 2908 else if i = 8 then 3410 else
    if i = 9 then 2022 else 1845) / 10^12

def Clocks : Prop :=
  ∀ i, Valid i → ¬ Uncovered i →
    ∀ x ∈ patch i, |elapsed (J0,x) - T i| < tol i

private theorem as_elapsed {i j : ℤ} {r : ℝ} (e : TiltedEdge i j)
    (h : ∀ x ∈ patch i, |HH26.clock x - T i| < r) (x : State) (hx : x ∈ patch i) :
    |elapsed (J0,x) - T i| < r := by
  have hit := Single.timing e hx
  have first : FirstAt J0 x (HH26.clock x) := ⟨hit.pos, hit.hit, hit.up, hit.earlier⟩
  rw [Joint.duration first]
  exact h x hx

theorem clocks {b3 b4 b5 b6 : HH26.Gram.V3} (f3 : Result 3 4 b3 1735)
    (f4 : Result 4 5 b4 1735) (f5 : Result 5 6 b5 1736) (f6 : Result 6 7 b6 1769) :
    Clocks := by
  intro i hi src
  by_cases h : i ≤ 2 ∨ 20 ≤ i
  · rw [show tol i = 1845/10^12 by unfold tol; split_ifs <;> first | rfl | omega]
    exact HH10.clockBand i hi h
  unfold Uncovered at src
  rcases (show i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [tol] using as_elapsed f3.edge f3.timing
  · simpa [tol] using as_elapsed f4.edge f4.timing
  · simpa [tol] using as_elapsed f5.edge f5.timing
  · simpa [tol] using as_elapsed f6.edge f6.timing
  · simpa [tol] using as_elapsed full7.edge full7.timing
  · simpa [tol] using as_elapsed full8.edge full8.timing
  · simpa [tol] using as_elapsed strip9 (fun _ hx => HH8.clock_margin hx)

def sumAt (w : ℤ → ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => sumAt w d k + w (delayed d k)

private theorem offset (w : ℤ → ℝ) (d : ℕ) {k : ℕ} (hk : 6 ≤ k) :
    sumAt w d (k+d) = sumAt w 0 k + d * w 0 := by
  have pre (t : ℕ) (ht : t ≤ d) :
      sumAt w d (6+t) = sumAt w 0 6 + t * w 0 := by
    induction t with
    | zero => simp [sumAt,delayed]
    | succ t ih =>
      rw [Nat.add_succ, sumAt, ih (by omega),
        show delayed d (6+t) = 0 by unfold delayed; split_ifs <;> omega, Nat.cast_succ]
      ring
  induction k, hk using Nat.le_induction with
  | base => exact pre d le_rfl
  | succ k hk ih =>
    rw [Nat.succ_add, sumAt, ih, sumAt,
      show delayed d (k+d) = delayed 0 k by unfold delayed; split_ifs <;> omega]
    ring

private theorem nom_sum (d k : ℕ) : nominal (delayed d) k = sumAt T d k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nominal, sumAt, ih]

theorem nominal_delay (d : ℕ) {k : ℕ} (hk : 6 ≤ k) :
    nominal (delayed d) (k+d) = nominal (delayed 0) k + d * T 0 := by
  rw [nom_sum, nom_sum, offset T d hk]

variable {x : State} {z w : Aug} {δ : ℝ} {j k d e : ℕ}

/-- A segment uses only the budget consumed between its endpoints. -/
private theorem segment_bound (f : ℕ → ℝ)
    (step : ∀ m < 16+d, |intervalTime m z - T (delayed d m)| < f (m+1) - f m)
    (jk : j < k) (l : k ≤ 16+d) :
    |(totalTime k z - totalTime j z) - (nominal (delayed d) k - nominal (delayed d) j)| <
      f k - f j := by
  have next (m : ℕ) :
      (totalTime (m+1) z - totalTime j z) -
        (nominal (delayed d) (m+1) - nominal (delayed d) j) =
      (totalTime m z - totalTime j z - (nominal (delayed d) m - nominal (delayed d) j)) +
        (intervalTime m z - T (delayed d m)) := by
    rw [totalTime, nominal]
    ring
  have weak (m : ℕ) (hm : j ≤ m) (h : m ≤ 16+d) :
      |(totalTime m z - totalTime j z) - (nominal (delayed d) m - nominal (delayed d) j)| ≤
        f m - f j := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [next]
      refine (abs_add_le _ _).trans ?_
      exact (add_le_add (ih (by omega)) (step m h).le).trans_eq (by ring)
  cases k with
  | zero => omega
  | succ m =>
    rw [next]
    exact (abs_add_le _ _).trans_lt
      ((add_lt_add_of_le_of_lt (weak m (by omega) (by omega)) (step m l)).trans_eq (by ring))

theorem Clocks.segment (h : Clocks) (hz : (J0,x) ∈ exits δ d) (jk : j < k) (l : k ≤ 16+d) :
    |(totalTime k (J0,x) - totalTime j (J0,x)) -
      (nominal (delayed d) k - nominal (delayed d) j)| < sumAt tol d k - sumAt tol d j := by
  refine segment_bound _ ?_ jk l
  intro m hm
  rw [sumAt, add_sub_cancel_left]
  exact h _ (delayed_valid d m hm.le) (delayed_edge d m hm).2 _ (hz.2 m hm.le)

theorem Nearby.segment (h : Nearby δ) (hz : z ∈ exits δ d) (jk : j < k) (l : k ≤ 16+d) :
    |(totalTime k z - totalTime j z) - (nominal (delayed d) k - nominal (delayed d) j)| <
      (k : ℝ) * eta - j * eta := by
  refine segment_bound (fun m => m * eta) ?_ jk l
  intro m hm
  rw [Nat.cast_succ, add_mul, one_mul, add_sub_cancel_left]
  exact ((h.long d).first m hm z hz).2

theorem Clocks.prefix_time (h : Clocks) (hz : (J0,x) ∈ exits δ d) (hk : 0 < k)
    (l : k ≤ 16+d) :
    |totalTime k (J0,x) - nominal (delayed d) k| < sumAt tol d k := by
  simpa only [nominal, totalTime, sumAt, sub_zero] using h.segment hz hk l

private theorem total_budget : sumAt tol 0 16 = 31920/10^12 := by
  norm_num [sumAt, tol, delayed]

theorem Clocks.delayed_time (h : Clocks) (hz : (J0,x) ∈ exits δ d) :
    |totalTime (16+d) (J0,x) - (nominal (delayed 0) 16 + d*T 0)| <
      (31920 + d*1845)/10^12 := by
  have a := h.prefix_time hz (k:=16+d) (by omega) le_rfl
  rw [nominal_delay d (by decide), offset tol d (by decide), total_budget,
    show tol 0 = 1845/10^12 by rfl] at a
  exact a.trans_eq (by ring)

theorem Nearby.delayed_time (h : Nearby δ) (hz : z ∈ exits δ d) :
    |totalTime (16+d) z - (nominal (delayed 0) 16 + d*T 0)| <
      (80000 + d*5000)/10^12 := by
  have a := (h.long d).estimate (16+d) le_rfl (by omega) z hz
  rw [nominal_delay d (by decide)] at a
  refine a.trans_le ((mul_le_mul_of_nonneg_left eta_pos.2 (Nat.cast_nonneg _)).trans_eq ?_)
  push_cast
  ring

set_option maxHeartbeats 1500000 in
private theorem center16 :
    256738787713418/10^12 < nominal (delayed 0) 16 ∧
    nominal (delayed 0) 16 < 256738787713419/10^12 := by
  rw [show nominal (delayed 0) 16 = 0 + val (grid 15850307775895603729526823) +
    val (grid 15850307688994920293064986) + val (grid 15850307664330742862485366) +
    val (grid 15850307657330549000265897) + val (grid 15850307655343762682191213) +
    val (grid 15850307654780229601113322) + val (grid 15850307654632102090508994) +
    val (grid 15850307654980828392578626) + val (grid 15850307668004433246213228) +
    val (grid 15850308099182452297356790) + val (grid 15850322360685320374232295) +
    val (grid 15850794268261707563380869) + val (grid 15866635881281329172530966) +
    val (grid 18345191915479643520839039) + val (grid 16342832979398501281422795) +
    val (grid 15979933134836772223501442) by rfl]
  norm_num [val, grid, HH26.S]

private theorem affine {t a b : ℝ}
    (h : |t - (nominal (delayed 0) 16 + d*T 0)| < (a + d*b)/10^12) :
    ((256738787713418-a) + d*(15850307654632-b))/10^12 < t ∧
    t < ((256738787713419+a) + d*(15850307654633+b))/10^12 := by
  have z : 15850307654632/10^12 < T 0 ∧ T 0 < 15850307654633/10^12 := by
    rw [show T 0 = val (grid 15850307654632102090508994) by rfl]
    norm_num [val, grid, HH26.S]
  have l := mul_le_mul_of_nonneg_left z.1.le (Nat.cast_nonneg d)
  have r := mul_le_mul_of_nonneg_left z.2.le (Nat.cast_nonneg d)
  obtain ⟨a₁,a₂⟩ := abs_lt.mp h
  constructor
  · linarith only [a₁, l, center16.1]
  · linarith only [a₂, r, center16.2]

theorem Clocks.bounds (h : Clocks) (hz : (J0,x) ∈ exits δ d) :
    (256738787681498 + d*15850307652787)/10^12 < totalTime (16+d) (J0,x) ∧
    totalTime (16+d) (J0,x) < (256738787745339 + d*15850307656478)/10^12 := by
  convert affine (h.delayed_time hz) using 1 <;> norm_num

theorem Nearby.bounds (h : Nearby δ) (hz : z ∈ exits δ d) :
    (256738787633418 + d*15850307649632)/10^12 < totalTime (16+d) z ∧
    totalTime (16+d) z < (256738787793419 + d*15850307659633)/10^12 := by
  convert affine (h.delayed_time hz) using 1 <;> norm_num

theorem Clocks.sixteen (h : Clocks) (hz : (J0,x) ∈ exits δ 0) :
    256738787681498/10^12 < totalTime 16 (J0,x) ∧
    totalTime 16 (J0,x) < 256738787745339/10^12 := by
  simpa using h.bounds hz

theorem Nearby.sixteen (h : Nearby δ) (hz : z ∈ exits δ 0) :
    256738787633418/10^12 < totalTime 16 z ∧
    totalTime 16 z < 256738787793419/10^12 := by
  simpa using h.bounds hz

/-- The arrival clock alone distinguishes delays up to a billion loops,
even across two different currents in the same neighborhood. -/
theorem Nearby.ordered (h : Nearby δ) (hz : z ∈ exits δ d) (hw : w ∈ exits δ e)
    (lt : d < e) (cap : d ≤ 1000000000) :
    totalTime (16+d) z + 5 < totalTime (16+e) w := by
  have a : (d : ℝ) + 1 ≤ e := by exact_mod_cast lt
  have b : (d : ℝ) ≤ 1000000000 := by exact_mod_cast cap
  linarith only [a, b, (h.bounds hz).2, (h.bounds hw).1]

private theorem four_center :
    63418060609410/10^12 < nominal (delayed 0) 13 - nominal (delayed 0) 9 ∧
    nominal (delayed 0) 13 - nominal (delayed 0) 9 < 63418060609411/10^12 := by
  rw [show nominal (delayed 0) 13 = nominal (delayed 0) 9 +
    val (grid 15850308099182452297356790) + val (grid 15850322360685320374232295) +
    val (grid 15850794268261707563380869) + val (grid 15866635881281329172530966) by rfl]
  simp only [add_assoc, add_sub_cancel_left]
  norm_num [val, grid, HH26.S]

private theorem four_budget :
    sumAt tol 0 13 - sumAt tol 0 9 = 6975/10^12 := by
  norm_num [sumAt, tol, delayed]

theorem Clocks.four (h : Clocks) (hz : (J0,x) ∈ exits δ d) :
    63418060602435/10^12 < totalTime (13+d) (J0,x) - totalTime (9+d) (J0,x) ∧
    totalTime (13+d) (J0,x) - totalTime (9+d) (J0,x) < 63418060616386/10^12 := by
  have a := h.segment hz (j:=9+d) (k:=13+d) (by omega) (by omega)
  rw [nominal_delay d (by decide), nominal_delay d (by decide), add_sub_add_right_eq_sub,
    offset tol d (by decide), offset tol d (by decide), add_sub_add_right_eq_sub,
    four_budget] at a
  obtain ⟨l,r⟩ := abs_lt.mp a
  constructor
  · linarith only [l, four_center.1]
  · linarith only [r, four_center.2]

theorem Nearby.four (h : Nearby δ) (hz : z ∈ exits δ d) :
    63418060589410/10^12 < totalTime (13+d) z - totalTime (9+d) z ∧
    totalTime (13+d) z - totalTime (9+d) z < 63418060629411/10^12 := by
  have a := h.segment hz (j:=9+d) (k:=13+d) (by omega) (by omega)
  rw [nominal_delay d (by decide), nominal_delay d (by decide), add_sub_add_right_eq_sub] at a
  push_cast at a
  obtain ⟨l,r⟩ := abs_lt.mp a
  constructor
  · linarith only [l, four_center.1, eta_pos.2]
  · linarith only [r, four_center.2, eta_pos.2]

/-- The same four-flight interval also works without a prescribed past. -/
theorem Nearby.bridge_history (h : Nearby δ) :
    History (fun k => 3 + (k : ℤ)) 4 δ := by
  refine history ⟨?_,h.small,?_⟩
  · intro k hk
    unfold Valid
    omega
  · intro k hk J hJ
    refine h.all J hJ (3 + (k : ℤ)) (3 + ((k+1 : ℕ) : ℤ)) ?_ ?_
    · unfold HH.Edge
      omega
    · unfold Uncovered
      omega

private theorem standalone_center :
    63418060609410/10^12 < nominal (fun k => 3 + (k : ℤ)) 4 ∧
    nominal (fun k => 3 + (k : ℤ)) 4 < 63418060609411/10^12 := by
  have eq : nominal (fun k => 3 + (k : ℤ)) 4 =
      nominal (delayed 0) 13 - nominal (delayed 0) 9 := by
    change 0 + T 3 + T 4 + T 5 + T 6 =
      nominal (delayed 0) 9 + T 3 + T 4 + T 5 + T 6 - nominal (delayed 0) 9
    ring
  rw [eq]
  exact four_center

theorem Clocks.standalone (h : Clocks)
    (hz : (J0,x) ∈ stays (fun k => 3 + (k : ℤ)) 4 δ) :
    63418060602435/10^12 < totalTime 4 (J0,x) ∧ totalTime 4 (J0,x) < 63418060616386/10^12 := by
  have step (m : ℕ) (hm : m < 4) :
      |intervalTime m (J0,x) - T (3 + (m : ℤ))| < tol (3 + (m : ℤ)) :=
    h _ (by unfold Valid; omega) (by unfold Uncovered; omega) _ (hz.2 m hm.le)
  have a : |intervalTime 0 (J0,x) - T 3| < 1735/10^12 := step 0 (by decide)
  have b : |intervalTime 1 (J0,x) - T 4| < 1735/10^12 := step 1 (by decide)
  have c : |intervalTime 2 (J0,x) - T 5| < 1736/10^12 := step 2 (by decide)
  have e : |intervalTime 3 (J0,x) - T 6| < 1769/10^12 := step 3 (by decide)
  have bound : |totalTime 4 (J0,x) - nominal (fun k => 3 + (k : ℤ)) 4| < 6975/10^12 := by
    change |(0 + intervalTime 0 (J0,x) + intervalTime 1 (J0,x) + intervalTime 2 (J0,x) +
      intervalTime 3 (J0,x)) - (0 + T 3 + T 4 + T 5 + T 6)| < 6975/10^12
    rw [abs_lt] at a b c e ⊢
    constructor
    · linarith only [a.1, b.1, c.1, e.1]
    · linarith only [a.2, b.2, c.2, e.2]
  obtain ⟨l,r⟩ := abs_lt.mp bound
  constructor
  · linarith only [l, standalone_center.1]
  · linarith only [r, standalone_center.2]

theorem Nearby.standalone (h : Nearby δ) (hz : z ∈ stays (fun k => 3 + (k : ℤ)) 4 δ) :
    63418060589410/10^12 < totalTime 4 z ∧ totalTime 4 z < 63418060629411/10^12 := by
  have bound := h.bridge_history.estimate 4 le_rfl (by decide) z hz
  push_cast at bound
  obtain ⟨l,r⟩ := abs_lt.mp bound
  constructor
  · linarith only [l, standalone_center.1, eta_pos.2]
  · linarith only [r, standalone_center.2, eta_pos.2]

end HH11
#print axioms HH11.clocks
#print axioms HH11.Clocks.segment
#print axioms HH11.Nearby.segment
#print axioms HH11.Clocks.delayed_time
#print axioms HH11.Nearby.delayed_time
#print axioms HH11.Clocks.bounds
#print axioms HH11.Nearby.bounds
#print axioms HH11.Clocks.sixteen
#print axioms HH11.Nearby.sixteen
#print axioms HH11.Nearby.ordered
#print axioms HH11.Clocks.four
#print axioms HH11.Nearby.four
#print axioms HH11.Nearby.bridge_history
#print axioms HH11.Clocks.standalone
#print axioms HH11.Nearby.standalone

````

### `formal/AccumulationEleven.lean`

````lean
<!-- R11 formal/AccumulationEleven.lean 6792 e78edce575f0241c611d9f2844046bda4d88cf97b24c4715d8607359f1487bd1 -->
import PassageEleven

/-!
# Entire crossing intervals accumulate on a single trapped launch

Choose any continuous path across patch 20. Each delay gives a closed
interval of launch parameters mapping across patch 10. The intervals
are pairwise disjoint. Their endpoints therefore have a subsequence
converging to a common limit. That limit stays in patch 0 after entry.
Every neighborhood of it contains whole crossing intervals for
arbitrarily large delays, with all levels available at the same delay.
-/
noncomputable section
namespace HH11
open HHHit HH26 HHSection HH8 HH9 Set Filter Topology

variable {δ J : ℝ} {g : ℝ → State} {d : ℕ}

structure CrossingInterval (δ J : ℝ) (g : ℝ → State) (d : ℕ) (u w : ℝ) : Prop where
  inside : Icc u w ⊆ U
  positive : u < w
  live : MapsTo (fun s => (J,g s)) (Icc u w) (exits δ d)
  levels : ∀ r ∈ U, ∃ s ∈ Icc u w, ν 10 (visit (16+d) (J,g s)) = r

theorem Nearby.crossingInterval (h : Nearby δ) (hJ : |J-J0| ≤ δ)
    (gc : ContinuousOn g U) (gm : MapsTo g U (patch 20))
    (ends : HH.Ends (ν 20 (g (-1))) (ν 20 (g 1))) (d : ℕ) :
    ∃ u w, CrossingInterval δ J g d u w := by
  obtain ⟨u,w,lo,le,hi,live,cont,e⟩ := (h.long d).paths J hJ (-1) 1 (by norm_num) g gc gm ends
  rw [last_index] at e
  let f := fun s => ν 10 (visit (16+d) (J,g s))
  change HH.Ends (f u) (f w) at e
  have fc : ContinuousOn f (Icc u w) := (nu_cont _).comp_continuousOn cont
  refine ⟨u,w,Icc_subset_Icc lo hi,?_,live,?_⟩
  · apply le.lt_of_ne
    rintro rfl
    rcases e with ⟨p,q⟩|⟨p,q⟩ <;> norm_num [p] at q
  intro r hr
  change r ∈ f '' Icc u w
  rcases e with ⟨l,r'⟩|⟨l,r'⟩
  · exact intermediate_value_Icc le fc (show r ∈ Icc (f u) (f w) by rw [l,r']; exact hr)
  · exact intermediate_value_Icc' le fc (show r ∈ Icc (f w) (f u) by rw [l,r']; exact hr)

/-- Extract a subsequence on which both endpoints approach the same point. -/
private theorem together {u w : ℕ → ℝ} (C : ∀ d, CrossingInterval δ J g d (u d) (w d)) :
    ∃ x ∈ U, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 x) ∧ Tendsto (w ∘ φ) atTop (𝓝 x) := by
  have compact : IsCompact U := isCompact_Icc
  have within (n : ℕ) : (u n,w n) ∈ U ×ˢ U :=
    ⟨(C n).inside (left_mem_Icc.mpr (C n).positive.le),
      (C n).inside (right_mem_Icc.mpr (C n).positive.le)⟩
  obtain ⟨⟨x,y⟩,mem,φ,strict,conv⟩ := (compact.prod compact).tendsto_subseq within
  have a : Tendsto (u ∘ φ) atTop (𝓝 x) := conv.fst_nhds
  have b : Tendsto (w ∘ φ) atTop (𝓝 y) := conv.snd_nhds
  suffices x = y by
    subst y
    exact ⟨x,mem.1,φ,strict,a,b⟩
  have le := le_of_tendsto_of_tendsto' a b fun n => (C (φ n)).positive.le
  by_contra ne
  obtain ⟨t,l,r⟩ := exists_between (le.lt_of_ne ne)
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((a.eventually_lt_const l).and (b.eventually_const_lt r))
  have hit (k : ℕ) (hk : n ≤ k) : (J,g t) ∈ exits δ (φ k) :=
    (C (φ k)).live ⟨(hn k hk).1.le,(hn k hk).2.le⟩
  exact disjoint_left.mp (disjoint_exits δ (strict (Nat.lt_succ_self n)))
    (hit n le_rfl) (hit _ (Nat.le_succ n))

private theorem waiting_prefix {z : Aug} (hz : z ∈ exits δ d) {n : ℕ} (hn : n ≤ d) :
    z ∈ stays HH10.waiting n δ := by
  refine ⟨hz.1,?_⟩
  intro k hk
  have eq : HH10.waiting k = HH10.delayed d k := by
    unfold HH10.waiting HH10.delayed
    split_ifs <;> omega
  rw [eq]
  exact hz.2 k (by omega)

theorem trapped_gap {z w : Aug} (hz : z ∈ exits δ d) (hw : w ∈ HH10.trappedSet δ) :
    1/10^6 < dist (visit (13+d) z) (visit (13+d) w) := by
  have wp := (mem_iInter.mp hw (13+d)).2 (13+d) le_rfl
  rw [show HH10.waiting (13+d) = 0 by unfold HH10.waiting; split <;> omega] at wp
  rw [dist_comm]
  exact separation (show Valid 0 by norm_num [Valid]) (by decide)
    (patch_sub (by norm_num [Valid]) wp) (patch_sub (by norm_num [Valid]) (marker hz))

/-- A common return index is used to compare the two trajectories.
The elapsed times up to that index can differ. -/
structure Accumulation (δ J : ℝ) (g : ℝ → State) (x : ℝ) : Prop where
  inside : x ∈ U
  trapped : (J,g x) ∈ HH10.trappedSet δ
  intervals : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ d ≥ N, ∃ u w, CrossingInterval δ J g d u w ∧
    ∀ s ∈ Icc u w, dist s x < ε ∧ dist (g s) (g x) < ε ∧
      ∀ z ∈ HH10.trappedSet δ, 1/10^6 < dist (visit (13+d) (J,g s)) (visit (13+d) z)

theorem Nearby.accumulation (h : Nearby δ) (hJ : |J-J0| ≤ δ)
    (gc : ContinuousOn g U) (gm : MapsTo g U (patch 20))
    (ends : HH.Ends (ν 20 (g (-1))) (ν 20 (g 1))) :
    ∃ x, Accumulation δ J g x := by
  choose u w C using h.crossingInterval hJ gc gm ends
  obtain ⟨x,hx,φ,strict,a,b⟩ := together C
  have left (i : ℕ) := left_mem_Icc.mpr (C i).positive.le
  have unbounded := strict.tendsto_atTop
  refine ⟨x,hx,?_,?_⟩
  · have lim : Tendsto (u ∘ φ) atTop (𝓝[U] x) := tendsto_nhdsWithin_iff.mpr
      ⟨a,Eventually.of_forall fun i => (C (φ i)).inside (left _)⟩
    have pair : Tendsto (fun i => (J,g (u (φ i)))) atTop (𝓝 (J,g x)) :=
      tendsto_const_nhds.prodMk_nhds ((gc x hx).tendsto.comp lim)
    apply mem_iInter.mpr
    intro n
    apply (h.old.waiting_history n).compact.isClosed.mem_of_tendsto pair
    exact (unbounded.eventually (eventually_ge_atTop n)).mono fun i hi =>
      waiting_prefix ((C (φ i)).live (left _)) hi
  intro ε pos N
  obtain ⟨η,ηpos,close⟩ := Metric.continuousOn_iff.mp gc x hx ε pos
  let r := min η ε
  have rp : 0 < r := lt_min ηpos pos
  obtain ⟨i,le,lo,hi⟩ := ((unbounded.eventually (eventually_ge_atTop N)).and
    ((a.eventually_const_lt (sub_lt_self x rp)).and
     (b.eventually_lt_const (lt_add_of_pos_right x rp)))).exists
  refine ⟨φ i,le,u (φ i),w (φ i),C _,?_⟩
  intro s hs
  have sm : dist s x < r := by
    rw [Real.dist_eq,abs_lt]
    change x - r < u (φ i) at lo
    change w (φ i) < x + r at hi
    constructor <;> linarith only [lo,hi,hs.1,hs.2]
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp sm
  exact ⟨e₂,close s ((C _).inside hs) e₁,fun _ hz => trapped_gap ((C _).live hs) hz⟩

theorem Nearby.line_accumulation (h : Nearby δ) (hJ : |J-J0| ≤ δ)
    (b c : ℝ) (hb : b ∈ U) (hc : c ∈ U) :
    ∃ x, Accumulation δ J (fun s => tilt 20 (s,b,c)) x := by
  have v : Valid 20 := by norm_num [Valid]
  exact h.accumulation hJ
    ((tilt_cont _).comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
    (fun s hs => ⟨(s,b,c),⟨hs,hb,hc⟩,rfl⟩)
    (Or.inl ⟨read_tilt v _,read_tilt v _⟩)

end HH11

#print axioms HH11.Nearby.crossingInterval
#print axioms HH11.trapped_gap
#print axioms HH11.Nearby.accumulation
#print axioms HH11.Nearby.line_accumulation

````

### `formal/BranchEleven.lean`

````lean
<!-- R11 formal/BranchEleven.lean 6064 0a6569aa6a23f18fe807291e33a9f0f781f471ebeda4b9d17f64fd9f43b8139b -->
import LimitEleven
import LinksEleven

/-!
# A connected set of exits with an infinite past

At each finite depth retain *all* possible ends of histories that
looped at 0 for that long, then took successive returns to 10.
These terminal sets are nested. The connected crossings they contain
need not be nested. First find a limiting crossing in state space,
then recover an entire past in each fiber by compactness.
-/
noncomputable section
namespace HH11
open HHHit HH26 HHSection HH8 HH9 Set

namespace Back
def label (k : ℤ) := min 10 (max 0 k)
def box : Set (ℤ → State) := {x | ∀ k, x k ∈ patch (label k)}
def link (J : ℝ) (k : ℤ) : Set (ℤ → State) :=
  if k < 10 then HH.edgeSet (nextAt J) (patch (label k)) k else univ
def ends (J : ℝ) (n : ℕ) : Set State :=
  (fun x : ℤ → State => x 10) '' (box ∩ ⋂ k ≥ -(n:ℤ), link J k)
def face (v : ℝ) : Set State := {x | ν 10 x = v}

variable {δ J : ℝ}
theorem closed (h : Nearby δ) (hJ : |J-J0| ≤ δ) (k : ℤ) : IsClosed (link J k) := by
  unfold link
  split
  · rename_i hk
    have v : Valid (label k) := by unfold Valid label; omega
    have s : StripAt J (label k) (label (k+1)) := by
      apply h.all J hJ
      · unfold HH.Edge label; omega
      · unfold Uncovered label; omega
    exact HH.edgeClosed (patch_compact _) (Joint.next_cont v (hJ.trans h.small) s) _
  · exact isClosed_univ

theorem compact : IsCompact box :=
  isCompact_pi_infinite (s := fun k => patch (label k)) (fun _ => patch_compact _)

theorem finiteCompact (h : Nearby δ) (hJ : |J-J0| ≤ δ) (n : ℕ) :
    IsCompact (ends J n) :=
  (compact.inter_right (isClosed_iInter fun k => isClosed_iInter fun _ =>
    closed h hJ k)).image (continuous_apply 10)

theorem decreasing (J : ℝ) : Antitone (ends J) := by
  intro m n mn v hv
  obtain ⟨x,⟨mem,ok⟩,rfl⟩ := hv
  exact ⟨x,⟨mem,mem_iInter₂.mpr fun k hk => mem_iInter₂.mp ok k (by omega)⟩,rfl⟩

theorem reaches {n : ℕ} {v : State} (live : (J,v) ∈ exits δ n) :
    visit (16+n) (J,v) ∈ ends J n := by
  let a : ℤ → ℕ := fun k => min (16+n) (6+(k+n).toNat)
  let x : ℤ → State := fun k => visit (a k) (J,v)
  have mem : x ∈ box := by
    intro k
    have hit := live.2 (a k) (min_le_left _ _)
    have e : HH10.delayed n (a k) = label k := by
      unfold HH10.delayed a label
      split_ifs <;> omega
    rw [e] at hit
    exact hit
  refine ⟨x,⟨mem,mem_iInter₂.mpr ?_⟩,?_⟩
  · intro k hk
    unfold link
    split
    · rename_i lt
      refine ⟨mem k,?_⟩
      have e : a (k+1) = (a k).succ := by unfold a; omega
      unfold x
      rw [e,visit]
    · exact mem_univ _
  · change visit (a 10) (J,v) = _
    rw [show a 10 = 16+n by unfold a; omega]

theorem crossing (h : Nearby δ) (hJ : |J-J0| ≤ δ) (n : ℕ) :
    ∃ C ⊆ ends J n, IsConnected C ∧ (C ∩ face (-1)).Nonempty ∧ (C ∩ face 1).Nonempty := by
  let p := HH10.delayed n
  let g : ℝ → State := fun t => tilt (p 0) (t,0,0)
  have zero : (0 : ℝ) ∈ U := by norm_num [U]
  have v : Valid (p 0) := delayed_valid n 0 (Nat.zero_le _)
  have gc : Continuous g :=
    (tilt_cont _).comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have gm : MapsTo g U (patch (p 0)) := fun t ht => ⟨(t,0,0),⟨ht,zero,zero⟩,rfl⟩
  have e : HH.Ends (ν (p 0) (g (-1))) (ν (p 0) (g 1)) :=
    Or.inl ⟨read_tilt v _,read_tilt v _⟩
  obtain ⟨u,w,_,uw,_,live,ct,hit⟩ :=
    (h.long n).paths J hJ (-1) 1 (by norm_num) g gc.continuousOn gm e
  rw [last_index] at hit
  let f := fun t => visit (16+n) (J,g t)
  have left : f u ∈ f '' Icc u w := mem_image_of_mem f (left_mem_Icc.mpr uw)
  have right : f w ∈ f '' Icc u w := mem_image_of_mem f (right_mem_Icc.mpr uw)
  refine ⟨f '' Icc u w,?_,(isConnected_Icc uw).image _ ct,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact reaches (live ht)
  · rcases hit with ⟨l,r⟩|⟨r,l⟩
    · exact ⟨⟨_,left,l⟩,⟨_,right,r⟩⟩
    · exact ⟨⟨_,right,l⟩,⟨_,left,r⟩⟩

theorem lift (h : Nearby δ) (hJ : |J-J0| ≤ δ) {v : State} (hv : v ∈ ⋂ n, ends J n) :
    ∃ x, Escape J (ν 10 v) x ∧ x 10 = v := by
  let L : Set (ℤ → State) := {x | x 10 = v}
  have cl : IsClosed L := isClosed_eq (continuous_apply 10) continuous_const
  have finite : ∀ u : Finset ℤ, ((box ∩ L) ∩ ⋂ k ∈ u, link J k).Nonempty := by
    intro u
    let n := u.sup Int.natAbs
    obtain ⟨y,⟨mem,ok⟩,out⟩ := mem_iInter.mp hv n
    refine ⟨y,⟨mem,out⟩,mem_iInter₂.mpr ?_⟩
    intro k hk
    have le : k.natAbs ≤ n := Finset.le_sup (f := Int.natAbs) hk
    exact mem_iInter₂.mp ok k (by omega)
  obtain ⟨y,⟨mem,out⟩,ok⟩ :=
    (compact.inter_right cl).inter_iInter_nonempty (link J) (closed h hJ) finite
  change y 10 = v at out
  refine ⟨y,?_,out⟩
  rw [← out]
  apply h.of_links hJ mem
  intro k hk
  have s := mem_iInter.mp ok k
  unfold link at s
  rw [if_pos hk] at s
  exact s.2

end Back

theorem Nearby.branch {δ J : ℝ} (h : Nearby δ) (hJ : |J-J0| ≤ δ) :
    ∃ K ⊆ patch 10, IsCompact K ∧ IsConnected K ∧ ν 10 '' K = U ∧
      ∀ v ∈ K, ∃ x, Escape J (ν 10 v) x ∧ x 10 = v := by
  have cl : ∀ v, IsClosed (Back.face v) :=
    fun _ => isClosed_eq (nu_cont 10) continuous_const
  obtain ⟨K,sub,cp,cn,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ :=
    spanning (Back.ends J) _ _ (Back.finiteCompact h hJ) (Back.decreasing J)
      (cl (-1)) (cl 1) (Back.crossing h hJ)
  have lift := fun v (hv : v ∈ K) => Back.lift h hJ (sub hv)
  have inside : K ⊆ patch 10 := by
    intro v hv
    obtain ⟨x,s,rfl⟩ := lift v hv
    simpa using s.location 10 le_rfl
  refine ⟨K,inside,cp,cn,Subset.antisymm ?_ ?_,lift⟩
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨q,hq,rfl⟩ := inside hv
    rw [read_tilt (by unfold Valid; omega)]
    exact hq.1
  · change ν 10 a = -1 at ea
    change ν 10 b = 1 at eb
    have covers := cn.isPreconnected.intermediate_value ha hb (nu_cont 10).continuousOn
    rw [ea,eb] at covers
    exact covers
end HH11

#print axioms HH11.Nearby.branch

````

### `formal/BundleEleven.lean`

````lean
<!-- R11 formal/BundleEleven.lean 6697 4c8d7b81af3442ecefadc94befef85db5dc64f2f28404cd41feaac6165bf8be0 -->
import HistoryEleven

/-!
# Continuous families with the terminal state as parameter

Recover every earlier visit by inverting finitely many compact return
maps. For each real time choose one visit far enough in the past.
Its elapsed time varies continuously, so the same visit also works
nearby. This proves joint continuity of the whole solution family.
On any compact set of terminal states and bounded closed interval of
time the evaluation map is a closed embedding.
-/
noncomputable section
namespace HH11
open HHHit HH26 HHSection HH8 HH9 Set Filter Topology

variable {δ J : ℝ} {K : Set State} {X : K → ℤ → State} {Y : K → ℝ → State}

private theorem readBack (h : Nearby δ) (hJ : |J-J0| ≤ δ)
    (e : ∀ a : K, Escape J (ν 10 a) (X a)) (endpt : ∀ a : K, X a 10 = a)
    (i : ℤ) (hi : i ≤ 10) : Continuous (fun a => X a i) := by
  suffices back : ∀ n : ℕ, Continuous (fun a => X a (10-n)) by
    have eq : (10:ℤ) - (↑(10-i).toNat : ℤ) = i := by omega
    simpa only [eq] using back (10-i).toNat
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero,sub_zero,endpt] using
      (continuous_subtype_val : Continuous (fun a : K => (a:State)))
  | succ n ih =>
    let j : ℤ := 10 - ↑(n+1)
    have hj : j < 10 := by unfold j; omega
    have valid : Valid (max 0 j) := by unfold Valid; omega
    have strip : StripAt J (max 0 j) (max 0 (j+1)) :=
      h.all J hJ _ _ (by unfold HH.Edge; omega) (by unfold Uncovered; omega)
    obtain ⟨f,hf⟩ := Joint.embed valid (hJ.trans h.small) strip
    let z : K → patch (max 0 j) := fun a => ⟨X a j,(e a).location j hj.le⟩
    have eq (a : K) : (f (z a)).val = X a (10-n) := by
      rw [hf]
      exact ((e a).step j hj).trans (congrArg (X a) (by unfold j; omega))
    have ct : Continuous (fun a => (f (z a)).val) := by simpa only [eq] using ih
    have cf : Continuous (fun a => f (z a)) := ct.subtype_mk (fun a => (f (z a)).property)
    have cz : Continuous z := by simpa only [Function.comp_def,Homeomorph.symm_apply_apply]
      using f.symm.continuous.comp cf
    exact continuous_subtype_val.comp cz

private theorem joint (h : Nearby δ) (hJ : |J-J0| ≤ δ)
    (e : ∀ a : K, Escape J (ν 10 a) (X a)) (endpt : ∀ a : K, X a 10 = a)
    (sol : ∀ a : K, EscapeSolution J (X a) (Y a)) :
    Continuous (fun p : K × ℝ => Y p.1 p.2) := by
  have earlier := readBack h hJ e endpt
  have clocks : ∀ n : ℕ, Continuous (fun a => HH10.pastClock J (X a) n) := by
    intro n
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      have c : Continuous (fun a => (J,X a (2-n))) :=
        continuous_const.prodMk (earlier _ (by omega))
      exact (Joint.continuous_elapsed.comp_continuous c
        (fun a => ((e a).physical (2-n) (by omega)).1)).add ih
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,t⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (-t/15)
  let time := fun p : K × ℝ => p.2 + HH10.pastClock J (X p.1) n
  have pos : 0 < time (a,t) := by
    change 0 < t + HH10.pastClock J (X a) n
    linarith only [hn,((e a).old.clockBounds n).1]
  have ct : Continuous time := continuous_snd.add ((clocks n).comp continuous_fst)
  have cv : Continuous (fun p : K × ℝ => X p.1 (3-n)) :=
    (earlier _ (by omega)).comp continuous_fst
  apply ((flow_complete (show Wide J from hJ.trans h.small)).joint.comp
    (cv.prodMk ct)).continuousAt.congr_of_eventuallyEq
  filter_upwards [ct.continuousAt.eventually (lt_mem_nhds pos)] with p hp
  have eq := (sol p.1).old.restart (-HH10.pastClock J (X p.1) n) (time p) hp.le
  rw [(sol p.1).old.visits,show -HH10.pastClock J (X p.1) n + time p = p.2 by
    unfold time; ring] at eq
  exact eq.symm

private theorem distinct (e : ∀ a : K, Escape J (ν 10 a) (X a))
    (endpt : ∀ a : K, X a 10 = a) (sol : ∀ a : K, EscapeSolution J (X a) (Y a)) :
    Function.Injective (fun p : K × ℝ => Y p.1 p.2) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ eq
  change Y a s = Y b t at eq
  obtain ⟨_,times⟩ := (sol a).separate (e a) (sol b) (e b) eq
  subst t
  have equal : Y a 0 = Y b 0 := by
    rcases le_total 0 s with hs|hs
    · have comp := flow_complete (show Wide J from ((e a).physical 0 (by decide)).1.1)
      apply comp.injOn hs ((sol a).old.safe _) ((sol b).old.safe _)
      change flow J (Y a 0,s) = flow J (Y b 0,s)
      rw [(sol a).old.restart _ _ hs,(sol b).old.restart _ _ hs,zero_add,eq]
    · have same := congrArg (fun v => flow J (v,-s)) eq
      rwa [(sol a).old.restart _ _ (neg_nonneg.mpr hs),(sol b).old.restart _ _
        (neg_nonneg.mpr hs),add_neg_cancel] at same
  rw [(sol a).old.terminal,(sol b).old.terminal] at equal
  refine Prod.ext (Subtype.ext ?_) rfl
  calc
    (a:State) = X a 10 := (endpt _).symm
    _ = visit 7 (J,X a 3) := ((e a).segment 3 7 (by decide)).1.symm
    _ = visit 7 (J,X b 3) := by rw [equal]
    _ = X b 10 := ((e b).segment 3 7 (by decide)).1
    _ = (b:State) := endpt _

/-- Parameterize by terminal states. Unlike a mere level, a terminal
state determines every predecessor. No injectivity of the level
coordinate on the set of terminal states is necessary. -/
theorem Nearby.bundle (h : Nearby δ) (hJ : |J-J0| ≤ δ) (K : Set State)
    (realized : ∀ v ∈ K, ∃ x, Escape J (ν 10 v) x ∧ x 10 = v) :
    ∃ (X : K → ℤ → State) (Y : K → ℝ → State),
      (∀ a : K, Escape J (ν 10 a) (X a) ∧ X a 10 = a ∧ EscapeSolution J (X a) (Y a) ∧
        ∀ t, field J (Y a t) ≠ 0) ∧
      Continuous (fun p : K × ℝ => Y p.1 p.2) ∧
      Function.Injective (fun p : K × ℝ => Y p.1 p.2) := by
  choose X e endpt using fun a : K => realized a a.property
  choose Y sol using fun a : K => (e a).entire
  exact ⟨X,Y,fun a => ⟨e a,endpt a,sol a,(sol a).old.regular (e a).old⟩,
    joint h hJ e endpt sol,distinct e endpt sol⟩

/-- A terminal state and time can be recovered continuously on any
compact time window over a compact set of terminal states. -/
theorem embeddedInterval (cp : IsCompact K) {Y : K → ℝ → State}
    (ct : Continuous (fun p : K × ℝ => Y p.1 p.2))
    (inj : Function.Injective (fun p : K × ℝ => Y p.1 p.2)) (a b : ℝ) :
    IsClosedEmbedding (fun p : K × Icc a b => Y p.1 p.2) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp cp
  have restrict : Continuous (fun p : K × Icc a b => (p.1,(p.2:ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  apply (ct.comp restrict).isClosedEmbedding
  intro p q eq
  have same := inj eq
  have first := congrArg Prod.fst same
  have second := congrArg Prod.snd same
  exact Prod.ext first (Subtype.ext second)

end HH11
#print axioms HH11.Nearby.bundle
#print axioms HH11.embeddedInterval

````

### `formal/HistoryEleven.lean`

````lean
<!-- R11 formal/HistoryEleven.lean 9393 5f1f008ede1ac706af6f6fba9d8b630e804a9a51277841aaba69ebef0057708b -->
import PassageEleven
import HistoryTen

/-!
# A prescribed exit through the four new links

First impose the terminal condition in patch 10 and send the beginning
of the waiting time to the infinite past. Use the patch-3 visit for
the origin of physical time. The earlier separation argument at 3
aligns the clocks of any intersecting pair of solutions. Uniqueness
then forces the same visit to 3, hence also the same visit to 10.
-/
noncomputable section
namespace HH11
open HHHit HH26 HHSection HH8 HH9 Set

/-- Visit indices through 10 give section states. Nothing is required of
the array at larger indices. All nonpositive visits lie in patch 0. -/
structure Escape (J r : ℝ) (x : ℤ → State) : Prop where
  location : ∀ k ≤ 10, x k ∈ patch (max 0 k)
  level : ν 10 (x 10) = r
  step : ∀ k < 10, nextAt J (x k) = x (k+1)
  physical : ∀ k < 10, Joint.StartsAt (J,x k) ∧ FirstAt J (x k) (waitAt J (x k)) ∧
    |waitAt J (x k) - T (max 0 k)| < eta ∧ 15 < waitAt J (x k) ∧
    waitAt J (x k) < 19 ∧ flow J (x k,waitAt J (x k)) = x (k+1)

/-- Patch 3 marks time zero. The remaining seven upward returns take
the same solution through patches 4 to 10. -/
structure EscapeSolution (J : ℝ) (x : ℤ → State) (y : ℝ → State) : Prop where
  old : HH10.EscapeSolution J x y
  onward : ∀ n : ℕ, n ≤ 7 → y (totalTime n (J,x 3)) = x (3+n)

variable {δ J r : ℝ} {x : ℤ → State}

theorem Escape.old (e : Escape J r x) : HH10.Escape J (ν 3 (x 3)) x := by
  refine ⟨?_,e.location 1 (by decide),e.location 2 (by decide),e.location 3 (by decide),rfl,
    fun k hk => e.step k (by omega), fun k hk => e.physical k (by omega)⟩
  intro k hk
  simpa only [max_eq_left hk] using e.location k (by omega)

private def labelAt (k : ℤ) : ℤ := min 10 (max 0 k)

private theorem outgoing (h : Nearby δ) (hJ : |J-J0| ≤ δ) (k : ℤ) (hk : k < 10) :
    Valid (labelAt k) ∧ StripAt J (labelAt k) (labelAt (k+1)) := by
  refine ⟨by unfold Valid labelAt; omega,h.all J hJ _ _ ?_ ?_⟩
  · unfold HH.Edge labelAt
    omega
  · unfold Uncovered labelAt
    omega

/-- The start of the finite flight is moved farther into the past as
more matching conditions are imposed. The level constraint never moves. -/
private theorem aligned (h : Nearby δ) (hJ : |J-J0| ≤ δ) (hr : r ∈ U) (u : Finset ℤ) :
    ∃ x : ℤ → State, (∀ k, x k ∈ patch (labelAt k)) ∧ ν 10 (x 10) = r ∧
      ∀ k ∈ u, k < 10 → nextAt J (x k) = x (k+1) := by
  let d := u.sup Int.natAbs
  obtain ⟨s,_,live,out⟩ := h.line d J hJ r r r hr hr hr
  let z : Aug := (J,tilt 20 (s,r,r))
  let atTime : ℤ → ℕ := fun k => min (16+d) (6+(k+d).toNat)
  refine ⟨fun k => visit (atTime k) z,?_,?_,?_⟩
  · intro k
    have hit := live.2 (atTime k) (min_le_left _ _)
    have e : HH10.delayed d (atTime k) = labelAt k := by
      unfold HH10.delayed atTime labelAt
      split_ifs <;> omega
    rw [e] at hit
    exact hit
  · dsimp only
    rw [show atTime 10 = 16+d by unfold atTime; omega]
    exact out
  · intro k hu hk
    have le : k.natAbs ≤ d := Finset.le_sup (f := Int.natAbs) hu
    have e : atTime (k+1) = (atTime k).succ := by unfold atTime; omega
    dsimp only
    rw [e,visit]

set_option maxHeartbeats 1000000 in
theorem Nearby.escape (h : Nearby δ) (hJ : |J-J0| ≤ δ) (r : ℝ) (hr : r ∈ U) :
    ∃ x, Escape J r x := by
  have wide : Wide J := hJ.trans h.small
  let W : Set (ℤ → State) := {x | ∀ k, x k ∈ patch (labelAt k)}
  have cw : IsCompact W := isCompact_pi_infinite (s := fun k => patch (labelAt k))
    (fun _ => patch_compact _)
  let L : Set (ℤ → State) := {x | ν 10 (x 10) = r}
  have cl : IsClosed L := isClosed_eq ((nu_cont 10).comp (continuous_apply 10)) continuous_const
  let C : ℤ → Set (ℤ → State) := fun k =>
    if k < 10 then HH.edgeSet (nextAt J) (patch (labelAt k)) k else univ
  have cc : ∀ k, IsClosed (C k) := by
    intro k
    unfold C
    split
    · rename_i hk
      obtain ⟨v,s⟩ := outgoing h hJ k hk
      exact HH.edgeClosed (patch_compact _) (Joint.next_cont v wide s) _
    · exact isClosed_univ
  have finite : ∀ u : Finset ℤ, ((W ∩ L) ∩ ⋂ k ∈ u, C k).Nonempty := by
    intro u
    obtain ⟨y,mem,level,step⟩ := aligned h hJ hr u
    refine ⟨y,⟨mem,level⟩,mem_iInter₂.mpr ?_⟩
    intro k hk
    unfold C
    split
    · rename_i lt
      exact ⟨mem k,step k hk lt⟩
    · exact mem_univ _
  obtain ⟨y,⟨mem,level⟩,matchAll⟩ := (cw.inter_right cl).inter_iInter_nonempty C cc finite
  have step (k : ℤ) (hk : k < 10) : nextAt J (y k) = y (k+1) := by
    have link := mem_iInter.mp matchAll k
    rw [show C k = _ from if_pos hk] at link
    exact link.2
  refine ⟨y,?_,level,step,?_⟩
  · intro k hk
    have p := mem k
    rw [show labelAt k = max 0 k by unfold labelAt; omega] at p
    exact p
  intro k hk
  obtain ⟨v,s⟩ := outgoing h hJ k hk
  refine ⟨Joint.starts v wide s (mem k),?_⟩
  have witness : ∃ t, FirstAt J (y k) t ∧ |t - T (labelAt k)| < eta := by
    obtain ⟨q,hq,eq⟩ := mem k
    obtain ⟨_,t,hit,err,_⟩ := s q hq
    rw [← eq]
    exact ⟨t,hit,err⟩
  obtain ⟨t,hit,err⟩ := witness
  obtain ⟨_,_,_,lo,hi⟩ := center_box v
  obtain ⟨a,b⟩ := abs_lt.mp err
  rw [waitAt,Joint.duration hit,← show labelAt k = max 0 k by unfold labelAt; omega]
  refine ⟨hit,err,?_,?_,(Joint.returned hit).symm.trans (step k hk)⟩ <;>
    linarith only [a,b,lo,hi,eta_pos.2]

/-- Every finite portion is one physical flow segment. Its duration grows
at least linearly with the number of visits, including into the past. -/
theorem Escape.segment (e : Escape J r x) (i : ℤ) (n : ℕ) (hi : i+n ≤ 10) :
    visit n (J,x i) = x (i+n) ∧
    15 * (n:ℝ) ≤ totalTime n (J,x i) ∧ totalTime n (J,x i) ≤ 19 * (n:ℝ) ∧
    flow J (x i,totalTime n (J,x i)) = x (i+n) := by
  have wide : Wide J := (e.physical 0 (by decide)).1.1
  have comp := flow_complete wide
  induction n with
  | zero => simp [visit,totalTime,comp.start]
  | succ n ih =>
    obtain ⟨atN,lo,up,eq⟩ := ih (by omega)
    have lt : i+n < 10 := by omega
    obtain ⟨_,f,_,a,b,arr⟩ := e.physical _ lt
    have safe : Safe (x i) := (e.physical i (by omega)).1.2.1
    have nonneg := (mul_nonneg (by norm_num : (0:ℝ) ≤ 15) (Nat.cast_nonneg n)).trans lo
    have clock : intervalTime n (J,x i) = waitAt J (x (i+n)) := by
      rw [intervalTime,recordAt,atN]
      rfl
    rw [Nat.cast_succ,← add_assoc,visit,atN,totalTime,clock,Nat.cast_succ]
    refine ⟨e.step _ lt,?_,?_,?_⟩
    · linarith only [lo,a]
    · linarith only [up,b]
    · rw [comp.add safe nonneg f.pos.le,eq,arr]

theorem Escape.entire (e : Escape J r x) : ∃ y, EscapeSolution J x y := by
  obtain ⟨y,o⟩ := e.old.entire
  refine ⟨y,o,?_⟩
  intro n hn
  obtain ⟨_,lo,_,arr⟩ := e.segment 3 n (by omega)
  have f := o.restart 0 (totalTime n (J,x 3))
    ((mul_nonneg (by norm_num : (0:ℝ) ≤ 15) (Nat.cast_nonneg n)).trans lo)
  rw [o.terminal,zero_add] at f
  exact f.symm.trans arr

variable {q : ℝ} {w : ℤ → State} {y z : ℝ → State}

/-- A meeting, with or without a time shift, first identifies the
patch-3 clocks. The seven subsequent returns then agree as well. -/
theorem EscapeSolution.separate (a : EscapeSolution J x y) (e : Escape J r x)
    (b : EscapeSolution J w z) (f : Escape J q w) {s t : ℝ} (eq : y s = z t) :
    r = q ∧ s = t := by
  have times := (a.old.separate e.old b.old f.old eq).2
  subst t
  have equal : y 0 = z 0 := by
    rcases le_total 0 s with hs|hs
    · have comp := flow_complete (show Wide J from (e.physical 0 (by decide)).1.1)
      apply comp.injOn hs (a.old.safe _) (b.old.safe _)
      change flow J (y 0,s) = flow J (z 0,s)
      rw [a.old.restart _ _ hs,b.old.restart _ _ hs,zero_add,eq]
    · have same := congrArg (fun v => flow J (v,-s)) eq
      rwa [a.old.restart _ _ (neg_nonneg.mpr hs),b.old.restart _ _ (neg_nonneg.mpr hs),
        add_neg_cancel] at same
  rw [a.old.terminal,b.old.terminal] at equal
  have last : x 10 = w 10 := by
    calc
      x 10 = visit 7 (J,x 3) := (e.segment 3 7 (by decide)).1.symm
      _ = visit 7 (J,w 3) := by rw [equal]
      _ = w 10 := (f.segment 3 7 (by decide)).1
  exact ⟨e.level.symm.trans ((congrArg (ν 10) last).trans f.level),rfl⟩

/-- A family of geometrically disjoint nonperiodic solutions. The
parameter is the tilted level at patch 10. A continuous choice of
the solution as a function of that parameter is not required. -/
theorem Nearby.escapeFamily (h : Nearby δ) (hJ : |J-J0| ≤ δ) :
    ∃ (X : U → ℤ → State) (Y : U → ℝ → State),
      (∀ a : U, Escape J a (X a) ∧ EscapeSolution J (X a) (Y a) ∧
        ∀ t, field J (Y a t) ≠ 0) ∧
      Function.Injective (fun p : U × ℝ => Y p.1 p.2) := by
  choose X ex using fun a : U => h.escape hJ a a.property
  choose Y sol using fun a : U => (ex a).entire
  refine ⟨X,Y,fun a => ⟨ex a,sol a,(sol a).old.regular (ex a).old⟩,?_⟩
  rintro ⟨a,s⟩ ⟨b,t⟩ eq
  obtain ⟨level,time⟩ := (sol a).separate (ex a) (sol b) (ex b) (s := s) (t := t) eq
  exact Prod.ext (Subtype.ext level) time

end HH11

#print axioms HH11.Nearby.escape
#print axioms HH11.Escape.old
#print axioms HH11.Escape.segment
#print axioms HH11.Escape.entire
#print axioms HH11.EscapeSolution.separate
#print axioms HH11.Nearby.escapeFamily

````

### `formal/LimitEleven.lean`

````lean
<!-- R11 formal/LimitEleven.lean 4926 3c8ca7093c4c8a1dadf947f03df77c5dfcf697408839e0c8e84036d1ee88ae85 -->
import RouteTen

/-!
# A crossing survives decreasing compact constraints

Only the allowed sets need to be nested. The connected witnesses
may move between components as the constraints grow.
-/

noncomputable section
namespace HH11
open Set Filter Topology

variable {X : Type} [MetricSpace X]

private theorem coverStage (A : ℕ → Set X) (cp : ∀ n, IsCompact (A n))
    (dec : Antitone A) {s : Set X} (op : IsOpen s)
    (sub : (⋂ n, A n) ⊆ s) : ∃ n, A n ⊆ s := by
  by_contra bad
  have ne : ∀ n, (A n ∩ sᶜ).Nonempty := by
    intro n
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp (not_exists.mp bad n)
    exact ⟨x, hx, hn⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => A n ∩ sᶜ) (fun n => inter_subset_inter_left _ (dec (Nat.le_succ n)))
    ne ((cp 0).inter_right op.isClosed_compl)
    (fun n => (cp n).isClosed.inter op.isClosed_compl)
  exact (mem_iInter.mp hx 0).2 (sub (mem_iInter.mpr fun n => (mem_iInter.mp hx n).1))

/-- If every finite stage contains a connected set reaching both closed
faces then a compact connected set reaches both in the intersection. -/
theorem spanning (A : ℕ → Set X) (L R : Set X) (cp : ∀ n, IsCompact (A n))
    (dec : Antitone A) (l : IsClosed L) (r : IsClosed R)
    (each : ∀ n, ∃ C ⊆ A n, IsConnected C ∧ (C ∩ L).Nonempty ∧ (C ∩ R).Nonempty) :
    ∃ C ⊆ ⋂ n, A n, IsCompact C ∧ IsConnected C ∧ (C ∩ L).Nonempty ∧ (C ∩ R).Nonempty := by
  choose C incl conn meetL meetR using each
  choose x hx using meetL
  choose y hy using meetR
  -- Take both face limits along the same subsequence.
  have pairs (n : ℕ) : (x n, y n) ∈ A 0 ×ˢ A 0 :=
    ⟨dec (Nat.zero_le n) (incl n (hx n).1), dec (Nat.zero_le n) (incl n (hy n).1)⟩
  obtain ⟨p, _, φ, hφ, hp⟩ := ((cp 0).prod (cp 0)).tendsto_subseq
    (x := fun n => (x n, y n)) pairs
  have tx : Tendsto (fun n => x (φ n)) atTop (𝓝 p.1) := hp.fst_nhds
  have ty : Tendsto (fun n => y (φ n)) atTop (𝓝 p.2) := hp.snd_nhds
  let B := ⋂ n, A n
  have bx : p.1 ∈ B := mem_iInter.mpr fun n => (cp n).isClosed.mem_of_tendsto tx <| by
    filter_upwards [eventually_ge_atTop n] with k hk
    exact dec (hk.trans (hφ.id_le k)) (incl _ (hx _).1)
  have by' : p.2 ∈ B := mem_iInter.mpr fun n => (cp n).isClosed.mem_of_tendsto ty <| by
    filter_upwards [eventually_ge_atTop n] with k hk
    exact dec (hk.trans (hφ.id_le k)) (incl _ (hy _).1)
  have lx : p.1 ∈ L := l.mem_of_tendsto tx (Eventually.of_forall (fun n => (hx (φ n)).2))
  have ry : p.2 ∈ R := r.mem_of_tendsto ty (Eventually.of_forall (fun n => (hy (φ n)).2))
  have cB : IsCompact B := (cp 0).of_isClosed_subset
    (isClosed_iInter fun n => (cp n).isClosed) (iInter_subset A 0)
  let : CompactSpace B := isCompact_iff_compactSpace.mp cB
  let a : B := ⟨p.1, bx⟩
  let b : B := ⟨p.2, by'⟩
  -- In a compact Hausdorff space a clopen partition detects distinct components.
  have reach : b ∈ connectedComponent a := by
    rw [connectedComponent_eq_iInter_isClopen]
    refine mem_iInter.mpr ?_
    rintro ⟨S, hS, ha⟩
    change b ∈ S
    by_contra hb
    have d : Disjoint ((Subtype.val : B → X) '' S) (Subtype.val '' Sᶜ) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, eq⟩
      have e : v = u := Subtype.ext eq
      exact hv (e.symm ▸ hu)
    have cv : Continuous (Subtype.val : B → X) := continuous_subtype_val
    obtain ⟨U, V, oU, oV, hU, hV, dUV⟩ := normal_separation
      (hS.isClosed.isCompact.image cv).isClosed (hS.compl.isClosed.isCompact.image cv).isClosed d
    have sub : B ⊆ U ∪ V := by
      intro z hz
      by_cases h : (⟨z, hz⟩ : B) ∈ S
      · exact Or.inl (hU ⟨⟨z, hz⟩, h, rfl⟩)
      · exact Or.inr (hV ⟨⟨z, hz⟩, h, rfl⟩)
    -- This partition would already disconnect a single finite witness.
    obtain ⟨n, hn⟩ := coverStage A cp dec (oU.union oV) sub
    have xu : ∀ᶠ k in atTop, x (φ k) ∈ U := tx.eventually (oU.mem_nhds (hU ⟨a, ha, rfl⟩))
    have yv : ∀ᶠ k in atTop, y (φ k) ∈ V := ty.eventually (oV.mem_nhds (hV ⟨b, hb, rfl⟩))
    obtain ⟨k, hkn, xk, yk⟩ := ((eventually_ge_atTop n).and (xu.and yv)).exists
    have coverC : C (φ k) ⊆ U ∪ V := (incl _).trans ((dec (hkn.trans (hφ.id_le k))).trans hn)
    obtain ⟨z, _, hzu, hzv⟩ := (conn (φ k)).isPreconnected U V oU oV coverC
      ⟨x _, (hx _).1, xk⟩ ⟨y _, (hy _).1, yk⟩
    exact Set.disjoint_left.mp dUV hzu hzv
  refine ⟨Subtype.val '' connectedComponent a, ?_,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    ⟨p.1, ⟨a, mem_connectedComponent, rfl⟩, lx⟩, ⟨p.2, ⟨b, reach, rfl⟩, ry⟩⟩
  rintro _ ⟨q, _, rfl⟩
  exact q.property

end HH11
#print axioms HH11.spanning

````

### `formal/LinksEleven.lean`

````lean
<!-- R11 formal/LinksEleven.lean 1491 361516ba37af518fb483165413b92aef51f163c33b867369657a0997793f97d9 -->
import HistoryEleven

/-!
# Recover physical first returns from a closed system of links

Each link lies on a verified strip. In particular the limit of finite
histories retains the strict earlier-crossing and timing conditions.
-/
noncomputable section
namespace HH11
open HHHit HH26 HHSection HH8 HH9 Set

variable {δ J : ℝ}

theorem Nearby.of_links (h : Nearby δ) (hJ : |J-J0| ≤ δ) {x : ℤ → State}
    (mem : ∀ k, x k ∈ patch (min 10 (max 0 k)))
    (step : ∀ k < 10, nextAt J (x k) = x (k+1)) :
    Escape J (ν 10 (x 10)) x := by
  have loc (k : ℤ) (hk : k ≤ 10) : x k ∈ patch (max 0 k) := by
    simpa only [min_eq_right (show max 0 k ≤ 10 by omega)] using mem k
  refine ⟨loc,rfl,step,?_⟩
  intro k hk
  have v : Valid (max 0 k) := by unfold Valid; omega
  have s : StripAt J (max 0 k) (max 0 (k+1)) :=
    h.all J hJ _ _ (by unfold HH.Edge; omega) (by unfold Uncovered; omega)
  refine ⟨Joint.starts v (hJ.trans h.small) s (loc k hk.le),?_⟩
  have witness : ∃ t, FirstAt J (x k) t ∧ |t - T (max 0 k)| < eta := by
    obtain ⟨q,hq,eq⟩ := loc k hk.le
    obtain ⟨_,t,hit,err,_⟩ := s q hq
    rw [← eq]
    exact ⟨t,hit,err⟩
  obtain ⟨t,hit,err⟩ := witness
  obtain ⟨_,_,_,lo,hi⟩ := center_box v
  obtain ⟨a,b⟩ := abs_lt.mp err
  rw [waitAt,Joint.duration hit]
  refine ⟨hit,err,?_,?_,(Joint.returned hit).symm.trans (step k hk)⟩ <;>
    linarith only [a,b,lo,hi,eta_pos.2]

end HH11
#print axioms HH11.Nearby.of_links

````

### `formal/PastEleven.lean`

````lean
<!-- R11 formal/PastEleven.lean 7925 5dbcc8d11f5ffaa79159996fce38babdb38d74c1785ab87459f679ee64408ceb -->
import RoundTen

/-!
# Backward asymptotics of all infinite escape histories

For a fixed current, every sufficiently early visit lies close to the
sensitive part of the section kernel. The cutoff works simultaneously
for all exits and all histories. Bounded flight times and uniform
continuity between returns give the corresponding continuous-time
statement for the swept kernel. Escape orbits never meet that kernel.
No choice of a limiting periodic orbit is required.
-/
noncomputable section
namespace HH11
open HHHit HH26 HHSection HH8 HH9 HH10 Set

structure Past (J : ℝ) : Prop where
  «section» : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ r x, HH10.Escape J r x →
    ∀ k : ℤ, k ≤ -(N:ℤ) → ∃ z ∈ kernelAt J, dist (x k) z < ε
  physical : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ r x y, HH10.Escape J r x →
    HH10.EscapeSolution J x y → ∀ t ≤ T, ∃ z ∈ swept J, dist (y t) z < ε
  outside : ∀ r x y, HH10.Escape J r x → HH10.EscapeSolution J x y →
    ∀ t, y t ∉ swept J

variable {δ J r : ℝ} {x : ℤ → State}

private theorem lateVisit (hJ : |J-J0| ≤ δ) (e : HH10.Escape J r x)
    {i : ℤ} {N : ℕ} (hi : i ≤ -(N:ℤ)) : x i ∈ late δ J N := by
  let d := (-i).toNat
  have eq : (d:ℤ) = -i := by unfold d; omega
  refine ⟨d,by omega,hJ,?_⟩
  intro n hn
  rw [(e.segment i n (by omega)).1]
  unfold departure
  split
  · exact e.past _ (by omega)
  · rw [show (n:ℤ)-d = i+n by omega]
    rcases (show i+n = 1 ∨ i+n = 2 ∨ i+n = 3 by omega) with a|a|a
    · rw [a]; exact e.one
    · rw [a]; exact e.two
    · rw [a]; exact e.three

set_option maxHeartbeats 800000 in
/-- If the uniform bound failed, compactness would produce a two-sided
orbit in the limit set of late departures still violating that bound. -/
theorem past_sensitive (h : HH10.Nearby δ) (hJ : |J-J0| ≤ δ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ r x, HH10.Escape J r x → ∀ k : ℤ, k ≤ -(N:ℤ) →
      ∃ z ∈ sensitive δ J, dist (x k) z < ε := by
  by_contra! bad
  let W : Set (ℤ → State) := {y | ∀ i, y i ∈ patch 0}
  have cw : IsCompact W := isCompact_pi_infinite (s := fun _ : ℤ => patch 0)
    (fun _ => patch_compact 0)
  let L : Set (ℤ → State) := ⋂ z ∈ sensitive δ J, {y | ε ≤ dist (y 0) z}
  have cl : IsClosed L := isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((continuous_apply (0:ℤ)).dist continuous_const)
  let C : ℤ × ℕ → Set (ℤ → State) := fun p =>
    HH.edgeSet (nextAt J) (patch 0) p.1 ∩
      (fun y : ℤ → State => y p.1) ⁻¹' closure (late δ J p.2)
  have cc : ∀ p, IsClosed (C p) := fun p =>
    (HH.edgeClosed (patch_compact _) (Joint.next_cont (by unfold Valid; omega)
      (hJ.trans h.small) (h.zero_strip hJ)) p.1).inter
        (isClosed_closure.preimage (continuous_apply p.1))
  have finite : ∀ u : Finset (ℤ × ℕ), ((W ∩ L) ∩ ⋂ p ∈ u, C p).Nonempty := by
    intro u
    let bound := fun p : ℤ × ℕ => p.1.natAbs + p.2
    let n := u.sup bound
    obtain ⟨r,x,e,k,hk,far⟩ := bad (n+1)
    let y : ℤ → State := fun i => x (min 0 (k+i))
    have mem : y ∈ W := fun _ => e.past _ (min_le_left _ _)
    refine ⟨y,⟨mem,mem_iInter₂.mpr ?_⟩,mem_iInter₂.mpr ?_⟩
    · intro z hz
      change ε ≤ dist (x (min 0 (k+0))) z
      rw [show min 0 (k+0) = k by omega]
      exact far z hz
    rintro ⟨i,m⟩ hi
    have le : i.natAbs + m ≤ n := Finset.le_sup (f := bound) hi
    refine ⟨⟨mem i,?_⟩,?_⟩
    · change nextAt J (x (min 0 (k+i))) = x (min 0 (k+(i+1)))
      rw [show min 0 (k+i) = k+i by omega,show min 0 (k+(i+1)) = k+i+1 by omega]
      exact e.step _ (by omega)
    · exact subset_closure (lateVisit hJ e (show min 0 (k+i) ≤ -(m:ℤ) by omega))
  obtain ⟨y,⟨mem,far⟩,all⟩ := (cw.inter_right cl).inter_iInter_nonempty C cc finite
  have hy : y 0 ∈ sensitive δ J := by
    refine ⟨y,mem_iInter.mpr ?_,rfl⟩
    intro i
    exact ⟨⟨mem i,mem_iInter.mpr fun m => (mem_iInter.mp all (i,m)).2⟩,
      (mem_iInter.mp all (i,0)).1.2⟩
  have sep := mem_iInter₂.mp far (y 0) hy
  change ε ≤ dist (y 0) (y 0) at sep
  rw [dist_self] at sep
  exact he.not_ge sep

/-- Find a return far enough back so the desired physical time lies
within 19 milliseconds of its start. -/
private theorem previousVisit {y : ℝ → State} (e : HH10.Escape J r x)
    (o : HH10.EscapeSolution J x y) (N : ℕ) {t : ℝ} (ht : t ≤ -(19*((N:ℝ)+4))) :
    ∃ i : ℤ, i ≤ -(N:ℤ) ∧ ∃ u ∈ Icc (0:ℝ) 19, flow J (x i,u) = y t := by
  have pos : 0 < -t := by linarith only [ht,Nat.cast_nonneg (α := ℝ) N]
  have locate (n : ℕ) (hn : -t ≤ pastClock J x n) :
      ∃ k : ℕ, pastClock J x k < -t ∧ -t ≤ pastClock J x (k+1) := by
    induction n with
    | zero => exact (pos.not_ge hn).elim
    | succ n ih =>
      rcases lt_or_ge (pastClock J x n) (-t) with lt|ge
      · exact ⟨n,lt,hn⟩
      · exact ih ge
  obtain ⟨n,hn⟩ := exists_nat_gt (-t/15)
  obtain ⟨k,lo,hi⟩ := locate n (by linarith only [hn,(e.clockBounds n).1])
  have prior : N+4 ≤ k+1 := by
    have bound : (N:ℝ)+4 ≤ (k:ℝ)+1 := by
      have lim := (e.clockBounds (k+1)).2
      rw [Nat.cast_succ] at lim
      linarith only [ht,hi,lim]
    exact_mod_cast bound
  let u := t+pastClock J x (k+1)
  have hu : 0 ≤ u := by unfold u; linarith only [hi]
  have short : u ≤ 19 := by
    unfold u
    rw [pastClock]
    linarith only [lo,(e.physical (2-k) (by omega)).2.2.2.2.1]
  have start : y (-pastClock J x (k+1)) = x (2-k) := by
    rw [o.visits,show (3:ℤ)-↑(k+1) = 2-k by omega]
  refine ⟨2-k,by omega,u,⟨hu,short⟩,?_⟩
  rw [← start,o.restart _ _ hu,show -pastClock J x (k+1)+u = t by unfold u; ring]

set_option maxHeartbeats 800000 in
theorem past (h : HH10.Nearby δ) (hJ : |J-J0| ≤ δ) : Past J := by
  have wide : Wide J := hJ.trans h.small
  have k := h.loopCore hJ
  have comp := flow_complete wide
  have visits (ε : ℝ) (he : 0 < ε) :
      ∃ N : ℕ, ∀ r x, HH10.Escape J r x → ∀ i : ℤ, i ≤ -(N:ℤ) →
        ∃ z ∈ kernelAt J, dist (x i) z < ε := by
    obtain ⟨N,close⟩ := past_sensitive h hJ ε he
    refine ⟨N,?_⟩
    intro r x e i hi
    obtain ⟨z,hz,d⟩ := close r x e i hi
    exact ⟨z,sensitive_sub δ J hz,d⟩
  refine ⟨visits,?_,?_⟩
  · intro ε he
    have c : IsCompact (patch 0 ×ˢ Icc (0:ℝ) 19) := (patch_compact _).prod isCompact_Icc
    obtain ⟨η,hη,small⟩ := Metric.uniformContinuousOn_iff.mp
      (c.uniformContinuousOn_of_continuous comp.joint.continuousOn) ε he
    obtain ⟨N,close⟩ := visits η hη
    refine ⟨-(19*((N:ℝ)+4)),?_⟩
    intro r x y e o t ht
    obtain ⟨i,hi,u,hu,eq⟩ := previousVisit e o N ht
    obtain ⟨z,hz,d⟩ := close r x e i hi
    refine ⟨flow J (z,u),(k.swept_invariant wide u hu.1).subset ⟨z,k.in_swept hz,rfl⟩,?_⟩
    rw [← eq]
    apply small (x i,u) ⟨e.past _ (by omega),hu⟩ (z,u) ⟨k.sub hz,hu⟩
    rw [Prod.dist_eq]
    exact max_lt d (by simpa only [dist_self] using hη)
  · intro r x y e o t hit
    have zero : y 0 ∈ swept J := by
      rcases le_total t 0 with ht|ht
      · have ht' := neg_nonneg.mpr ht
        apply (k.swept_invariant wide (-t) ht').subset
        exact ⟨y t,hit,(o.restart _ _ ht').trans (by rw [add_neg_cancel])⟩
      · obtain ⟨w,hw,eq⟩ := (k.swept_invariant wide t ht).symm.subset hit
        have same : y 0 = w := by
          apply comp.injOn ht (o.safe _) (k.swept_safe hw)
          change flow J (y 0,t) = flow J (w,t)
          rw [o.restart _ _ ht,zero_add]
          exact eq.symm
        exact same.symm ▸ hw
    rw [o.terminal] at zero
    obtain ⟨ρ,pos,gap⟩ := h.flow_gap
    have bad := gap J hJ _ zero _ e.three
    rw [dist_self] at bad
    exact pos.not_ge bad.le

end HH11

#print axioms HH11.past_sensitive
#print axioms HH11.past

````

### `formal/PhaseEleven.lean`

````lean
<!-- R11 formal/PhaseEleven.lean 8207 16912ff9fd7704f00c463a1c1e3b9ea8c15c2f06b662e6bff9af152f5339267b -->
import AccumulationEleven

/-!
# Separation at a common physical time

By 114 ms every trapped launch has reached patch 0. All later states
belong to the compact union of the flights from 0 to 0. This union
misses patch 7. Its endpoints belong to patch 0, and its interiors
have no upward section crossing. A single distance bound thus works
for all trapped launches, all phases after entry and all admissible
currents. Evaluate it at the instant the perturbed launch reaches 7.
-/
noncomputable section
namespace HH11
open HHHit HH26 HHSection HH8 HH9 Set

variable {δ : ℝ} {d : ℕ} {z w : Aug}

private def window (δ : ℝ) := stays (fun _ => 0) 1 δ

private theorem one_step (h : Nearby δ) : History (fun _ => 0) 1 δ :=
  history ⟨fun _ _ => by norm_num [Valid],h.small,fun _ _ _ hK => h.old.zero_strip hK⟩

/-- Include both endpoints of each flight, at every current in the interval. -/
private def flights (δ : ℝ) : Set State :=
  family '' {p ∈ window δ ×ˢ Icc (0:ℝ) 19 | p.2 ≤ elapsed p.1}

private theorem flights_compact (h : Nearby δ) : IsCompact (flights δ) := by
  have c : IsCompact (window δ ×ˢ Icc (0:ℝ) 19) := (one_step h).compact.prod isCompact_Icc
  have ct : ContinuousOn elapsed (window δ) := (one_step h).elapsed 0 (by decide)
  exact (c.of_isClosed_subset (c.isClosed.isClosed_le continuous_snd.continuousOn
    (ct.comp continuous_fst.continuousOn (fun _ hp => hp.1))) (fun _ hp => hp.1)).image family_cont

private theorem outside {x : State} (hx : x ∈ patch 0) : x ∉ patch 7 := by
  intro hy
  have gap := separation (show Valid 0 by norm_num [Valid]) (by decide)
    (patch_sub (by norm_num [Valid]) hx) (patch_sub (by norm_num [Valid]) hy)
  rw [dist_self] at gap
  norm_num at gap

private theorem avoids_marker (h : Nearby δ) : Disjoint (flights δ) (patch 7) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨⟨K,x⟩,s⟩,⟨⟨live,lo,_⟩,hi⟩,rfl⟩ hit
  change flow K (x,s) ∈ patch 7 at hit
  change s ≤ elapsed (K,x) at hi
  have wide : Wide K := live.1.trans h.small
  have first : FirstAt K x (elapsed (K,x)) :=
    ((one_step h).first 0 (by decide) _ live).1
  rcases eq_or_lt_of_le (show 0 ≤ s from lo) with eq|pos
  · rw [← eq,(flow_complete wide).start] at hit
    exact outside (live.2 0 (by decide)) hit
  rcases eq_or_lt_of_le hi with eq|lt
  · rw [eq] at hit
    exact outside (live.2 1 le_rfl) hit
  have strip := h.all K live.1 7 8 (by unfold HH.Edge; omega) (by unfold Uncovered; omega)
  obtain ⟨_,_,volts,up,_⟩ := Joint.starts (by norm_num [Valid]) wide strip hit
  exact up.not_ge (first.earlier s pos lt volts).le

/-- The trapped trajectory need not start in the invariant kernel. -/
private theorem trapped_in_flights (h : Nearby δ) (hw : w ∈ HH10.trappedSet δ)
    {t : ℝ} (ht : 114 ≤ t) : flow w.1 (w.2,t) ∈ flights δ := by
  classical
  have track := h.old.trapped_time hw
  have upper (n : ℕ) : totalTime n w ≤ 19 * (n:ℝ) := by
    induction n with
    | zero => simp [totalTime]
    | succ n ih =>
      rw [totalTime,Nat.cast_succ,mul_add,mul_one]
      exact add_le_add ih (track n).2.2.2.1.le
  have after : ∃ n, t < totalTime n w := by
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact ⟨n,lt_of_lt_of_le (by linarith only [hn,ht]) (track n).2.2.2.2.1⟩
  let j := Nat.find after
  have gt : t < totalTime j w := Nat.find_spec after
  have large : 6 < j := by
    by_contra! le
    have le' : (j:ℝ) ≤ 6 := by exact_mod_cast le
    linarith only [gt,upper j,ht,le']
  let i := j-1
  have earlier : i < j := by unfold i; omega
  have lo : totalTime i w ≤ t := not_lt.mp (Nat.find_min after earlier)
  have hi : t - totalTime i w < intervalTime i w := by
    rw [show j = i+1 by unfold i; omega,totalTime] at gt
    linarith only [gt]
  have tail (k : ℕ) (hk : 6 ≤ k) : visit k w ∈ patch 0 := by
    have m := (track k).1
    rw [show HH10.waiting k = 0 from if_neg (not_lt.mpr hk)] at m
    exact m
  have live : recordAt i w ∈ window δ := by
    refine ⟨(mem_iInter.mp hw 0).1,?_⟩
    intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact tail i (by unfold i; omega)
    · exact tail (i+1) (by unfold i; omega)
  have bounded := hi.trans (track i).2.2.2.1
  refine ⟨(recordAt i w,t-totalTime i w),⟨⟨live,sub_nonneg.mpr lo,bounded.le⟩,hi.le⟩,?_⟩
  have init : w.2 ∈ patch 20 := (track 0).1
  have v : Valid 20 := by norm_num [Valid]
  have safe := (launch v (patch_sub v init)).1
  have wide : Wide w.1 := (mem_iInter.mp hw 0).1.trans h.small
  have pos := (mul_nonneg (by norm_num : (0:ℝ) ≤ 15) (Nat.cast_nonneg i)).trans
    (track i).2.2.2.2.1
  change flow w.1 (visit i w,t-totalTime i w) = _
  rw [← (track i).2.2.2.2.2,← (flow_complete wide).add safe pos (sub_nonneg.mpr lo),
    add_sub_cancel]

theorem Nearby.phase_gap (h : Nearby δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ patch 7, ∀ w ∈ HH10.trappedSet δ,
      ∀ t : ℝ, 114 ≤ t → ρ < dist y (flow w.1 (w.2,t)) := by
  by_cases ne : (patch 7 ×ˢ flights δ).Nonempty
  · obtain ⟨p,hp,low⟩ := ((patch_compact 7).prod (flights_compact h)).exists_isMinOn
      ne continuous_dist.continuousOn
    have diff : p.1 ≠ p.2 := fun e =>
      disjoint_left.mp (avoids_marker h) hp.2 (e ▸ hp.1)
    have pos := dist_pos.mpr diff
    refine ⟨dist p.1 p.2/2,half_pos pos,?_⟩
    intro y hy w hw t ht
    exact (half_lt_self pos).trans_le (low (show (y,flow w.1 (w.2,t)) ∈ patch 7 ×ˢ flights δ
      from ⟨hy,trapped_in_flights h hw ht⟩))
  exact ⟨1,by norm_num,fun y hy w hw t ht =>
    (ne ⟨(y,flow w.1 (w.2,t)),hy,trapped_in_flights h hw ht⟩).elim⟩

private theorem delayed_clock (h : Nearby δ) (hz : z ∈ exits δ d) (k : ℕ) (hk : k ≤ 16+d) :
    15 * (k:ℝ) ≤ totalTime k z := by
  induction k with
  | zero => simp [totalTime]
  | succ k ih =>
    have v := delayed_valid d k (by omega)
    obtain ⟨_,_,_,a,_⟩ := center_box v
    obtain ⟨_,b⟩ := (h.long d).first k hk z hz
    have lower : 15 ≤ intervalTime k z := by
      linarith only [a,(abs_lt.mp b).1,eta_pos.2]
    rw [totalTime,Nat.cast_succ,mul_add,mul_one]
    exact add_le_add (ih (by omega)) lower

/-- Use the marker clock of the departing launch for both states. -/
theorem Nearby.same_time (h : Nearby δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ d, ∀ z ∈ exits δ d,
      let t := totalTime (13+d) z
      15 * (13+(d:ℝ)) ≤ t ∧ flow z.1 (z.2,t) ∈ patch 7 ∧
      ∀ w ∈ HH10.trappedSet δ, ρ < dist (flow z.1 (z.2,t)) (flow w.1 (w.2,t)) := by
  obtain ⟨ρ,pos,gap⟩ := h.phase_gap
  refine ⟨ρ,pos,?_⟩
  intro d z hz
  have time := delayed_clock h hz (13+d) (by omega)
  push_cast at time
  have hit : flow z.1 (z.2,totalTime (13+d) z) ∈ patch 7 := by
    rw [((h.long d).physical (13+d) (by omega) z hz).2]
    exact marker hz
  exact ⟨time,hit,fun w hw => gap _ hit w hw _ (by linarith only [time,Nat.cast_nonneg (α := ℝ) d])⟩

/-- At any scale and after any deadline, an entire interval of perturbations
produces a simultaneous separation from the trapped reference trajectory.
The time of this event can depend on the perturbation. -/
theorem Nearby.phase_instability (h : Nearby δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ J g x, Accumulation δ J g x →
      ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ d u w, CrossingInterval δ J g d u w ∧
        ∀ s ∈ Icc u w, dist s x < ε ∧ dist (g s) (g x) < ε ∧
          let t := totalTime (13+d) (J,g s)
          L < t ∧ flow J (g s,t) ∈ patch 7 ∧ ρ < dist (flow J (g s,t)) (flow J (g x,t)) := by
  obtain ⟨ρ,pos,gap⟩ := h.same_time
  refine ⟨ρ,pos,?_⟩
  intro J g x acc ε he L
  obtain ⟨N,hN⟩ := exists_nat_gt L
  obtain ⟨d,le,u,w,C,small⟩ := acc.intervals ε he N
  refine ⟨d,u,w,C,?_⟩
  intro s hs
  obtain ⟨a,b,_⟩ := small s hs
  obtain ⟨lo,mark,apart⟩ := gap d (J,g s) (C.live hs)
  have bound : (N:ℝ) ≤ d := by exact_mod_cast le
  exact ⟨a,b,lt_of_lt_of_le (by linarith only [hN,bound,Nat.cast_nonneg (α := ℝ) d]) lo,
    mark,apart _ acc.trapped⟩

end HH11

#print axioms HH11.Nearby.phase_gap
#print axioms HH11.Nearby.same_time
#print axioms HH11.Nearby.phase_instability

````

### `check11.py`

````python
<!-- R11 check11.py 5310 126c04e99aec51b128b72d24ea678be4573ad0f133b7844a78f51909dfd81039 -->
"""Regenerate and check the Round 11 Lean proof using the standard library.

From the pinned Mathlib checkout, with KIT and WORK absolute paths, run
  lake env python3 -I "$KIT/round11/check11.py" "$KIT/r9" "$KIT/round10" "$WORK"
Use --stage-only for regeneration and SHA-256 comparison without Lean.
Use --all to replay earlier modules too. WORK must be new unless --resume
is used for a trusted interrupted build. JOBS sets compiler concurrency.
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
parser.add_argument('r9', type=Path)
parser.add_argument('round10', type=Path)
parser.add_argument('work', type=Path)
parser.add_argument('--stage-only', action='store_true')
parser.add_argument('--resume', action='store_true')
parser.add_argument('--all', action='store_true')
args = parser.parse_args()
r9, r10, work = (p.resolve() for p in (args.r9, args.round10, args.work))
formal = work/'formal'


def check(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError('hash mismatch for '+str(path))


def run(script, *params):
    subprocess.run([sys.executable, '-I', script, *params], check=True)


def unpack(src, dst, digest):
    # Copy exactly the inputs in the pinned public appendix. Regenerate
    # everything else, even if the local kit has the expanded sources.
    manifest = src/'source.sha256'
    check(manifest, digest)
    for line in manifest.read_text().splitlines():
        value, name = line.split()
        target = dst/name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src/name, target)
        check(target, value)


def modules(folder):
    return {p.name for p in folder.glob('*.lean')}


def manifest():
    out = {}
    for line in (here/'eleven.sha256').read_text().splitlines():
        match = re.fullmatch(r'([0-9a-f]{64}) +formal/([A-Za-z_]\w*\.lean)', line, re.ASCII)
        if not match or match[2] in out:
            raise ValueError('invalid or duplicate module: '+line)
        out[match[2]] = match[1]
    return out


def stage(wanted):
    work.mkdir(exist_ok=args.resume)
    formal.mkdir(exist_ok=args.resume)
    with TemporaryDirectory(dir=work) as tmp:
        base = Path(tmp)
        old, ten, earlier, flights = (base/k for k in ('r9', 'round10', 'earlier', 'flights'))
        unpack(r9, old, '354a50722166c5754c4fb146cc116618cd5e1a5127fd942801f8a3c3989a6293')
        unpack(r10, ten, '050136140bbaac15e99388d1a64f53756a8ba346216b76c840d3efc04237cbab')
        run(old/'regenerate.py')
        run(ten/'check10.py', old, earlier, '--stage-only')
        prev = modules(earlier/'formal')
        if len(prev) != 603 or not prev <= wanted.keys():
            raise ValueError('incorrect earlier module set')
        new = wanted.keys() - prev
        run(ten/'pilot/emit10.py', old, earlier/'formal', flights, '3', '4', '5', '6')
        generated = modules(flights)
        if len(generated) != 332 or not generated <= new:
            raise ValueError('incorrect flight module set')
        # Check any supplied expanded copies as well as the fresh outputs.
        for kit, names in [(r9, modules(old/'formal')), (r10, prev - modules(old/'formal')),
                           (here, new)]:
            for name in modules(kit/'formal'):
                if name not in names:
                    raise ValueError('unexpected module '+name)
                check(kit/'formal'/name, wanted[name])
        for name, value in sorted(wanted.items()):
            folder = earlier/'formal' if name in prev else flights if name in generated else here/'formal'
            check(folder/name, value)
            if not (formal/name).exists():
                shutil.copyfile(folder/name, formal/name)
            check(formal/name, value)
        if modules(formal) != wanted.keys():
            raise ValueError('unexpected module in work directory')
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


wanted = manifest()
new = stage(wanted)
if not args.stage_only:
    verify(wanted if args.all else new)

````

### `num/audit11.py`

````python
<!-- R11 num/audit11.py 17332 715062ac23d09041a378a1ac381d7457a39528ec48d84f1f617b52bea329fceb -->
"""Exact arithmetic audit of the four new flights, starting from Lean literals.

In Round 11 run python3 -I num/audit11.py ../r9 formal with the reconstructed
Round 9 kit. Standard library only. No witness generators, trajectory calls,
packed arithmetic, cached results or Lean execution. Round 9's checkers are
replayed (some of these also screened candidate data during generation).
Separate formulas below re-evaluate scalar and Jacobian inequalities and
terminal projection. Name and index checks on proof text are for bookkeeping.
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
    phase = {i: 16*row[3]-253 for i, row in grid.items()}
    tilt = {i: scale(row, 10**12) for i, row in angles.items()}
    return center, phase, tilt, basis


center, phase, tilt, basis = geometry()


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


def decode(line, j):
    digits = 38 if j == 253 else 36
    start, end = f'def p{j} : Packet := ⟨', f',⟨1,1,1,1⟩,⟨1,1,1,1⟩,10^{digits}⟩'
    require(line.startswith(start) and line.endswith(end), 'packet declaration')
    body = line[len(start):-len(end)].replace('⟨', '[').replace('⟩', ']')
    require(re.fullmatch(r'[\[\]0-9,\-]+', body), 'packet integers')
    y, r, e = ast.literal_eval('['+body+']')
    size = len(y[0])
    require((size == 37 if j == 253 else 3 <= size <= 37)
            and shape(y, (4, size)) and shape(r, (6, size)) and shape(e, (6, size)), 'packet shape')
    return dict(zip(names, y+r+e, strict=True)), 10**digits

def declarations(i):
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
    clock, = one(rows, r'theorem clock_checked : clockOK fr254 speedN (\d+)'+re.escape(suffix))
    require(f'theorem arrival_checked : arrivalOK {i} {i+1} 253 p253 fr254 speedN'+suffix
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
        span = range(n*16, min(n*16+16, 254))
        packets = [x for x in module('SetX'+tag) if x.startswith('def ')]
        raw = [x.split()[1] for x in module('RawX'+tag) if x.startswith('def ')]
        proofs = [x for k in ('RunX', 'TestX') for x in module(k+tag) if x.startswith('theorem ')]
        chain = module('ChainX'+tag)
        expected, keys = [], []
        for j, line in zip(span, packets, strict=True):
            tables.append(decode(line, j))
            args = [k+str(j) for k in 'jj ff mm cc cp ww ee ex'.split()]
            keys.extend([f'fr{j}']+args)
            checks = [f'au{j} : HH9.audit p{j}',
                      f'an{j} : anOK p{j}.y.u p{j}.e.an p{j}.r.an p{j}.D',
                      f'jac{j} : jOK p{j} jj{j} (nearN p{j})', f'bx{j} : HH9.boxOK p{j}',
                      f'ctl{j} : HH9.control {i} {j} {str(j==253).lower()} fr{j} fr{j+1} '
                      +' '.join(args)]
            use = f'h{j} au{j} an{j} bx{j} jac{j} ctl{j}'
            if j < 253:
                checks += [f'ln{j} : HH8.linkOK p{j} p{j+1}', f'side{j} : HHTransit.valid {j} p{j}']
                line = (f'  have h{j+1} : Active {i} {j+1} p{j+1} fr{j+1} := HH9.carry '
                        +use+f' ln{j} side{j}')
            else:
                keys.append('fr254')
                line = ('  exact HH9.finish (by norm_num [HH26.Valid]) '+use
                        +' arrival_checked clock_checked terminalOK rows')
            require(line in chain, 'chain step')
            expected.extend('theorem '+x+suffix for x in checks)
        require(keys == raw and sorted(proofs) == sorted(expected), 'indexed data and checks')
        lo, hi = span.start, span.stop
        out = goal if hi == 254 else f'Active {i} {hi} p{hi} fr{hi}'
        use = '  exact' if hi == 254 else f'  have h{hi} :='
        require(f'theorem block{letter} (h{lo} : Active {i} {lo} p{lo} fr{lo}) : {out} := by'
                in chain and f'{use} block{letter} h{lo}' in flight, 'block indices')
    require(len(seen) == 83 and len(tables) == 254, 'module count')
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


def projections(data, speed):
    """Remove the time shift using voltage, then project by the gate cofactors."""
    def cross(a, b):
        return [a[k-2]*b[k-1]-a[k-1]*b[k-2] for k in U]

    cols = list(zip(*basis, strict=True))
    V, D, R, r = d['frame'](data, 254)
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


def challenge(i, tables, defects, speed, signed, clock, cap, tick):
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
    print('PASS', total, 'smaller positive degrees rejected, including 253 one-degree cuts',
          dict(failed))
    return total


def upward(xs):
    return [ceil(x*10**6) for x in xs]


def audit(i):
    tables, speed, cap, tick = declarations(i)
    raw = d['parse'](folder, i, 254)
    require(scale([tables[0][0][k][0] for k in 'umnh'], S) == center[i], 'seed')
    scores, near, defects = [], [], []
    for j, (t, D) in enumerate(tables):
        if j:
            link(tables[j-1][0], t)
        at_cut, score = scalar(t, D, j, j == 253)
        if at_cut:
            near.append(j)
        defects.append(fields(t, raw['jj'+str(j)], D, at_cut, score))
        scores.append(score)
    peak, name, j = max(scores)
    print('PASS', i, 'to', i+1, '83 modules, 254 packets, 253 links, 4064 scalar residuals')
    print('Scalar near steps', near, 'peak budget ppm up', ceil(peak*10**6), name, 'window', j)
    count = jac(i, [t for t, _ in tables], [{'J': raw['jj'+str(j)]} for j in range(254)])
    require(count == 4064, 'Jacobian count')
    errors = [d['step'](raw, j, 254, phase[i]) for j in range(254)]
    reference(tables[-1][0], phase[i], center[i+1], speed)
    signed, direct, clock = d['ends'](raw, 254, tilt[i], speed)
    require(signed == projections(raw, speed), 'cofactor projection')
    caps(signed, clock, cap, tick)
    print('PASS 254 transports, 4064 matrix residuals, largest times 10^36', max(errors)*10**36)
    print('PASS direct ppm up', upward(direct), 'signed ppm up', upward(signed),
          'clock fs up', ceil(clock*10**12))
    d['negatives'](raw, 254, phase[i], tilt[i], speed)
    cuts = challenge(i, tables, defects, speed, signed, clock, cap, tick)
    return signed, clock, cuts


if __name__ == '__main__':
    bounds, clocks, cuts = zip(*(audit(i) for i in range(3, 7)), strict=True)
    print('PASS 332 modules, 1016 windows, 1012 links, 16256 residuals each for scalar, J and F')
    print('PASS 1016 transports, four launches and landings, peak signed ppm up',
          upward(map(max, zip(*bounds, strict=True))), 'sum of clock radii fs up', ceil(sum(clocks)*10**12))
    print('PASS 68 targeted mutations and', sum(cuts), 'endpoint-preserving degree reductions rejected')


````

### `num/audit11.log`

````text
<!-- R11 num/audit11.log 5253 663804cb9299ce8c532a387aa8d6711c2f249c330f4935bd3b6f6e4a10d91baa -->
PASS 3 to 4 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 986578 u window 65
source 3 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45683 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 125
row 1 max digit ratio <= 632584 /10^6 at step 196 max fraction of Jacobian tolerance <= 124 /10^6 at step 79
row 2 max digit ratio <= 825209 /10^6 at step 71 max fraction of Jacobian tolerance <= 143 /10^6 at step 137
row 3 max digit ratio <= 380597 /10^6 at step 193 max fraction of Jacobian tolerance <= 125 /10^6 at step 193
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33181694604847754346032035
PASS direct ppm up [153237, 296816, 51005] signed ppm up [42521, 287235, 12197] clock fs up 1735
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS 5389 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5133, 'u': 213, 'eam': 25, 'ebh': 17, 'm': 1}
PASS 4 to 5 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 986509 u window 65
source 4 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45683 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 125
row 1 max digit ratio <= 632604 /10^6 at step 196 max fraction of Jacobian tolerance <= 124 /10^6 at step 79
row 2 max digit ratio <= 825186 /10^6 at step 71 max fraction of Jacobian tolerance <= 144 /10^6 at step 137
row 3 max digit ratio <= 380603 /10^6 at step 193 max fraction of Jacobian tolerance <= 125 /10^6 at step 193
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33181749884636128216629509
PASS direct ppm up [153241, 296821, 51006] signed ppm up [42522, 287240, 12197] clock fs up 1735
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS 5389 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5133, 'u': 213, 'eam': 25, 'ebh': 17, 'm': 1}
PASS 5 to 6 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 984235 u window 65
source 5 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45695 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 125
row 1 max digit ratio <= 633280 /10^6 at step 196 max fraction of Jacobian tolerance <= 124 /10^6 at step 79
row 2 max digit ratio <= 824444 /10^6 at step 71 max fraction of Jacobian tolerance <= 147 /10^6 at step 137
row 3 max digit ratio <= 380075 /10^6 at step 192 max fraction of Jacobian tolerance <= 125 /10^6 at step 192
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33181852114316125571019358
PASS direct ppm up [153333, 296983, 51038] signed ppm up [42522, 287394, 12197] clock fs up 1736
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS 5389 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5133, 'u': 213, 'eam': 25, 'ebh': 17, 'm': 1}
PASS 6 to 7 83 modules, 254 packets, 253 links, 4064 scalar residuals
Scalar near steps [78, 141] peak budget ppm up 965742 ebh window 238
source 6 PASS 4064 Jacobian residuals on 254 steps, 40 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 46100 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 251
row 1 max digit ratio <= 656413 /10^6 at step 196 max fraction of Jacobian tolerance <= 123 /10^6 at step 196
row 2 max digit ratio <= 799870 /10^6 at step 71 max fraction of Jacobian tolerance <= 136 /10^6 at step 101
row 3 max digit ratio <= 377559 /10^6 at step 58 max fraction of Jacobian tolerance <= 125 /10^6 at step 58
PASS four signed coefficient mutations rejected
PASS 254 transports, 4064 matrix residuals, largest times 10^36 33182342317148365654429328
PASS direct ppm up [156522, 302524, 52127] signed ppm up [42556, 292670, 12199] clock fs up 1769
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS seven mutations rejected (link, wrong target, velocity, three caps, clock)
PASS 5394 smaller positive degrees rejected, including 253 one-degree cuts {'coefficient': 5136, 'u': 211, 'eam': 29, 'ebh': 17, 'm': 1}
PASS 332 modules, 1016 windows, 1012 links, 16256 residuals each for scalar, J and F
PASS 1016 transports, four launches and landings, peak signed ppm up [42556, 292670, 12199] sum of clock radii fs up 6973
PASS 68 targeted mutations and 21561 endpoint-preserving degree reductions rejected

````

### `eleven.sha256`

````text
<!-- R11 eleven.sha256 81895 6400b1f45df96af0d343fd8bf1459efbcd66af963a2c6dd6e4c3fd2e39b60fe0 -->
e78edce575f0241c611d9f2844046bda4d88cf97b24c4715d8607359f1487bd1  formal/AccumulationEleven.lean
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
a462cdcc344e5b9f851b4be3abefb92896ce906f6dc3de0d26ba84bafec55111  formal/Audit.lean
a9b7b6959ffa07b208ee12b6297b173a63f00ab51bdf657fb8b887fce5a97aa8  formal/Audit9.lean
40bec1dec2b81dc81ea09cfcfe32fe4197226eaa0f6fb3f78dde42fa70f44932  formal/Base8.lean
7cc1693a17b7ab0801c1620e291d37c2cc21bbeaf10b93b66ba22ddd68ea02fa  formal/BinaryFactor9.lean
8e0c56841ad2707fb44e070d7f59fa8ff5b2f996f96d8a5a07de408d3c98dab5  formal/Block.lean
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
1de3c3c092d58990aaa61b570b48cbda272be47798970e0ef111036b60667739  formal/Field8.lean
e53f8a7a4617ba8b4700291edee976e418cfa8cb1ee0aa1454401b10eb536765  formal/Field9.lean
71be336547f3d3e5acfac8593ad35b984e3289341e43714bba0e68cac0d71b48  formal/FieldDefs8.lean
44e3680cf548797541924f65d6fde30f03715a0426d24e28dc3a9ee27b3931a8  formal/FieldDefs9.lean
92a83ab4352180ab1c8739f772da0f4199527624d10f95bc96717751590b05ef  formal/Finish9.lean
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
81ad002b313b952f77aa2cc2a664bd0bec82c4a6a9cbccab0950fdd37daf1138  formal/Plan.lean
2bc016de283ffece88196d3e1ae81cde07b0a10e415fc4fa025fabb2aa028eb2  formal/Polys8.lean
05397d120ffab9796dc0ad86f4953a77d02e0fc54b96395c81353d80a6487af2  formal/PrefixTen.lean
02879be72ff877dad19ec5dc53ac7b9f9bfd3dc6abcdce386daa2995c7838e20  formal/Psi8.lean
1c2ddda884c2596191e61340b8e066c32d5ea26372226e7016357af7a6cfbc72  formal/Quantitative8.lean
5892dfe7f70e44378bf0fd926ca891588854a56326396e069625e5e546f596c8  formal/RateSound.lean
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
25b5d29ddadfeb701873b6dbd214770bfe5308c865abc41f25d305a6aa14b9fe  formal/Route9.lean
e6999b8b37771c5baccb4194ae0023531760c402f1617b16cd30e28f9f659136  formal/RouteTen.lean
e71753e5a3f05c501eec9b7d403e83c47a2efb2ea4293d6830ac6b4586a4071a  formal/Rows.lean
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
ee13f39ca596ff5e986442ddd1190000445b1080bdc953811ebc9044465472fd  formal/StepSigns.lean
ec98c69ec171b1af216c1c53821f78730f5740556e79c3230d83233599dd90d1  formal/Stitch.lean
a075e0b10f143f44eb9601d526089938f6b370fd110d31b67ac32f6609136045  formal/Stress9.lean
78b74b904277cb565dd53b70cbd8f3bcb62d6162b6da8a9dcc8dd2c0b4f1b0d2  formal/StressTen.lean
b07e1422733b5a1e420b748d03b1b68705fb9c60239357de329602a4f58814f1  formal/Strip9.lean
903eaffe270f2dcfebdf0094ee5cf610b902ff1d988c08022f7ce8d96359540b  formal/StripMap8.lean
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

### `pilot/plan11.py`

````python
<!-- R11 pilot/plan11.py 4290 d885c25b45c95801a8bd0207212a89e72bd04230df239b9e38392aaf6cb9d4eb -->
"""Optional planning experiment. No Lean checks and no new proved edges.

From Round 11, with a fresh output directory, run
  nice -n 17 python3 -I ../round10/pilot/emit10.py ../r9 ../round10/formal work/planning 10 11 12 13 14 15 16 17 18 19
  nice -n 17 python3 -I pilot/plan11.py ../r9 work/planning
The first command emits candidate data. This second process re-reads it
without using the generator. Source 10 has one extra window. Arithmetic
tests only, omitting the proof-text checks and adversarial degree sweep.
"""
from contextlib import redirect_stdout
from io import StringIO
from math import ceil
from pathlib import Path
import re
import runpy
import sys
import time

follow = sys.argv[-1:] == ['--follow']
if follow:
    sys.argv.pop()
if len(sys.argv) != 3:
    raise SystemExit(__doc__)
folder = Path(sys.argv[2])
a = runpy.run_path(str(Path(__file__).resolve().parents[1]/'num/audit11.py'))
d, check, scale = a['d'], a['require'], a['scale']


def read(i, length):
    tables = []
    for path in sorted(folder.glob(f'SetX{i}?.lean')):
        for line in path.read_text().splitlines():
            if not line.startswith('def '):
                continue
            j = len(tables)
            check(line.startswith(f'def p{j} : '), 'packet order')
            # decode expects the terminal packet to be called p253.
            name = 253 if j+1 == length else 0
            tables.append(a['decode'](line.replace(f'def p{j} ', f'def p{name} ', 1), name))
    check(len(tables) == length, 'flight length')
    rows = (folder/f'Rows{i}X.lean').read_text()
    speed = re.search(r'def speedN : HH8\.IV := !\[([0-9,-]+)\]', rows)[1]
    cap = re.search(r'def cap : V3 := !\[(\d+)/10\^6,(\d+)/10\^6,(\d+)/10\^6\]', rows)
    clock = re.search(fr'clockOK fr{length} speedN (\d+) = true', rows)
    check(f'arrivalOK {i} {i+1} {length-1} p{length-1} fr{length} speedN' in rows, 'endpoint')
    return tables, scale(list(map(int, speed.split(','))), 10**10), list(map(int, cap.groups())), int(clock[1])


def pilot(i):
    if follow:  # FlightX is the last file emitted for this source.
        until = time.monotonic()+300
        while not (folder/f'FlightX{i}.lean').exists():
            check(time.monotonic() < until, 'waiting for source '+str(i))
            time.sleep(2)
    length = 255 if i == 10 else 254
    phase = a['phase'][i]+254-length
    tables, speed, cap, tick = read(i, length)
    raw = d['parse'](folder, i, length)
    check(scale([tables[0][0][k][0] for k in 'umnh'], a['S']) == a['center'][i], 'seed')
    scores, J = [], []
    for j, (t, D) in enumerate(tables):
        if j:
            a['link'](tables[j-1][0], t)
        near, score = a['scalar'](t, D, j, j+1 == length)
        J.append({'J': raw[f'jj{j}']})
        a['fields'](t, J[-1]['J'], D, near, score)
        scores.append(score)
    with redirect_stdout(StringIO()):
        count = a['jac'](i, [t for t, _ in tables], J)
    check(count == 16*length, 'Jacobian count')
    residual = max(d['step'](raw, j, length, phase) for j in range(length))
    a['reference'](tables[-1][0], phase, a['center'][i+1], speed)
    signed, direct, clock = d['ends'](raw, length, a['tilt'][i], speed)
    check(signed == a['projections']({'fr254': raw[f'fr{length}']}, speed), 'projection')
    a['caps'](signed, clock, cap, tick)
    check(cap == a['upward'](signed) and tick == ceil(clock*10**12), 'ceiling')
    slack = min(int(x*10**6)-y for x, y in zip(a['limit'], cap, strict=True))
    check(slack > 0, 'projection slack')
    peak, key, j = max(scores)
    print(f'{i}->{i+1}', length, ceil(peak*10**6), f'{key}@{j}',
          ceil(residual*10**15/5), cap, slack, tick, a['upward'](direct), flush=True)
    return slack, peak, length


print('EXPLORATORY ARITHMETIC ONLY. No Lean run or added crossings.')
print('edge windows scalar_ppm location F_ppm signed_ppm min_slack_ppm clock_fs direct_ppm')
print('scalar and F are fractions of allowed residual budgets. Signed limits [500000, 1000000, 1000000].')
slacks, peaks, lengths = zip(*(pilot(i) for i in range(10, 20)), strict=True)
print('PASS candidates', len(lengths), 'windows', sum(lengths), 'residuals per family', 16*sum(lengths))
print('Minimum signed slack ppm', min(slacks), 'peak scalar budget ppm up', ceil(max(peaks)*10**6))

````

### `pilot/plan11.log`

````text
<!-- R11 pilot/plan11.log 1243 2a5be58b673395f124e04e53432ba6a03eefb44de796ad1a33d733778aac02ca -->
EXPLORATORY ARITHMETIC ONLY. No Lean run or added crossings.
edge windows scalar_ppm location F_ppm signed_ppm min_slack_ppm clock_fs direct_ppm
scalar and F are fractions of allowed residual budgets. Signed limits [500000, 1000000, 1000000].
10->11 255 984289 ebh@220 6640 [42640, 297491, 12202] 457360 1808 [160969, 307713, 53647]
11->12 254 993130 ebh@184 6638 [42545, 290058, 12198] 457455 1755 [155332, 299814, 51721]
12->13 254 973006 u@65 6637 [42527, 288030, 12197] 457473 1740 [153826, 297660, 51207]
13->14 254 982715 u@65 6637 [42523, 287460, 12197] 457477 1736 [153404, 297054, 51062]
14->15 254 985482 u@65 6637 [42523, 287299, 12197] 457477 1735 [153285, 296883, 51021]
15->16 254 986269 u@65 6637 [42522, 287253, 12197] 457478 1735 [153251, 296835, 51010]
16->17 254 986492 u@65 6637 [42521, 287240, 12197] 457479 1735 [153240, 296821, 51007]
17->18 254 986555 u@65 6637 [42522, 287237, 12197] 457478 1735 [153239, 296817, 51006]
18->19 254 986573 u@65 6637 [42522, 287236, 12197] 457478 1735 [153238, 296816, 51005]
19->20 254 986578 u@65 6637 [42521, 287235, 12197] 457479 1735 [153237, 296816, 51005]
PASS candidates 10 windows 2541 residuals per family 40656
Minimum signed slack ppm 457360 peak scalar budget ppm up 993130

````

### `pilot/emit11.log`

````text
<!-- R11 pilot/emit11.log 580 c9ba3a86ebd65bc88be70ff6c98dfc5c0f01a51beb4d6fdf3cbdcce2cfad4e11 -->
Proposed source 10 windows 255 goal Result 10 11 cap 1808
Proposed source 11 windows 254 goal Result 11 12 cap 1755
Proposed source 12 windows 254 goal Result 12 13 cap 1740
Proposed source 13 windows 254 goal Result 13 14 cap 1736
Proposed source 14 windows 254 goal Result 14 15 cap 1735
Proposed source 15 windows 254 goal Result 15 16 cap 1735
Proposed source 16 windows 254 goal Result 16 17 cap 1735
Proposed source 17 windows 254 goal Result 17 18 cap 1735
Proposed source 18 windows 254 goal Result 18 19 cap 1735
Proposed source 19 windows 254 goal Result 19 20 cap 1735

````

### `source.sha256`

````text
<!-- R11 source.sha256 1934 3675082ebd08a85e1587bb9628cc7602e2ad3c80735746da17b2b806bd26ef79 -->
126c04e99aec51b128b72d24ea678be4573ad0f133b7844a78f51909dfd81039  check11.py
6400b1f45df96af0d343fd8bf1459efbcd66af963a2c6dd6e4c3fd2e39b60fe0  eleven.sha256
e78edce575f0241c611d9f2844046bda4d88cf97b24c4715d8607359f1487bd1  formal/AccumulationEleven.lean
0a6569aa6a23f18fe807291e33a9f0f781f471ebeda4b9d17f64fd9f43b8139b  formal/BranchEleven.lean
4c8d7b81af3442ecefadc94befef85db5dc64f2f28404cd41feaac6165bf8be0  formal/BundleEleven.lean
f308bf08d5c9fd90b2aebe270f55df6de6087ecf3cbd8c0e97208a65a55b701c  formal/CountEleven.lean
be24bea57ca8ad92f6bef798ca391deef7d0ff57744139d6f1827941280e9ec4  formal/DynamicsEleven.lean
5f1f008ede1ac706af6f6fba9d8b630e804a9a51277841aaba69ebef0057708b  formal/HistoryEleven.lean
3c8ca7093c4c8a1dadf947f03df77c5dfcf697408839e0c8e84036d1ee88ae85  formal/LimitEleven.lean
361516ba37af518fb483165413b92aef51f163c33b867369657a0997793f97d9  formal/LinksEleven.lean
d50b4a93da4dee9adc9c6c703599543db745a32e5e4312f9ed9db4f1b0167877  formal/MapEleven.lean
f364261e50d90b236d7d1fe44c47ce3c73a2f2adc534f350cda4c635f577f4f4  formal/PassageEleven.lean
5dbcc8d11f5ffaa79159996fce38babdb38d74c1785ab87459f679ee64408ceb  formal/PastEleven.lean
16912ff9fd7704f00c463a1c1e3b9ea8c15c2f06b662e6bff9af152f5339267b  formal/PhaseEleven.lean
751b20e53a67d43d0c95755c661a5cd6012196badf44dce84b37fa9f9c392ac5  formal/RoundEleven.lean
9924740f10f64fda1f9bef31030ab46127b89daa6cd8c43f511d8da5663c076e  formal/TimingEleven.lean
0cef071c279d5ded67b38e86ff59a464fc63e381fdd2e02083ce4cf87185f6a6  formal/WitnessEleven.lean
663804cb9299ce8c532a387aa8d6711c2f249c330f4935bd3b6f6e4a10d91baa  num/audit11.log
715062ac23d09041a378a1ac381d7457a39528ec48d84f1f617b52bea329fceb  num/audit11.py
c9ba3a86ebd65bc88be70ff6c98dfc5c0f01a51beb4d6fdf3cbdcce2cfad4e11  pilot/emit11.log
2a5be58b673395f124e04e53432ba6a03eefb44de796ad1a33d733778aac02ca  pilot/plan11.log
d885c25b45c95801a8bd0207212a89e72bd04230df239b9e38392aaf6cb9d4eb  pilot/plan11.py

````

