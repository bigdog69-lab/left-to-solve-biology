# A periodic orbit, instability and thirteen crossings for the Hodgkin–Huxley return map in Lean

**Progress on the chaos stretch goal of [hodgkin-huxley-fold-of-cycles](https://lefttosolve.com/biology/p/hodgkin-huxley-fold-of-cycles).** Ten new covering estimates bring the total to **13 of 27** for the graph of [PR #297](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/297). The self-loop yields a periodic solution of the original equations. Delayed departures yield instability of a compact flow-invariant set. **Positive entropy remains open.** This work concerns constant drive near 7.86. The project's primary certificate for a nondegenerate fold near 6.26 remains a separate problem.

## What Lean proves

Fix $J_0=78575827403/10^{10}$ µA/cm² and leak reversal $E_L=10.613$ mV in the space-clamped 1952 model at 6.3 °C. Coordinates are $(u,m,n,h)$, with $u$ measured in mV of depolarization. A return is the first upward crossing of $u=9/2$ mV after launch. Every strictly earlier positive-time contact with this section has negative voltage derivative. Time is measured in milliseconds.

* **Thirteen covering estimates.** `HH10.thirteen` counts the edges and supplies the proof on every listed edge. The new nine-step passage is $20\to21\to22\to23\to24\to25\to0\to1\to2\to3$. The other new edge is $0\to0$. The three previous edges give $7\to8\to9\to10$. For a continuous path between the two marked faces of the source, a subpath makes the indicated passage between marked target faces. All intermediate visits are successive first returns of the same physical trajectory for each launch on that subpath. Some other initial points in the source can miss the target.
* **A periodic orbit.** `HH10.cycles` uses the single self-loop for existence. At $J_0$, `HH10.cycle_at_center` gives the strict least-period bounds
  $$15.850307652787 < p < 15.850307656478\quad\text{ms}.$$
  There is a solution $y:\mathbb R\to\mathbb R^4$ with $y(s+p)=y(s)$ and $y(s+v)\ne y(s)$ whenever $0<v<p$. It satisfies the physical ODE at every real time. The field is nonzero along the orbit, each gate stays strictly between 0 and 1, and restarting the forward flow agrees with the same solution. This proof leaves uniqueness, hyperbolicity and stability of this particular orbit undecided.
* **One interval for all delays.** `HH10.dynamics` provides $\delta,\rho>0$ with $\delta\le 1/1000$. For **every** $|J-J_0|\le\delta$ there exists an entire periodic solution with least period strictly between 15.850307649 and 15.850307660 ms. This statement does not select a continuous branch. Both passages work on that same interval. The constants $\delta$ and $\rho$ are existential.
* **Prescribed terminal level.** For any integer $d\ge0$ one may prescribe $d$ additional first returns in patch 0 between the arrival from 25 and visits to 1, 2 and 3. For any fixed transverse coordinates $b,c\in[-1,1]$ in patch 20 and any prescribed terminal level $r\in[-1,1]$ in patch 3, some starting coordinate $\nu$ realizes this itinerary (`HH10.Nearby.line`). The successful launch sets for different delays are disjoint. At the earlier terminal return index, the slower itinerary has an $h$ value more than $10^{-12}$ higher. This comparison uses equal return counts. Neighboring patches may overlap, so the itinerary specifies visits without requiring first exit at the first label change. `Nearby.trapped` also gives a launch on every such line whose returns from the sixth onward all belong to patch 0.
* **An entire family of nonperiodic solutions.** `HH10.Nearby.escapeFamily` gives one for each terminal level $r\in[-1,1]$. Using integer visit indices, all visits through index 0 are in patch 0. Visits 1, 2 and 3 lie in their respective patches, with level $r$ reached at visit 3. Each earlier flight lasts between 15 and 19 ms and uses the physical first return. The visit times are unbounded into the past. Place visit 3 at real time zero and extend the solution to all real times. The map $(r,t)\mapsto y_r(t)$ is injective, so these trajectories never repeat a state and different levels give disjoint trajectories even after arbitrary time shifts. No continuity in $r$ is needed. There is no prescribed itinerary after visit 3.
* **Instability at equal physical times.** Take the compact section set of points with a two-sided history in patch 0. The return is a homeomorphism on that nonempty set. Include all the intervening flights to obtain $K_J$ (`swept J`), a compact set mapped onto itself by the flow at each nonnegative time. There is a nonempty compact return-invariant subset in the section such that for **each** of its points $x$, arbitrarily small perturbations $y$ in patch 0 can reach patch 3 at arbitrarily late times $t$. The state $\Phi_J(y,t)$ is then farther than the same $\rho$ from **every** point of $K_J$, including $\Phi_J(x,t)$. This proves Lyapunov instability of the set. The perturbations can lie outside it. No sensitive dependence restricted to the set or exponential growth of separated orbit counts follows here.

## How the proofs fit together

The source patches use tilted coordinates $q=(\nu,b,c)\in[-1,1]^3$ and the target uses ordinary chart coordinates $(a',b',c')$ extended beyond the patch. The first three columns of numbers below are strict bounds, with exact rational decimals at $J_0$. The permitted errors are $1/2,1,1$. The last column gives the distance of the first bound below $1/2$.

| Crossing | $\lvert a'-3\nu/2\rvert$ | $\lvert b'\rvert$ | $\lvert c'\rvert$ | First margin |
|---|---:|---:|---:|---:|
| 20 → 21 | 0.469628 | 0.304581 | 0.006570 | 0.030372 |
| 21 → 22 | 0.469289 | 0.304554 | 0.006568 | 0.030711 |
| 22 → 23 | 0.469316 | 0.304556 | 0.006568 | 0.030684 |
| 23 → 24 | 0.469335 | 0.304557 | 0.006568 | 0.030665 |
| 24 → 25 | 0.469340 | 0.304558 | 0.006568 | 0.030660 |
| 25 → 0 | 0.469342 | 0.304558 | 0.006568 | 0.030658 |
| 0 → 1 | 0.469342 | 0.304558 | 0.006568 | 0.030658 |
| 1 → 2 | 0.469342 | 0.304558 | 0.006568 | 0.030658 |
| 2 → 3 | 0.469314 | 0.304555 | 0.006568 | 0.030686 |
| 0 → 0 by translation | 0.493036 | 0.351862 | 0.006569 | 0.006964 |
| 0 → 0 by direct projection | 0.493036 | 0.351861 | 0.006568 | 0.006964 |

1. **Share the flight.** Enlarge the three columns of the patch-21 launch matrix by factors $18.82,91.50,1.01$. `SeedTen` and the nine source modules prove exact identities for the center shifts and linear parts of the maps $p=h_i+L_iq$, and prove that the full input cube maps into the common cube. The two coordinate systems have different jobs. The tube uses $p$ throughout, while the comparison with $3\nu/2$ uses the original $q$.
2. **Transport the physical solution.** `HH10.prefixAll` covers 253 full intervals of $1/16$ ms. There are 254 reference packets including the last one. The scalar and matrix residuals, signed transfer bounds, clock conditions and section tests use kernel arithmetic. The parameters stay correlated through the full chain. Each of the nine terminal calculations has its own phase within the last interval. The velocity and position tests and exclusion of earlier upward hits apply to every launch in each strip, including its boundary.
3. **Project the actual hit.** Combine the reference displacement with the signed launch correction $Vh_i$ before taking absolute values. Use the true section voltage to tighten the clock. `HH10.clockBand` gives $|t-T_i|<1845/10^{12}$ ms for **every** launch in each new source patch, with the dyadic $T_i$ from `Vertices.lean`. On a passage with $k>0$ returns up to visit $9+d$, the cumulative error is less than $1.845k$ ps (`ClockBand.prefix_time`). At $J_0$ the nine returns with no additional wait take strictly between 142.652769057688 and 142.652769090899 ms. The loop comes from translating the estimate to chart 0 and also from directly redoing all three projections there. Both use the same underlying flight and clock. `StressTen` proves that dropping the signed correction leaves a voltage offset more than eight times the budget, and substituting target 2 at source 0 puts the computed first-coordinate cost above $5/4$. These are failures of those estimates.
4. **Match the three return coordinates.** The first output coordinate minus the expanded launch coordinate has opposite signs on the first pair of faces of patch 0. For the other two pairs use launch minus output. `HH10.miranda` proves the three-dimensional Poincaré–Miranda theorem with weak signs. Its grid proof sums the oriented fluxes of the three labels. Internal faces cancel and the boundary sum is one. Some cell therefore sees changes of all three labels. Uniform continuity gives arbitrarily small simultaneous residuals, and compactness gives a common zero. Strict signs in this application place it in the interior. All three gates and the section voltage now agree. An earlier repetition would itself be an upward hit. The flow law and uniqueness extend this to a regular solution on all of $\mathbb R$ with minimality at every phase.
5. **Pass to infinite histories.** Compactness applied to increasingly long finite histories gives both a trapped orbit and a past with a chosen terminal level. Upward crossings in patch 3 are separated from the starting and ending patches of every 0-to-0 flight, and cannot occur inside such a flight. Compactness over the common current interval gives the uniform flow separation. The construction uses the proof of the physical flow from [PR #292](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/292).

## Exactly what remains

`HH10.remaining_iff` proves that the full list of covering hypotheses is now equivalent to the fourteen successors with sources **3, 4, 5, 6 and 10 through 19**. This is an equivalence for the chosen proof strategy. `HH10.conditional` would then give a positive lower bound on topological entropy of the return map, and a continuous surjection onto the two-sided binary shift intertwining its shift with the 26th return on a compact invariant set, for every current in a common neighborhood. No conclusion about a disease or treatment is intended.

The optional `pilot` directory studies those fourteen flights. On 3,557 windows it checks 56,912 scalar and 56,912 Jacobian residuals with shortened polynomial proposals. Folding discarded state tails into the last retained coefficient preserves both state endpoints. The coefficient count falls from 2,105,744 to 1,329,296, a reduction of 36.87% rounded down to two decimal places. These are planning calculations. None is counted as an additional crossing.

## Verification and reproduction

Use Python 3.12, Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The Python scripts use only the standard library. In the downloadable archive, `r9` and `round10` already contain their Lean sources. If starting from the source appendix, extract the notes as described below and first regenerate the earlier sources. The same commands work for both cases. Set `KIT` to the absolute path containing both directories, and `WORK` to a new absolute directory. Run from the pinned, built Mathlib checkout.

```sh
python3 -I "$KIT/r9/regenerate.py"
lake env python3 -I "$KIT/round10/check10.py" "$KIT/r9" "$WORK"
python3 -I "$KIT/round10/num/audit10.py" "$KIT/r9" "$WORK/formal"
```

The second command deterministically reconstructs 137 of the 163 new Lean sources, checks every earlier and new source against its manifest, compiles with warnings as errors and replays all new modules with `leanchecker`. Use `--all` to replay the earlier modules as well. The default is two compile jobs. Use `JOBS=1` with limited memory. `--stage-only` regenerates and compares sources without compiling. Reserve `--resume` for interrupted builds in a trusted work directory.

`RoundTen.lean` is the entry point. The separate arithmetic replay reads the emitted literals and checks all 254 windows, 253 links, 4,064 residuals of each of the three kinds, nine embeddings, nine terminal transfers and ten target checks. It rejects 16 deliberate corruptions. Compare with `num/audit10.log`. It shares the proposed data with Lean. Only the formal proof supplies the analytic implications for the continuous equations.

The coordinates are adapted from [Chase Hendrick's hh-dynamics](https://github.com/ChaseHendrick/hh-dynamics/tree/7c19e93d2c24bfd289e62b82dcbe0047a17dfe5e), copyright 2026 Chase Hendrick, Apache-2.0. The kit retains the license and notice in `r9/full/NOTICE.txt`. This round builds on the numerical and formal work in [#287](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/287), [#292](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/292), [#297](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/297) and [#304](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/304).


## Extracting the Round 10 sources

Save [the pinned Round 5 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/57fc0f28c803768bbd9a9071d11a893dcdf441b5/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-5.md), [the pinned Round 6 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/1241da58bc56a90627db06f5f3de34b2fa7adf78/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-6.md), [the pinned Round 7 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/1c5af8d6cbe328bd1e90af3365bce68b824b5a3c/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-7.md), [the pinned Round 8 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/e96d60d22f869cca08f6cd73df36adb7f13c6837/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-8.md), [the pinned Round 9 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/815b5011fc0095238af4a1c9418e386ee57e9afe/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-9.md) and this raw note as `R5.md` through `R10.md`. Preserve the UTF-8 bytes. Save the extractor below as `extract10.py`. Run `python3 -I extract10.py R5.md R6.md R7.md R8.md R9.md R10.md kit`. It writes `kit/r9` and `kit/round10`. The version in the cumulative pull request works too. Only the R10 blocks in this note are used. Inspect the extracted sources before running the reproduction commands above.

```python
"""Copy the six raw notes to the paths passed below. This runs no extracted code."""
from pathlib import Path
from hashlib import sha256
import re, sys
r5,r6,r7,r8,r9,r10,root = map(Path,sys.argv[1:])
sha = lambda buf: sha256(buf).hexdigest()
pins = ('603d1028b056e4e4e1fabbe281200d9aeb03ec903a79d240c785198239c5d3e5',
        'f46e9924a125bdb25206f5f6f343899bda80c8d855bfae991e3f534f5eb6a554',
        '4a1d31ecc7e0f1dd30f469fc9b807f1acbf435704dc6a983109eb6485a8e81ca',
        '30dac0563819a6f5fd28123cf6ae146b033414b5ddfd7bd7d8046b0e7e8d7644',
        'f879609c2defa0ded77d64315ff805a8b87528e15468bfeccc65d8f1c6f4ff14')
if tuple(sha(p.read_bytes()) for p in (r5,r6,r7,r8,r9)) != pins:
    raise ValueError('check the pinned raw notes')
root.mkdir()
old, new = root/'r9', root/'round10'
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
for src,dest,tag in [(r9,old,9),(r10,new,10)]:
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
for folder in (old,new):
    for s in (folder/'source.sha256').read_text().splitlines():
        val,name=s.split()
        if not re.fullmatch(safe,name.encode()) or sha((folder/name).read_bytes())!=val:
            raise ValueError(name)
    print('PASS source checksums',folder)
```

## Round 10 source appendix

### `formal/RoundTen.lean`

````lean
<!-- R10 formal/RoundTen.lean 1927 3abc5c8a61c8c95c6d54acdad6895cc44eddc64f1c26c61e4ea6ccf50f4c92b7 -->
import RoundNine
import GraphTen
import BundleTen
import DynamicsTen
import CountTen

/-!
# Thirteen verified crossings for the Hodgkin–Huxley first-return map

The nine successive crossings from 20 to 3 and the extra self-loop
are proved by the new shared flight. Round Nine supplies the other three.
Everything here through dynamics is unconditional. The last two
statements isolate precisely what this approach still needs for entropy.
-/
noncomputable section
namespace HH10
open HH26

theorem verified : Checked := combined bundle HH9.verified

theorem thirteen :
    covered.card = 13 ∧ pending.card = 14 ∧ (covered ∪ pending).card = 27 ∧
    (∀ i j, (i,j) ∈ covered ∪ pending ↔ HH.Edge i j) ∧
    ∀ i j, (i,j) ∈ covered → TiltedEdge i j := by
  refine ⟨count.1,count.2.1,count.2.2,listed,?_⟩
  intro i j h
  obtain ⟨e,a⟩ := (mem_covered i j).mp h
  exact verified i j e a

/-- A single interval for all delays, both passages and the flow results. -/
theorem dynamics : ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ DynamicsOn δ ρ :=
  consequences verified

/-- An exact equivalence of graph hypotheses, without a necessity claim
about entropy or any other method of proving chaos. -/
theorem remaining_iff : HH10.Remaining ↔ Tilted := exact_remainder verified

theorem conditional (h : HH10.Remaining) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
      ∀ J, |J-J0| ≤ δ → HH9.ChaosAt J ∧ HH9.BinaryFactor J :=
  HH9.conditional (reduction bundle h)

end HH10

#check HH10.verified
#check HH10.thirteen
#check HH10.passage
#check HH10.cycles
#check HH10.cycle_at_center
#check HH10.dynamics
#check HH10.remaining_iff
#check HH10.conditional
#print axioms HH10.verified
#print axioms HH10.thirteen
#print axioms HH10.passage
#print axioms HH10.cycles
#print axioms HH10.cycle_at_center
#print axioms HH10.dynamics
#print axioms HH10.remaining_iff
#print axioms HH10.conditional

````

### `formal/DynamicsTen.lean`

````lean
<!-- R10 formal/DynamicsTen.lean 1525 76a9cd94d6f8f7d8803b7e829654cc4fd3dfe549bc2b4fc0f7f08fe2422634f4 -->
import CycleTen
import HistoryTen
import FlowInstabilityTen

/-!
# A common current interval and a uniform separation for the physical flow

Every individual delay is finite. The same closed current interval also
works for infinite waiting, entire escape orbits and periodic solutions.
The perturbations in Escapes need not themselves belong to the compact
invariant set. The claim concerns instability of that set.
-/
noncomputable section
namespace HH10
open HH26 HHHit HHSection HH9

structure DynamicsOn (δ ρ : ℝ) : Prop where
  nearby : Nearby δ
  short : History HH9.itinerary 3 δ
  long : ∀ d, History (delayed d) (9+d) δ
  periodic : ∀ J, |J-J0| ≤ δ → WholeOrbit J
  core : ∀ J, |J-J0| ≤ δ → LoopCore J
  unstable : ∀ J, |J-J0| ≤ δ → FlowInstability δ J
  uniform : ∀ J, |J-J0| ≤ δ → Escapes δ J ρ
  family : ∀ J, |J-J0| ≤ δ →
    ∃ (X : U → ℤ → State) (Y : U → ℝ → State),
      (∀ a : U, Escape J a (X a) ∧ EscapeSolution J (X a) (Y a) ∧
        ∀ t, field J (Y a t) ≠ 0) ∧
      Function.Injective (fun p : U × ℝ => Y p.1 p.2)

theorem consequences (verified : Checked) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ DynamicsOn δ ρ := by
  obtain ⟨δ,d,h⟩ := interval verified
  obtain ⟨ρ,p,e⟩ := h.uniform_escape
  exact ⟨δ,ρ,d,p,h,h.short,h.long,fun _ hJ => h.whole miranda hJ,
    fun _ hJ => h.loopCore hJ,fun _ hJ => h.flowInstability hJ,e,
    fun _ hJ => h.escapeFamily hJ⟩

end HH10
#print axioms HH10.consequences

````

### `formal/BundleTen.lean`

````lean
<!-- R10 formal/BundleTen.lean 1232 8107779c9918dc68c612f4d721cce55775fe7c39365107040e92d8020cd98395 -->
import GraphBaseTen
import TimingAllTen
import StressTen

/-!
# Ten new physical crossings
The same actual first hit gives both results from 0. The target shift
changes the output coordinates and leaves the clock untouched.
-/
noncomputable section
namespace HH10
open HH26 HH9

def loopCap : HH26.Gram.V3 := ![493036/10^6,351862/10^6,6569/10^6]

private theorem indexTwo {α : Type} (x y z : α) : ![x,y,z] 2 = z := rfl

theorem loopResult : Result 0 0 loopCap 1845 := by
  have f := S0.precise
  obtain ⟨a,m,n⟩ := shift10
  refine ⟨self_from_margin f.edge f.sharp (by norm_num [S0.cap]) (by norm_num [S0.cap])
    (by norm_num [S0.cap,indexTwo]), sharp_translate f.sharp ?_ ?_ ?_, f.timing⟩
  · norm_num [S0.cap,loopCap]
    linarith only [a]
  · norm_num [S0.cap,loopCap]
    linarith only [m]
  · norm_num [S0.cap,loopCap,indexTwo]
    linarith only [n]

theorem bundle : Bundle :=
  ⟨S20.precise.edge,S21.precise.edge,S22.precise.edge,S23.precise.edge,
    S24.precise.edge,S25.precise.edge,S0.precise.edge,S1.precise.edge,S2.precise.edge,
    loopResult.edge⟩

theorem passage : HH9.Joined itinerary 9 := route bundle

end HH10
#print axioms HH10.loopResult
#print axioms HH10.bundle
#print axioms HH10.passage

````

### `formal/CycleTen.lean`

````lean
<!-- R10 formal/CycleTen.lean 1092 c48bae7a15b843b211b10000ac43afcdcfb43d75eb4242e93226f3cb893fd4d4 -->
import DirectTen
import MirandaTen
import TimingOrbitTen
import TimingAllTen

/-!
# A full periodic solution, using only the loop for existence

The current radius does not depend on a numerical continuation
or any of the other edges. No uniqueness of the periodic orbit or
continuous choice of its initial state is claimed.
-/
noncomputable section
namespace HH10
open HH26 HH8 HHHit HHSection

theorem cycles : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
    ∀ J, |J-J0| ≤ δ → WholeOrbit J := by
  obtain ⟨r,pos,sm,strip⟩ := robust (by norm_num [Valid]) S0.direct.edge
  refine ⟨r/2,half_pos pos,(half_lt_self pos).le.trans sm,?_⟩
  intro J hJ
  have dist := hJ.trans_lt (half_lt_self pos)
  have wide : Wide J := dist.le.trans sm
  exact (periodic_in_strip wide (strip J dist) miranda).whole wide

theorem cycle_at_center : RefinedOrbit := by
  obtain ⟨δ,d,_,h⟩ := cycles
  exact (h J0 (by simpa only [sub_self,abs_zero] using d.le)).refined clockBand

end HH10
#check HH10.cycles
#check HH10.cycle_at_center
#print axioms HH10.cycles
#print axioms HH10.cycle_at_center

````

### `formal/DirectTen.lean`

````lean
<!-- R10 formal/DirectTen.lean 2314 093c67d15816548a1e7d0a0b797ca1d5a5a23469b7188a23c40cf235d40fca2a -->
import TimingTen0

/-!
# A second certificate for the self-loop

Project the shared return at source 0 directly into target 0. Keeping the
new offset signed until after projection saves one millionth in each of
the last two bounds. No comparison of the two target charts is used.
-/
noncomputable section
namespace HH10.S0
open HH8 HH26 HH26.Gram HH9 HH9.Shared HHLink
open scoped Matrix

def directOffset : RV := (fun k => (posN k : ℝ)/10^20) - pack (center 0)
def directCap : V3 := ![493036/10^6,351861/10^6,6568/10^6]

private theorem cons2 {α : Type} {m : ℕ} (x : α) (v : Fin (m+2) → α) :
    Matrix.vecCons x v 2 = v 1 := rfl
private theorem cons3 {α : Type} {m : ℕ} (x : α) (v : Fin (m+3) → α) :
    Matrix.vecCons x v 3 = v 2 := rfl

set_option maxHeartbeats 16000000 in
theorem directRows (k : Fin 3) :
    cost w h L directOffset (Signed.Hrow v k) k < directCap k := by
  have c0 : (0 : Fin 3).castSucc = 0 := rfl
  have c1 : (1 : Fin 3).castSucc = 1 := rfl
  have c2 : (2 : Fin 3).castSucc = 2 := rfl
  simp only [cost, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    Matrix.vecMul, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    liftV, mat, vec, Matrix.of_apply]
  fin_cases k <;>
    norm_num [Signed.Hrow, Signed.extended, allowance, vtol, v, HH9.speed, speedN, h, L,
      directOffset, posN, Pi.sub_apply, pack, center, show (0 : ℤ).toNat = 0 from rfl,
      trial, grid, w, c0, c1, c2, HH8.S, HH8.A, cons2, cons3, params, determinant,
      HH26.cross, HH26.dot, M, N, H, HH26.row, val, HH26.S, B, aim, directCap,
      Pi.single_apply, show (2 : Fin 3) ≠ 0 by decide, abs_of_pos, abs_of_neg]

theorem direct : HH9.Result 0 0 directCap 1845 := by
  have pos0 : ∀ k, |p253.ref (T 0 - HHTrial.time 253) k - pack (center 0) k -
      directOffset k| ≤ 1/10^16 := EndCheck.position arrival_checked 0
  have ok0 (k : Fin 3) : directCap k ≤ limit k := by
    fin_cases k <;> norm_num [directCap, limit, cons2]
  have cert : HH9.Result 0 0 directCap 2000 :=
    HH9.Shared.finish (by norm_num [Valid]) (prefixAll start) au253 an253 bx253 jac253
      control_checked band riseP pos0 speed small up tight directRows ok0
  exact ⟨cert.edge, cert.sharp, precise.timing⟩

end HH10.S0
#print axioms HH10.S0.directRows
#print axioms HH10.S0.direct

````

### `formal/GraphTen.lean`

````lean
<!-- R10 formal/GraphTen.lean 1106 2754ac5590185b3c9513dc8e207544de7a4e7dda6338bf9c7b55a94e2d2cac82 -->
import GraphBaseTen
import Reduction9
import BinaryFactor9

/-! # Reduce the hypotheses of the Round 9 implication to fourteen successors. -/
noncomputable section
namespace HH10

theorem reduction (h : Bundle) (rem : Remaining) : HH9.Remaining := by
  intro i j ed n7 n8 n9
  by_cases new : i ≤ 2 ∨ 20 ≤ i
  · exact h.edge i j ed new
  unfold HH.Edge at ed
  rw [show j = i+1 by omega]
  exact rem i (by unfold Uncovered; omega)

/-- Relative to the checked rows, the full covering hypothesis is
equivalent to these fourteen successors. This is an equivalence of
covering estimates, without a necessity claim for chaos. -/
theorem exact_remainder (h : Checked) : Remaining ↔ HH26.Tilted := by
  constructor
  · intro rem i j ed
    by_cases src : Uncovered i
    · have eq : j = i+1 := by
        unfold Uncovered at src
        unfold HH.Edge at ed
        omega
      rw [eq]
      exact rem i src
    · exact h i j ed src
  · intro full i src
    apply full
    unfold Uncovered at src
    unfold HH.Edge
    omega

end HH10
#print axioms HH10.reduction
#print axioms HH10.exact_remainder

````

### `formal/ArrivalTenCore.lean`

````lean
<!-- R10 formal/ArrivalTenCore.lean 5514 2092bf1b52a94bbcceab26dd1db3a2a45fe46d45d00ca4155231a765d6a7c489 -->
import ArrivalTests9

/-!
# Arrival checks along a shared reference trajectory

At the prescribed return time of each source, the common polynomial
need not be centered at the target. Check the rounded *absolute* position
at the exact phase to one unit of 10⁻²⁰. Subtract the target center from
both sides to recover the signed offset used in the terminal projection.
Check velocity over the entire time bracket, as in ArrivalBounds9.
-/
namespace HH10.EndCheck
open HH8 HHTrial HHHit HHLink HHSection HH26 Set HHPacked
open HH9 (phase phase_clock speedOK speed radiusN)

def rounded (p : Packet) (a : ℤ) (y : IV) (k : Fin 4) : Bool :=
  let b := horner a a HH26.S (p.y.get k)
  decide ((y k - 1)*HHTrial.S*b.scale ≤ 10^20*b.lo ∧
          10^20*b.hi ≤ (y k + 1)*HHTrial.S*b.scale)

def check (i : ℤ) (n : ℕ) (p : Packet) (y d : IV) : Bool :=
  let a := phase i n
  decide (0 ≤ a - 8000*HH26.B ∧ a + 8000*HH26.B ≤ HH26.S ∧
    rising p ∧ ∀ k, rounded p a y k = true ∧ speedOK p a d k = true)

variable {i : ℤ} {n : ℕ} {p : Packet} {y d : IV}

theorem arrival_parts (ok : check i n p y d = true) :
    0 ≤ phase i n - 8000*HH26.B ∧ phase i n + 8000*HH26.B ≤ HH26.S ∧
    rising p ∧ ∀ k, rounded p (phase i n) y k = true ∧ speedOK p (phase i n) d k = true :=
  of_decide_eq_true ok

private theorem hs26 : 0 < (HH26.S:ℝ) := by norm_num [HH26.S]

private theorem rad :
    eta * 16 * (HH26.S:ℝ) = 8000*HH26.B := by norm_num [eta,HH26.val,B,HH26.S]

theorem band (ok : check i n p y d = true) :
    Icc (T i - eta) (T i + eta) ⊆ Icc (time n) (time (n+1)) := by
  obtain ⟨l,u,_⟩ := arrival_parts ok
  have a : (0:ℝ) ≤ phase i n - 8000*(HH26.B:ℝ) := by exact_mod_cast l
  have b : (phase i n:ℝ) + 8000*HH26.B ≤ HH26.S := by exact_mod_cast u
  rw [time_next]
  apply Icc_subset_Icc
  · apply (mul_le_mul_iff_left₀ hs26).mp
    linarith only [phase_clock i n,rad,a]
  · apply (mul_le_mul_iff_left₀ hs26).mp
    linarith only [phase_clock i n,rad,b]

theorem rounded_position (ok : check i n p y d = true) (k : Fin 4) :
    |p.ref (T i-time n) k - (y k:ℝ)/10^20| ≤ 1/10^20 := by
  obtain ⟨l0,_,_,checks⟩ := arrival_parts ok
  have bpos : 0 ≤ HH26.B := by norm_num [B,HH26.S]
  have a : 0 ≤ phase i n := by linarith only [l0,bpos]
  let coeff := p.y.get k
  let b := horner (phase i n) (phase i n) HH26.S coeff
  let z := (T i-time n)*16
  have h : 0 < (b.scale:ℝ) ∧ (b.lo:ℝ) ≤ curve z coeff*b.scale ∧
      curve z coeff*b.scale ≤ (b.hi:ℝ) :=
    horner_sound coeff a (by norm_num [HH26.S]) (phase_clock i n).ge (phase_clock i n).le
  have g : ((y k - 1)*HHTrial.S*b.scale ≤ 10^20*b.lo ∧
      10^20*b.hi ≤ (y k + 1)*HHTrial.S*b.scale) := of_decide_eq_true (checks k).1
  have l : ((y k:ℝ) - 1)*HHTrial.S*b.scale ≤ 10^20*(b.lo:ℝ) :=
    by exact_mod_cast g.1
  have r : 10^20*(b.hi:ℝ) ≤ ((y k:ℝ) + 1)*HHTrial.S*b.scale :=
    by exact_mod_cast g.2
  rw [abs_le]
  change -(1/10^20:ℝ) ≤ curve z coeff / HHTrial.S - (y k:ℝ)/10^20 ∧
    curve z coeff / HHTrial.S - (y k:ℝ)/10^20 ≤ (1:ℝ)/10^20
  have sp := HHTrial.pos
  constructor
  · field_simp
    apply (mul_le_mul_iff_left₀ h.1).mp
    linarith only [l,h.2.1]
  · field_simp
    apply (mul_le_mul_iff_left₀ h.1).mp
    linarith only [r,h.2.2]

theorem position (ok : check i n p y d = true) (j : ℤ) (k : Fin 4) :
    |p.ref (T i-time n) k - pack (center j) k -
      (((fun t => (y t:ℝ)/10^20) : RV) - pack (center j)) k| ≤ 1/10^16 := by
  rw [Pi.sub_apply,sub_sub_sub_cancel_right]
  exact (rounded_position ok k).trans (by norm_num)

theorem speedTrial (ok : check i n p y d = true)
    (k : Fin 4) {s : ℝ} (hs : s ∈ Icc (T i - eta) (T i + eta)) :
    |p.vel (s-time n) k - speed d k| ≤ vtol k := by
  obtain ⟨l0,_,_,checks⟩ := arrival_parts ok
  let coeff := prime (p.y.get k)
  let b := horner (phase i n - 8000*B) (phase i n + 8000*B) HH26.S coeff
  let z := (s-time n)*16
  have ht : ((phase i n - 8000*B:ℤ):ℝ) ≤ z*(HH26.S:ℝ) ∧
      z*(HH26.S:ℝ) ≤ ((phase i n + 8000*B:ℤ):ℝ) := by
    unfold z
    push_cast
    have a := mul_le_mul_of_nonneg_right hs.1 hs26.le
    have u := mul_le_mul_of_nonneg_right hs.2 hs26.le
    constructor <;> linarith only [phase_clock i n,rad,a,u]
  have h : 0 < (b.scale:ℝ) ∧ (b.lo:ℝ) ≤ curve z coeff*b.scale ∧
      curve z coeff*b.scale ≤ (b.hi:ℝ) :=
    horner_sound coeff l0 (by norm_num [HH26.S]) ht.1 ht.2
  have g : ((d k - radiusN k)*HHTrial.S*b.scale ≤ 16*10^10*b.lo ∧
      16*10^10*b.hi ≤ (d k + radiusN k)*HHTrial.S*b.scale) := of_decide_eq_true (checks k).2
  have l : ((d k:ℝ) - radiusN k)*HHTrial.S*b.scale ≤ 16*10^10*(b.lo:ℝ) :=
    by exact_mod_cast g.1
  have r : 16*10^10*(b.hi:ℝ) ≤ ((d k:ℝ) + radiusN k)*HHTrial.S*b.scale :=
    by exact_mod_cast g.2
  have e : vtol k = (radiusN k:ℝ)/10^10 := by fin_cases k <;> norm_num [vtol,radiusN]
  rw [e, abs_le]
  change -((radiusN k:ℝ)/10^10) ≤ curve z coeff * 16 / HHTrial.S - (d k:ℝ)/10^10 ∧
    curve z coeff * 16 / HHTrial.S - (d k:ℝ)/10^10 ≤ (radiusN k:ℝ)/10^10
  have sp := HHTrial.pos
  constructor
  · field_simp
    apply (mul_le_mul_iff_left₀ h.1).mp
    linarith only [l,h.2.1]
  · field_simp
    apply (mul_le_mul_iff_left₀ h.1).mp
    linarith only [r,h.2.2]

end HH10.EndCheck
#print axioms HH10.EndCheck.band
#print axioms HH10.EndCheck.rounded_position
#print axioms HH10.EndCheck.position
#print axioms HH10.EndCheck.speedTrial

````

### `formal/CountTen.lean`

````lean
<!-- R10 formal/CountTen.lean 2768 f4f713fca5f296e41bb95f44d437056306b035d031f0850d7230dc7804e8a5ba -->
import GraphBaseTen

/-!
# Counting the graph obligations

These finite sets record the allocation of estimates to this proof.
The open list describes the missing inputs to the graph argument.
It makes no assertion that those estimates are false.
-/
namespace HH10

def covered : Finset (ℤ × ℤ) :=
  ⟨([(0,0),(0,1),(1,2),(2,3),(7,8),(8,9),(9,10),(20,21),(21,22),(22,23),
   (23,24),(24,25),(25,0)] : List (ℤ × ℤ)), by decide⟩

def pending : Finset (ℤ × ℤ) :=
  ⟨([(3,4),(4,5),(5,6),(6,7),(10,11),(11,12),(12,13),(13,14),(14,15),
   (15,16),(16,17),(17,18),(18,19),(19,20)] : List (ℤ × ℤ)), by decide⟩

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem mem_covered (i j : ℤ) :
    (i,j) ∈ covered ↔ HH.Edge i j ∧ ¬ Uncovered i := by
  constructor
  · intro mem
    simp only [covered,Finset.mem_mk,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    unfold HH.Edge Uncovered
    rcases mem with m|m|m|m|m|m|m|m|m|m|m|m|m <;> omega
  · rintro ⟨ed,src⟩
    unfold HH.Edge at ed
    unfold Uncovered at src
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [covered] <;> omega

theorem mem_pending (i j : ℤ) :
    (i,j) ∈ pending ↔ HH.Edge i j ∧ Uncovered i := by
  constructor
  · intro mem
    simp only [pending,Finset.mem_mk,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    unfold HH.Edge Uncovered
    rcases mem with m|m|m|m|m|m|m|m|m|m|m|m|m|m <;> omega
  · rintro ⟨ed,src⟩
    unfold HH.Edge at ed
    unfold Uncovered at src
    have choices : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [pending] <;> omega

theorem listed (i j : ℤ) : (i,j) ∈ covered ∪ pending ↔ HH.Edge i j := by
  rw [Finset.mem_union,mem_covered,mem_pending]
  by_cases h : Uncovered i <;> simp [h]

theorem count :
    covered.card = 13 ∧ pending.card = 14 ∧ (covered ∪ pending).card = 27 := by
  have hd : Disjoint covered pending := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ l r
    exact (mem_covered i j |>.mp l).2 (mem_pending i j |>.mp r).2
  have hc : covered.card = 13 := rfl
  have hp : pending.card = 14 := rfl
  exact ⟨hc,hp,by rw [Finset.card_union_of_disjoint hd,hc,hp]⟩

end HH10
#print axioms HH10.count
#print axioms HH10.mem_covered
#print axioms HH10.mem_pending
#print axioms HH10.listed

````

### `formal/CubeTen.lean`

````lean
<!-- R10 formal/CubeTen.lean 6241 c359c461816e1a3fd43b9854bf0640252f4419af88632065e2e643c75c3b8034 -->
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-!
# A three-dimensional discrete Poincaré–Miranda lemma

On each oriented square take the discrete integral of `G dH` around its
perimeter, weighted by the value of `F` at its lower corner. The signed sum
over the faces of a cell vanishes if any one label is constant on the cell.
Internal faces cancel in the sum over the entire grid. The boundary conditions
make the remaining sum equal to one.
-/
namespace HH10
open Finset

/-- A vertex of this unit cell has a different label from the lower corner. -/
def Changes (F : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) : Prop :=
  ∃ a ≤ 1, ∃ b ≤ 1, ∃ c ≤ 1, F (i+a) (j+b) (k+c) ≠ F i j k

private def area (G H : ℕ → ℕ → ℤ) (j k : ℕ) : ℤ :=
  (G (j+1) k - G j k) * (H (j+1) (k+1) - H (j+1) k) -
  (G j (k+1) - G j k) * (H (j+1) (k+1) - H j (k+1))

private theorem telescope (A : ℕ → ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ range n, ∑ k ∈ range n, (A (j+1) k - A j k)) =
    ∑ k ∈ range n, (A n k - A 0 k) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  exact sum_range_sub (fun j => A j k) n

private theorem area_total (G H : ℕ → ℕ → ℤ) (n : ℕ)
    (g0 : ∀ k, G 0 k = 0) (g1 : ∀ k, G n k = 1)
    (h0 : ∀ j, H j 0 = 0) (h1 : ∀ j, H j n = 1) :
    (∑ j ∈ range n, ∑ k ∈ range n, area G H j k) = 1 := by
  let A := fun j k => G j k * (H j (k+1) - H j k)
  let B := fun j k => G j k * (H (j+1) k - H j k)
  have boundary (j k : ℕ) :
      area G H j k = (A (j+1) k - A j k) - (B j (k+1) - B j k) := by
    dsimp [area, A, B]
    ring
  calc
    _ = (∑ j ∈ range n, ∑ k ∈ range n, (A (j+1) k - A j k)) -
        (∑ j ∈ range n, ∑ k ∈ range n, (B j (k+1) - B j k)) := by
      simp only [boundary, sum_sub_distrib]
    _ = (∑ k ∈ range n, (A n k - A 0 k)) -
        (∑ j ∈ range n, (B j n - B j 0)) := by
      rw [telescope A n]
      congr 1
      apply sum_congr rfl
      intro j _
      exact sum_range_sub (B j) n
    _ = 1 := by simp [A, B, g0, g1, h0, h1, sum_range_sub (H n)]

private def faceX (F G H : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) : ℤ :=
  F i j k * area (G i) (H i) j k

private def faceY (F G H : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) : ℤ :=
  F i j k * area (fun z x => G x j z) (fun z x => H x j z) k i

private def faceZ (F G H : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) : ℤ :=
  F i j k * area (fun x y => G x y k) (fun x y => H x y k) i j

private def flux (F G H : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) : ℤ :=
  (faceX F G H (i+1) j k - faceX F G H i j k) +
  (faceY F G H i (j+1) k - faceY F G H i j k) +
  (faceZ F G H i j (k+1) - faceZ F G H i j k)

private theorem flux_total (F G H : ℕ → ℕ → ℕ → ℤ) (n : ℕ)
    (f0 : ∀ j k, F 0 j k = 0) (f1 : ∀ j k, F n j k = 1)
    (g0 : ∀ i k, G i 0 k = 0) (g1 : ∀ i k, G i n k = 1)
    (h0 : ∀ i j, H i j 0 = 0) (h1 : ∀ i j, H i j n = 1) :
    (∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, flux F G H i j k) = 1 := by
  have fx : (∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n,
      (faceX F G H (i+1) j k - faceX F G H i j k)) = 1 := by
    rw [sum_comm]
    refine Eq.trans ?_ (area_total (G n) (H n) n (g0 n) (g1 n) (h0 n) (h1 n))
    apply sum_congr rfl
    intro j _
    rw [telescope (fun i k => faceX F G H i j k) n]
    simp [faceX, f0, f1]
  have fy (i : ℕ) : (∑ j ∈ range n, ∑ k ∈ range n,
      (faceY F G H i (j+1) k - faceY F G H i j k)) = 0 := by
    rw [telescope (faceY F G H i) n]
    simp [faceY, area, g0, g1]
  have fz (i j : ℕ) : (∑ k ∈ range n, (faceZ F G H i j (k+1) - faceZ F G H i j k)) = 0 := by
    rw [sum_range_sub (faceZ F G H i j) n]
    simp [faceZ, area, h0, h1]
  simp only [flux, sum_add_distrib, fx, fy, fz, add_zero]

private theorem corners {F : ℕ → ℕ → ℕ → ℤ} {i j k : ℕ} (h : ¬ Changes F i j k) :
    F (i+1) j k = F i j k ∧ F i (j+1) k = F i j k ∧ F i j (k+1) = F i j k ∧
    F (i+1) (j+1) k = F i j k ∧ F (i+1) j (k+1) = F i j k ∧ F i (j+1) (k+1) = F i j k ∧
    F (i+1) (j+1) (k+1) = F i j k := by
  have same (a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
      F (i+a) (j+b) (k+c) = F i j k := by
    by_contra ne
    exact h ⟨a, ha, b, hb, c, hc, ne⟩
  have z : 0 ≤ (1 : ℕ) := Nat.zero_le _
  exact ⟨same 1 0 0 le_rfl z z, same 0 1 0 z le_rfl z, same 0 0 1 z z le_rfl,
    same 1 1 0 le_rfl le_rfl z, same 1 0 1 le_rfl z le_rfl, same 0 1 1 z le_rfl le_rfl,
    same 1 1 1 le_rfl le_rfl le_rfl⟩

set_option maxHeartbeats 1000000 in
private theorem flux_changes (F G H : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ)
    (nz : flux F G H i j k ≠ 0) :
    Changes F i j k ∧ Changes G i j k ∧ Changes H i j k := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    apply nz
    obtain ⟨a, b, c, _⟩ := corners h
    simp only [flux, faceX, faceY, faceZ, area, a, b, c]
    ring
  · by_contra h
    apply nz
    obtain ⟨a, b, c, d, e, f, _⟩ := corners h
    simp [flux, faceX, faceY, faceZ, area, a, b, c, d, e, f]
  · by_contra h
    apply nz
    obtain ⟨a, b, c, d, e, f, g⟩ := corners h
    simp [flux, faceX, faceY, faceZ, area, a, b, c, d, e, f, g]

/-- With opposite integer labels 0 and 1 on each pair of faces, some cell
contains a change in all three labels. Interior labels can be arbitrary. -/
theorem discrete_miranda (F G H : ℕ → ℕ → ℕ → ℤ) (n : ℕ) (_hn : 0 < n)
    (f0 : ∀ j k, F 0 j k = 0) (f1 : ∀ j k, F n j k = 1)
    (g0 : ∀ i k, G i 0 k = 0) (g1 : ∀ i k, G i n k = 1)
    (h0 : ∀ i j, H i j 0 = 0) (h1 : ∀ i j, H i j n = 1) :
    ∃ i < n, ∃ j < n, ∃ k < n, Changes F i j k ∧ Changes G i j k ∧ Changes H i j k := by
  by_contra none
  have zero : (∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, flux F G H i j k) = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro k hk
    by_contra nz
    exact none ⟨i, mem_range.mp hi, j, mem_range.mp hj, k, mem_range.mp hk,
      flux_changes F G H i j k nz⟩
  rw [flux_total F G H n f0 f1 g0 g1 h0 h1] at zero
  exact one_ne_zero zero

end HH10
#print axioms HH10.discrete_miranda

````

### `formal/EscapeTen.lean`

````lean
<!-- R10 formal/EscapeTen.lean 7007 f672fb9ba043cbfa51b0145535914fe72269a6fe340291259f308aaf0074f94d -->
import LoopTen

/-!
# An infinite past leading to a prescribed exit

Put the last visit to strip 0 at integer time zero, independently of
the length of the delay. The closed constraints in the product of
patches impose the last transverse coordinate and every return up to
visit 3. There is no return requirement after that visit.
-/
noncomputable section
namespace HH10
open HHHit HH26 HHSection HH8 HH9 Set

/-- Only indices through 3 describe the orbit. -/
structure Escape (J r : ℝ) (x : ℤ → State) : Prop where
  past : ∀ k ≤ 0, x k ∈ patch 0
  one : x 1 ∈ patch 1
  two : x 2 ∈ patch 2
  three : x 3 ∈ patch 3
  level : ν 3 (x 3) = r
  step : ∀ k < 3, nextAt J (x k) = x (k+1)
  physical : ∀ k < 3, Joint.StartsAt (J,x k) ∧ FirstAt J (x k) (waitAt J (x k)) ∧
    |waitAt J (x k) - T (max 0 k)| < eta ∧ 15 < waitAt J (x k) ∧
    waitAt J (x k) < 19 ∧ flow J (x k,waitAt J (x k)) = x (k+1)

variable {δ J r : ℝ} {x : ℤ → State}

private def labelAt (k : ℤ) : ℤ := min 3 (max 0 k)

private theorem outgoing (h : Nearby δ) (hJ : |J-J0| ≤ δ) (k : ℤ) (hk : k < 3) :
    Valid (labelAt k) ∧ StripAt J (labelAt k) (labelAt (k+1)) := by
  refine ⟨by unfold Valid labelAt; omega,h.all J hJ _ _ ?_ ?_⟩
  · unfold HH.Edge labelAt
    omega
  · unfold Uncovered labelAt
    omega

/-- The start of the finite flight is moved farther into the past as
more matching conditions are imposed. The level constraint never moves. -/
private theorem aligned (h : Nearby δ) (hJ : |J-J0| ≤ δ) (hr : r ∈ U) (u : Finset ℤ) :
    ∃ x : ℤ → State, (∀ k, x k ∈ patch (labelAt k)) ∧ ν 3 (x 3) = r ∧
      ∀ k ∈ u, k < 3 → nextAt J (x k) = x (k+1) := by
  let d := u.sup Int.natAbs
  obtain ⟨s,_,live,out⟩ := h.line d J hJ r r r hr hr hr
  let z : Aug := (J,tilt 20 (s,r,r))
  let atTime : ℤ → ℕ := fun k => min (9+d) (6+(k+d).toNat)
  refine ⟨fun k => visit (atTime k) z,?_,?_,?_⟩
  · intro k
    have hit := live.2 (atTime k) (min_le_left _ _)
    have e : delayed d (atTime k) = labelAt k := by
      unfold delayed atTime labelAt
      split_ifs <;> omega
    rw [e] at hit
    exact hit
  · dsimp only
    rw [show atTime 3 = 9+d by unfold atTime; omega]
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
  let L : Set (ℤ → State) := {x | ν 3 (x 3) = r}
  have cl : IsClosed L := isClosed_eq ((nu_cont 3).comp (continuous_apply 3)) continuous_const
  let C : ℤ → Set (ℤ → State) := fun k =>
    if k < 3 then HH.edgeSet (nextAt J) (patch (labelAt k)) k else univ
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
  have step (k : ℤ) (hk : k < 3) : nextAt J (y k) = y (k+1) := by
    have link := mem_iInter.mp matchAll k
    rw [show C k = _ from if_pos hk] at link
    exact link.2
  refine ⟨y,?_,mem 1,mem 2,mem 3,level,step,?_⟩
  · intro k hk
    have p := mem k
    rw [show labelAt k = 0 by unfold labelAt; omega] at p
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
theorem Escape.segment (e : Escape J r x) (i : ℤ) (n : ℕ) (hi : i+n ≤ 3) :
    visit n (J,x i) = x (i+n) ∧
    15 * (n:ℝ) ≤ totalTime n (J,x i) ∧ totalTime n (J,x i) ≤ 19 * (n:ℝ) ∧
    flow J (x i,totalTime n (J,x i)) = x (i+n) := by
  have wide : Wide J := (e.physical 0 (by decide)).1.1
  have comp := flow_complete wide
  induction n with
  | zero => simp [visit,totalTime,comp.start]
  | succ n ih =>
    obtain ⟨atN,lo,up,eq⟩ := ih (by omega)
    have lt : i+n < 3 := by omega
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

/-- A repeated return would reproduce the terminal state too early. -/
theorem Escape.distinct (e : Escape J r x) : InjOn x (Iic 3) := by
  have noRepeat (i j : ℤ) (lt : i < j) (bound : j ≤ 3) (eq : x i = x j) : False := by
    let n := (3-j).toNat
    have last : j+n = 3 := by unfold n; omega
    have early : i+n < 3 := by omega
    have same : x (i+n) = x 3 := by
      rw [← (e.segment i n early.le).1,eq,(e.segment j n last.le).1,last]
    have mem : x (i+n) ∈ patch (max 0 (i+n)) := by
      rcases (show i+n ≤ 0 ∨ i+n = 1 ∨ i+n = 2 by omega) with h|h|h
      · rw [max_eq_left h]
        exact e.past _ h
      · rw [h]
        exact e.one
      · rw [h]
        exact e.two
    have bad := gap (by omega : 0 ≤ max 0 (i+n) ∧ max 0 (i+n) ≤ 2) mem e.three
    rw [same,sub_self] at bad
    norm_num at bad
  intro i hi j hj eq
  rcases lt_trichotomy i j with lt|same|gt
  · exact (noRepeat i j lt hj eq).elim
  · exact same
  · exact (noRepeat j i gt hi eq.symm).elim

end HH10

#print axioms HH10.Nearby.escape
#print axioms HH10.Escape.segment
#print axioms HH10.Escape.distinct

````

### `formal/FlowInstabilityTen.lean`

````lean
<!-- R10 formal/FlowInstabilityTen.lean 11140 b056e92bdee7ca596b248dbec028fd32fa0866c1259fd9f674e004789419841c -->
import InstabilityTen

/-!
# Instability at physical times

Sweep out the flights of the invariant kernel. The resulting compact
set is invariant under every nonnegative flow time. Every point in
patch 3 has positive upward speed and therefore misses the interiors
of these first-return flights. It also misses the endpoints in patch 0.
Taking all one-step flights from 0 to 0 on the closed current interval
makes the positive separation uniform in the current. Finally the
perturbations from InstabilityTen reach patch 3 at arbitrarily late
physical times, separated even from every phase of the invariant set.
-/
noncomputable section
namespace HH10
open HHHit HH26 HHSection HH8 HH9 Set

def sweepOf {X : Type} (A : Set X) (T : X → ℝ) (F : X × ℝ → State) : Set State :=
  {y | ∃ x ∈ A, ∃ s ∈ Icc 0 (T x), F (x,s) = y}

def swept (J : ℝ) := sweepOf (kernelAt J) (waitAt J) (flow J)

def Escapes (δ J ρ : ℝ) : Prop :=
  ∀ x ∈ sensitive δ J, ∀ ε : ℝ, 0 < ε → ∀ L : ℝ,
    ∃ y ∈ patch 0, dist x y < ε ∧ ∃ t : ℝ, 0 ≤ t ∧ L < t ∧
      flow J (y,t) ∈ patch 3 ∧ (∀ w ∈ swept J, ρ < dist w (flow J (y,t))) ∧
      ρ < dist (flow J (x,t)) (flow J (y,t))

structure FlowInstability (δ J : ℝ) : Prop where
  sectionResult : Instability δ J
  sub : kernelAt J ⊆ swept J
  safe : swept J ⊆ {x | Safe x}
  compact : IsCompact (swept J)
  invariant : ∀ t : ℝ, 0 ≤ t → (fun x => flow J (x,t)) '' swept J = swept J
  escapes : ∃ ρ > 0, Escapes δ J ρ

private theorem sweep_compact {X : Type} [TopologicalSpace X] [T2Space X]
    {A : Set X} {T : X → ℝ} {F : X × ℝ → State}
    (ca : IsCompact A) (ct : ContinuousOn T A) (cf : Continuous F) :
    IsCompact (sweepOf A T F) := by
  obtain ⟨B,hb⟩ := ca.exists_bound_of_continuousOn ct
  let R := A ×ˢ Icc (0:ℝ) B
  let D := {p ∈ R | p.2 ≤ T p.1}
  have cr : IsCompact R := ca.prod isCompact_Icc
  have cd : IsCompact D := cr.of_isClosed_subset
    (cr.isClosed.isClosed_le continuous_snd.continuousOn
      (ct.comp continuous_fst.continuousOn (fun _ hp => hp.1))) (fun _ hp => hp.1)
  have eq : sweepOf A T F = F '' D := by
    ext y
    constructor
    · rintro ⟨x,hx,s,hs,rfl⟩
      have le : T x ≤ B := (le_abs_self _).trans (by simpa using hb x hx)
      exact ⟨(x,s),⟨⟨hx,hs.1,hs.2.trans le⟩,hs.2⟩,rfl⟩
    · rintro ⟨⟨x,s⟩,hp,rfl⟩
      exact ⟨x,hp.1.1,s,⟨hp.1.2.1,hp.2⟩,rfl⟩
  rw [eq]
  exact cd.image cf

variable {δ J : ℝ} {x : State}

private theorem duration {t : ℝ} {i : ℤ} (hi : Valid i)
    (b : |t - T i| < eta) : 15 < t := by
  obtain ⟨_,_,_,a,_⟩ := center_box hi
  linarith only [a,(abs_lt.mp b).1,eta_pos.2]

theorem LoopCore.in_swept (k : LoopCore J) : kernelAt J ⊆ swept J := by
  intro x hx
  obtain ⟨st,hit,_⟩ := k.physical x hx
  exact ⟨x,hx,0,⟨le_rfl,hit.pos.le⟩,(flow_complete st.1).start _⟩

theorem LoopCore.swept_safe (k : LoopCore J) : swept J ⊆ {x | Safe x} := by
  rintro _ ⟨x,hx,s,hs,rfl⟩
  have st := (k.physical x hx).1
  exact (flow_complete st.1).safe x st.2.1 s hs.1

private theorem short_step (k : LoopCore J) (wide : Wide J) {t : ℝ}
    (ht : 0 ≤ t) (small : t ≤ 15) : (fun x => flow J (x,t)) '' swept J = swept J := by
  have c := flow_complete wide
  have bound (v : State) (hv : v ∈ kernelAt J) : t ≤ waitAt J v :=
    small.trans (duration (by unfold Valid; omega : Valid 0) (k.physical v hv).2.2.1).le
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,s,hs,rfl⟩,rfl⟩
    obtain ⟨st,_,_,endpt⟩ := k.physical x hx
    change flow J (flow J (x,s),t) ∈ swept J
    rw [← c.add st.2.1 hs.1 ht]
    rcases le_or_gt (s+t) (waitAt J x) with le|gt
    · exact ⟨x,hx,s+t,⟨add_nonneg hs.1 ht,le⟩,rfl⟩
    have hy : nextAt J x ∈ kernelAt J := k.invariant.subset ⟨x,hx,rfl⟩
    have pos := sub_nonneg.mpr gt.le
    refine ⟨nextAt J x,hy,s+t-waitAt J x,⟨pos,?_⟩,?_⟩
    · exact le_trans (by linarith only [hs.2]) (bound _ hy)
    · rw [← endpt,← c.add st.2.1 (k.physical x hx).2.1.pos.le pos,add_sub_cancel]
  · rintro _ ⟨x,hx,s,hs,rfl⟩
    rcases le_or_gt t s with le|gt
    · refine ⟨flow J (x,s-t),⟨x,hx,s-t,⟨sub_nonneg.mpr le,
        (sub_le_self _ ht).trans hs.2⟩,rfl⟩,?_⟩
      change flow J (flow J (x,s-t),t) = _
      rw [← c.add (k.physical x hx).1.2.1 (sub_nonneg.mpr le) ht,sub_add_cancel]
    obtain ⟨y,hy,e⟩ := k.invariant.symm.subset hx
    have pos : 0 ≤ waitAt J y + s - t := by linarith only [bound _ hy,hs.1]
    refine ⟨flow J (y,waitAt J y+s-t),⟨y,hy,_,⟨pos,by linarith only [gt]⟩,rfl⟩,?_⟩
    obtain ⟨st,hit,_,endpt⟩ := k.physical y hy
    change flow J (flow J (y,waitAt J y+s-t),t) = _
    rw [← c.add st.2.1 pos ht,sub_add_cancel,c.add st.2.1 hit.pos.le hs.1,endpt,e]

theorem LoopCore.swept_invariant (k : LoopCore J) (wide : Wide J) (t : ℝ) (ht : 0 ≤ t) :
    (fun x => flow J (x,t)) '' swept J = swept J := by
  suffices ∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ 15*n →
      (fun x => flow J (x,s)) '' swept J = swept J by
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact this n t ht (by linarith only [ht,hn])
  intro n
  induction n with
  | zero =>
    intro s hs le
    exact short_step k wide hs (by norm_num at le; linarith only [le])
  | succ n ih =>
    intro s hs le
    by_cases sm : s ≤ 15
    · exact short_step k wide hs sm
    have pos : 0 ≤ s-15 := by linarith only [sm]
    have lim : s-15 ≤ 15*n := by rw [Nat.cast_succ] at le; linarith only [le]
    calc
      _ = (fun x => flow J (x,15)) '' ((fun x => flow J (x,s-15)) '' swept J) := by
        rw [image_image]
        apply image_congr
        intro x hx
        rw [← (flow_complete wide).add (k.swept_safe hx) pos (by norm_num),sub_add_cancel]
      _ = _ := by rw [ih _ pos lim,short_step k wide (by norm_num : (0:ℝ) ≤ 15) le_rfl]

private theorem terminal_up (wide : Wide J) (hx : x ∈ patch 3) :
    x.1 = 9/2 ∧ 0 < (field J x).1 := by
  have v : Valid 3 := by unfold Valid; omega
  obtain ⟨_,volts,up,_⟩ := launch v (patch_sub v hx)
  have eq : (field J x).1 = (field J0 x).1 + (J-J0) := by
    simp only [field,drive]
    ring
  have low := (abs_le.mp (show |J-J0| ≤ 1/1000 from wide)).1
  exact ⟨volts,by linarith only [up,eq,low]⟩

private theorem outside (hx : x ∈ patch 0) : x ∉ patch 3 := by
  intro hx'
  have g := gap (by decide : (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 2) hx hx'
  rw [sub_self] at g
  norm_num at g

private def window (δ : ℝ) := stays (departure 1) 1 δ

private theorem one_step (h : Nearby δ) : History (departure 1) 1 δ := by
  refine history ⟨?_,h.small,?_⟩
  · intro k hk
    unfold Valid departure
    split <;> omega
  · intro k hk K hK
    rw [show k = 0 by omega]
    exact h.zero_strip hK

private theorem inside_window (h : Nearby δ) (hJ : |J-J0| ≤ δ) :
    swept J ⊆ sweepOf (window δ) elapsed family := by
  rintro _ ⟨x,hx,s,hs,rfl⟩
  have k := h.loopCore hJ
  refine ⟨(J,x),⟨hJ,?_⟩,s,hs,rfl⟩
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact k.sub hx
  · exact k.sub (k.invariant.subset ⟨x,hx,rfl⟩)

private theorem avoids_three (h : Nearby δ) :
    Disjoint (sweepOf (window δ) elapsed family) (patch 3) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨K,x⟩,live,s,hs,rfl⟩ hit
  change flow K (x,s) ∈ patch 3 at hit
  have wide : Wide K := live.1.trans h.small
  have first : FirstAt K x (elapsed (K,x)) :=
    ((one_step h).first 0 (by decide) _ live).1
  rcases eq_or_lt_of_le hs.1 with eq|pos
  · rw [← eq,(flow_complete wide).start] at hit
    exact outside (live.2 0 (by decide)) hit
  rcases eq_or_lt_of_le hs.2 with eq|lt
  · rw [eq] at hit
    exact outside (live.2 1 le_rfl) hit
  obtain ⟨volts,up⟩ := terminal_up wide hit
  exact up.not_ge (first.earlier s pos lt volts).le

/-- A single radius separates the flights at all admissible currents. -/
theorem Nearby.flow_gap (h : Nearby δ) : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ K, |K-J0| ≤ δ → ∀ w ∈ swept K, ∀ y ∈ patch 3, ρ < dist w y := by
  let A := sweepOf (window δ) elapsed family
  have c : IsCompact A := sweep_compact (one_step h).compact
    ((one_step h).elapsed 0 (by decide)) family_cont
  by_cases ne : (A ×ˢ patch 3).Nonempty
  · obtain ⟨p,hp,low⟩ := (c.prod (patch_compact 3)).exists_isMinOn ne continuous_dist.continuousOn
    have diff : p.1 ≠ p.2 := fun e =>
      disjoint_left.mp (avoids_three h) hp.1 (e.symm ▸ hp.2)
    have pos := dist_pos.mpr diff
    refine ⟨dist p.1 p.2/2,half_pos pos,?_⟩
    intro K hK w hw y hy
    exact (half_lt_self pos).trans_le (low (show (w,y) ∈ A ×ˢ patch 3 from
      ⟨inside_window h hK hw,hy⟩))
  · exact ⟨1,by norm_num,fun _ hK w hw y hy =>
      (ne ⟨(w,y),inside_window h hK hw,hy⟩).elim⟩

private theorem late_time (h : Nearby δ) {d : ℕ} {z : Aug}
    (live : z ∈ stays (departure d) (d+3) δ) :
    15 * ((d+3:ℕ):ℝ) ≤ totalTime (d+3) z := by
  suffices ∀ i ≤ d+3, 15 * (i:ℝ) ≤ totalTime i z from this _ le_rfl
  intro i
  induction i with
  | zero => intro _; simp [totalTime]
  | succ i ih =>
    intro hi
    have v : Valid (departure d i) := by unfold Valid departure; split <;> omega
    have b := duration v (((h.departures d).first i hi z live).2)
    rw [totalTime,Nat.cast_succ,mul_add,mul_one]
    exact add_le_add (ih (Nat.le_of_succ_le hi)) b.le

theorem Nearby.uniform_escape (h : Nearby δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ K, |K-J0| ≤ δ → Escapes δ K ρ := by
  obtain ⟨ρ,pos,gap⟩ := h.flow_gap
  refine ⟨ρ,pos,?_⟩
  intro K hK x hx ε he L
  obtain ⟨N,hN⟩ := exists_nat_gt L
  obtain ⟨y,hy,close,d,le,live,_⟩ := (h.instability hK).leaves x hx ε he N
  let z : Aug := (K,y)
  have time : L < totalTime (d+3) z := by
    have bound : (N:ℝ) ≤ d := by exact_mod_cast le
    apply lt_of_lt_of_le _ (late_time h live)
    push_cast
    linarith only [hN,bound,Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨nonneg,eq⟩ := (h.departures d).physical _ le_rfl z live
  have hit : flow K (y,totalTime (d+3) z) ∈ patch 3 := by
    have endpt := live.2 (d+3) le_rfl
    rw [show departure d (d+3) = 3 by unfold departure; split <;> omega] at endpt
    exact eq.symm ▸ endpt
  have k := h.loopCore hK
  have inSet : flow K (x,totalTime (d+3) z) ∈ swept K :=
    (k.swept_invariant (hK.trans h.small) _ nonneg).subset
      ⟨x,k.in_swept (sensitive_sub _ _ hx),rfl⟩
  exact ⟨y,hy,close,_,nonneg,time,hit,fun w hw => gap K hK w hw _ hit,gap K hK _ inSet _ hit⟩

theorem Nearby.flowInstability (h : Nearby δ) (hJ : |J-J0| ≤ δ) :
    FlowInstability δ J := by
  obtain ⟨ρ,pos,esc⟩ := h.uniform_escape
  have k := h.loopCore hJ
  have wide : Wide J := hJ.trans h.small
  exact ⟨h.instability hJ,k.in_swept,k.swept_safe,
    sweep_compact k.compact k.clock (flow_complete wide).joint,
    k.swept_invariant wide,ρ,pos,esc J hJ⟩

end HH10

#print axioms HH10.LoopCore.swept_invariant
#print axioms HH10.Nearby.flow_gap
#print axioms HH10.Nearby.uniform_escape
#print axioms HH10.Nearby.flowInstability

````

### `formal/GapTen.lean`

````lean
<!-- R10 formal/GapTen.lean 2210 ff8a674a5de940fcfa9f404706c083b8e5a59e25740babc1d3e1b4a6ae47a3a5 -->
import TiltChart

/-!
# Distinguishing exits from delayed exits

The enclosing untilted boxes alone give a poor bound on the h-gate.
Accounting for the expansion used by these four patches gives a gap
of more than 10⁻¹² between patch 3 and all three preceding patches.
-/
noncomputable section
namespace HH10
open HHHit HHSection HH26 Set

private theorem weighted {u : ℝ} (hu : u ∈ U) (a : ℝ) : |a*u| ≤ |a| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hu)

private theorem narrow {i : ℤ} (hi : 0 ≤ i ∧ i ≤ 3) {q : Y} (hq : q ∈ cube) :
    |(expand i q).1| ≤ 1/20 := by
  have small : |α i| + |β i| + |γ i| ≤ 1/20 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
      norm_num [α, β, γ, tilts, show (2:ℤ).toNat = 2 by rfl, show (3:ℤ).toNat = 3 by rfl]
  change |α i*q.1 + β i*q.2.1 + γ i*q.2.2| ≤ 1/20
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (weighted hq.1 _) (weighted hq.2.1 _))) (weighted hq.2.2 _)).trans small)

private theorem gate {i : ℤ} (hi : 0 ≤ i ∧ i ≤ 3) {x : State} (hx : x ∈ patch i) :
    |x.2.2.2 - (center i).2.2.2| ≤ 1/10^11 := by
  obtain ⟨q,hq,rfl⟩ := hx
  have a := abs_le.mp (narrow hi hq)
  have b : (expand i q).2.1 ∈ U := hq.2.1
  have c : (expand i q).2.2 ∈ U := hq.2.2
  change |(center i).2.2.2 + dot H (expand i q) - (center i).2.2.2| ≤ 1/10^11
  rw [add_sub_cancel_left]
  norm_num [dot,H,row,val,B,S]
  exact abs_le.mpr ⟨by linarith only [a.2,b.1,c.2],by linarith only [a.1,b.2,c.1]⟩

theorem gap {i : ℤ} (hi : 0 ≤ i ∧ i ≤ 2) {x y : State}
    (hx : x ∈ patch i) (hy : y ∈ patch 3) : 1/10^12 < x.2.2.2 - y.2.2.2 := by
  have a := (abs_le.mp (gate (by omega : 0 ≤ i ∧ i ≤ 3) hx)).1
  have b := (abs_le.mp (gate (by decide : (0:ℤ) ≤ 3 ∧ (3:ℤ) ≤ 3) hy)).2
  have g : 21/10^12 < (center i).2.2.2 - (center 3).2.2.2 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      norm_num [HH26.center, trial, grid, val, S, show (2:ℤ).toNat = 2 by rfl, show (3:ℤ).toNat = 3 by rfl]
  linarith only [a,b,g]

end HH10
#print axioms HH10.gap

````

### `formal/GraphBaseTen.lean`

````lean
<!-- R10 formal/GraphBaseTen.lean 2941 0bec4f0d8a84c41ae50310c3eac9d481d448720914227607d162c9e2e6c79beb -->
import Translate9
import BinaryFactor9

/-!
# Thirteen crossings and the exact complement

Nine new successor flights check the consecutive run from 20 through
25 and 0 to 3. The estimate at 0 also gives the self-loop. Together
with the earlier route from 7 to 10 these cover every graph edge
except the fourteen ordinary successors listed in Uncovered.
-/
noncomputable section
namespace HH10
open HH26

structure Bundle : Prop where
  e20 : TiltedEdge 20 21
  e21 : TiltedEdge 21 22
  e22 : TiltedEdge 22 23
  e23 : TiltedEdge 23 24
  e24 : TiltedEdge 24 25
  e25 : TiltedEdge 25 0
  e0 : TiltedEdge 0 1
  e1 : TiltedEdge 1 2
  e2 : TiltedEdge 2 3
  loop : TiltedEdge 0 0

def Uncovered (i : ℤ) : Prop := (3 ≤ i ∧ i ≤ 6) ∨ (10 ≤ i ∧ i ≤ 19)
def Remaining : Prop := ∀ i, Uncovered i → TiltedEdge i (i+1)

theorem Bundle.edge (h : Bundle) (i j : ℤ) (ed : HH.Edge i j)
    (src : i ≤ 2 ∨ 20 ≤ i) : TiltedEdge i j := by
  unfold HH.Edge at ed
  have cases : i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨
      i = 25 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show j = 21 by omega]
    exact h.e20
  · rw [show j = 22 by omega]
    exact h.e21
  · rw [show j = 23 by omega]
    exact h.e22
  · rw [show j = 24 by omega]
    exact h.e23
  · rw [show j = 25 by omega]
    exact h.e24
  · rw [show j = 0 by omega]
    exact h.e25
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact h.loop
    · exact h.e0
  · rw [show j = 2 by omega]
    exact h.e1
  · rw [show j = 3 by omega]
    exact h.e2

def Checked : Prop := ∀ i j, HH.Edge i j → ¬Uncovered i → TiltedEdge i j

theorem combined (h : Bundle)
    (old : TiltedEdge 7 8 ∧ TiltedEdge 8 9 ∧ TiltedEdge 9 10) : Checked := by
  intro i j ed src
  unfold Uncovered at src
  by_cases new : i ≤ 2 ∨ 20 ≤ i
  · exact h.edge i j ed new
  unfold HH.Edge at ed
  rcases (show i = 7 ∨ i = 8 ∨ i = 9 by omega) with rfl|rfl|rfl
  · rw [show j = 8 by omega]
    exact old.1
  · rw [show j = 9 by omega]
    exact old.2.1
  · rw [show j = 10 by omega]
    exact old.2.2

/-- Wait for d extra returns in patch 0 before exiting towards 1. -/
def delayed (d k : ℕ) : ℤ :=
  if k < 6 then 20 + (k : ℤ) else if k ≤ 6+d then 0 else (k : ℤ) - 6 - d

theorem delayed_valid (d k : ℕ) (hk : k ≤ 9+d) : Valid (delayed d k) := by
  unfold Valid delayed
  split_ifs <;> omega

theorem delayed_edge (d k : ℕ) (hk : k < 9+d) :
    HH.Edge (delayed d k) (delayed d (k+1)) ∧
      (delayed d k ≤ 2 ∨ 20 ≤ delayed d k) := by
  unfold HH.Edge delayed
  split_ifs <;> omega

abbrev itinerary := delayed 0

theorem route (h : Bundle) : HH9.Joined itinerary 9 := by
  apply HH9.join _ _ (delayed_valid 0)
  intro k hk
  obtain ⟨ed,src⟩ := delayed_edge 0 k hk
  exact h.edge _ _ ed src

end HH10

#print axioms HH10.combined
#print axioms HH10.route

````

### `formal/HistoryTen.lean`

````lean
<!-- R10 formal/HistoryTen.lean 9633 20d5c71fcd16e1bed6ea62af1afd063d9b86a10485d2cac6edc342881d0a6529 -->
import EscapeTen

/-!
# A physical solution through the infinite past of an exit

Time zero is the visit to patch 3. For a given real time choose a visit
strictly earlier, then run the physical flow forward from that visit.
All such choices agree by the forward flow law. The choice works on an
open interval around the given time, including at every return.
-/
noncomputable section
namespace HH10
open HHHit HH26 HH8 HH9 HHSection Set Filter Topology

/-- Milliseconds before the terminal visit. -/
def pastClock (J : ℝ) (x : ℤ → State) : ℕ → ℝ
  | 0 => 0
  | n+1 => waitAt J (x (2-n)) + pastClock J x n

structure EscapeSolution (J : ℝ) (x : ℤ → State) (y : ℝ → State) : Prop where
  terminal : y 0 = x 3
  visits : ∀ n : ℕ, y (-pastClock J x n) = x (3-n)
  safe : ∀ t, Safe (y t)
  ode : ∀ t, HasDerivAt y (field J (y t)) t
  restart : ∀ t u, 0 ≤ u → flow J (y t,u) = y (t+u)

variable {J r : ℝ} {x : ℤ → State} {y : ℝ → State}

private theorem backStep (e : Escape J r x) (n : ℕ) :
    Safe (x (2-n)) ∧ FirstAt J (x (2-n)) (waitAt J (x (2-n))) ∧
    15 < waitAt J (x (2-n)) ∧ waitAt J (x (2-n)) < 19 ∧
    flow J (x (2-n),waitAt J (x (2-n))) = x (3-n) := by
  obtain ⟨st,f,_,a,b,g⟩ := e.physical (2-n) (by omega)
  rw [show (2:ℤ)-n+1 = 3-n by omega] at g
  exact ⟨st.2.1,f,a,b,g⟩

theorem Escape.clockBounds (e : Escape J r x) (n : ℕ) :
    15 * (n:ℝ) ≤ pastClock J x n ∧ pastClock J x n ≤ 19 * (n:ℝ) := by
  induction n with
  | zero => simp [pastClock]
  | succ n ih =>
    obtain ⟨_,_,lo,hi,_⟩ := backStep e n
    rw [pastClock,Nat.cast_succ]
    constructor <;> linarith only [lo,hi,ih.1,ih.2]

private def fromVisit (J : ℝ) (x : ℤ → State) (t : ℝ) (n : ℕ) : State :=
  flow J (x (3-n),t+pastClock J x n)

private theorem agreeLater (e : Escape J r x) (t : ℝ) (n m : ℕ)
    (hn : 0 ≤ t+pastClock J x n) (le : n ≤ m) :
    0 ≤ t+pastClock J x m ∧ fromVisit J x t m = fromVisit J x t n := by
  induction m, le using Nat.le_induction with
  | base => exact ⟨hn,rfl⟩
  | succ m _ ih =>
    obtain ⟨safe,f,_,_,step⟩ := backStep e m
    have eq : t + pastClock J x (m+1) = waitAt J (x (2-m)) + (t+pastClock J x m) := by
      rw [pastClock,add_left_comm]
    refine ⟨eq.symm ▸ add_nonneg f.pos.le ih.1,Eq.trans ?_ ih.2⟩
    have comp := flow_complete (show Wide J from (e.physical 0 (by decide)).1.1)
    unfold fromVisit
    rw [eq,show (3:ℤ)-↑(m+1) = 2-m by omega,comp.add safe f.pos.le ih.1,step]

set_option maxHeartbeats 700000 in
theorem Escape.entire (e : Escape J r x) : ∃ y, EscapeSolution J x y := by
  have comp := flow_complete (show Wide J from (e.physical 0 (by decide)).1.1)
  have safe (n : ℕ) : Safe (x (3-n)) := by
    obtain ⟨a,f,_,_,step⟩ := backStep e n
    rw [← step]
    exact comp.safe _ a _ f.pos.le
  have past (t : ℝ) : ∃ n : ℕ, 0 < t+pastClock J x n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-t/15)
    exact ⟨n,by linarith only [hn,(e.clockBounds n).1]⟩
  choose N pos using past
  let z : ℝ → State := fun t => fromVisit J x t (N t)
  have readAt (t : ℝ) (n : ℕ) (hn : 0 ≤ t+pastClock J x n) :
      z t = flow J (x (3-n),t+pastClock J x n) := by
    rcases le_total (N t) n with le|ge
    · exact (agreeLater e t (N t) n (pos t).le le).2.symm
    · exact (agreeLater e t n (N t) hn ge).2
  have hits (n : ℕ) : z (-pastClock J x n) = x (3-n) := by
    rw [readAt _ n (by simp),neg_add_cancel,comp.start]
  refine ⟨z,by simpa only [pastClock,neg_zero,Nat.cast_zero,sub_zero] using hits 0,hits,?_,?_,?_⟩
  · intro t
    exact comp.safe _ (safe (N t)) _ (pos t).le
  · intro t
    let n := N t
    have h := (comp.solves _ (safe n) _ (pos t).le).comp_add_const t (pastClock J x n)
    have near : ∀ᶠ u : ℝ in 𝓝 t, 0 < u+pastClock J x n :=
      (continuous_id'.add continuous_const).continuousAt.eventually (lt_mem_nhds (pos t))
    exact h.congr_of_eventuallyEq (near.mono fun u hu => readAt u n hu.le)
  · intro t u hu
    have valid : 0 ≤ t+u+pastClock J x (N t) := by linarith only [hu,pos t]
    rw [readAt t _ (pos t).le,readAt _ (N t) valid,← comp.add (safe (N t)) (pos t).le hu,
      add_right_comm t]

variable {q : ℝ} {w : ℤ → State} {z : ℝ → State}

/-- No terminal state from any such escape can occur earlier. At a
recorded visit use the gap in the h gate. Between visits use the sign
of every intervening hit. -/
theorem EscapeSolution.beforeExit (o : EscapeSolution J x y) (e : Escape J r x)
    (f : Escape J q w) (p : ℝ) (hp : 0 < p) : y (-p) ≠ w 3 := by
  have locate (n : ℕ) (hn : p ≤ pastClock J x n) :
      ∃ k : ℕ, pastClock J x k < p ∧ p ≤ pastClock J x (k+1) := by
    induction n with
    | zero => exact (hp.not_ge hn).elim
    | succ n ih =>
      rcases lt_or_ge (pastClock J x n) p with lt|ge
      · exact ⟨n,lt,hn⟩
      · exact ih ge
  obtain ⟨n,hn⟩ := exists_nat_gt (p/15)
  obtain ⟨k,lo,hi⟩ := locate n (by linarith only [hn,(e.clockBounds n).1])
  intro eq
  have start : y (-pastClock J x (k+1)) = x (2-k) := by
    rw [o.visits,show (3:ℤ)-↑(k+1) = 2-k by omega]
  rcases hi.eq_or_lt with endpt|inside
  · rw [endpt,start] at eq
    have prior : x (2-k) ∈ patch (max 0 (2-k)) := by
      rcases (show (2:ℤ)-k ≤ 0 ∨ (2:ℤ)-k = 1 ∨ (2:ℤ)-k = 2 by omega) with h|h|h
      · rw [max_eq_left h]
        exact e.past _ h
      · rw [h]
        exact e.one
      · rw [h]
        exact e.two
    have bad := gap (by omega : 0 ≤ max 0 ((2:ℤ)-k) ∧ max 0 ((2:ℤ)-k) ≤ 2) prior f.three
    rw [eq,sub_self] at bad
    norm_num at bad
  let u := pastClock J x (k+1) - p
  have pos : 0 < u := sub_pos.mpr inside
  have early : u < waitAt J (x (2-k)) := by
    unfold u
    rw [pastClock]
    linarith only [lo]
  have land : flow J (x (2-k),u) = w 3 := by
    rw [← start,o.restart _ _ pos.le,show -pastClock J x (k+1)+u = -p by unfold u; ring,eq]
  obtain ⟨_,hit,_,_,last⟩ := backStep f 0
  simp only [Nat.cast_zero,sub_zero] at last hit
  have voltage : (w 3).1 = 9/2 := by rw [← last]; exact hit.hit
  have up : 0 < (field J (w 3)).1 := by rw [← last]; exact hit.up
  have earlier := (backStep e k).2.1.earlier u pos early (by rw [land]; exact voltage)
  rw [land] at earlier
  exact up.not_ge earlier.le

theorem EscapeSolution.noEarlier (o : EscapeSolution J x y) (e : Escape J r x)
    (p : ℝ) (hp : 0 < p) : y (-p) ≠ y 0 := by
  rw [o.terminal]
  exact o.beforeExit e e p hp

private theorem shiftHit (a : EscapeSolution J x y) (e : Escape J r x)
    (b : EscapeSolution J w z) {s t : ℝ} (eq : y s = z t) : y (-(t-s)) = w 3 := by
  have comp := flow_complete (show Wide J from (e.physical 0 (by decide)).1.1)
  rw [← b.terminal]
  rcases le_total 0 t with ht|ht
  · apply comp.injOn ht (a.safe _) (b.safe _)
    change flow J (y (-(t-s)),t) = flow J (z 0,t)
    rw [a.restart _ _ ht,b.restart _ _ ht,zero_add,show -(t-s)+t=s by ring,eq]
  · have h := congrArg (fun v => flow J (v,-t)) eq
    rw [a.restart _ _ (neg_nonneg.mpr ht),b.restart _ _ (neg_nonneg.mpr ht),
      add_neg_cancel,show s + -t = -(t-s) by ring] at h
    exact h

/-- Distinct terminal levels distinguish entire orbits, even if the
two solutions are compared at different real times. -/
theorem EscapeSolution.separate (a : EscapeSolution J x y) (e : Escape J r x)
    (b : EscapeSolution J w z) (f : Escape J q w) {s t : ℝ} (eq : y s = z t) :
    r = q ∧ s = t := by
  rcases lt_trichotomy s t with lt|same|gt
  · exact (a.beforeExit e f (t-s) (sub_pos.mpr lt) (shiftHit a e b eq)).elim
  · have h := shiftHit a e b eq
    rw [same,sub_self,neg_zero,a.terminal] at h
    exact ⟨e.level.symm.trans ((congrArg (ν 3) h).trans f.level),same⟩
  · exact (b.beforeExit f e (s-t) (sub_pos.mpr gt) (shiftHit b f a eq.symm)).elim

theorem EscapeSolution.injective (o : EscapeSolution J x y) (e : Escape J r x) :
    Function.Injective y := fun _ _ eq => (o.separate e o e eq).2

theorem EscapeSolution.regular (o : EscapeSolution J x y) (e : Escape J r x) (t : ℝ) :
    field J (y t) ≠ 0 := by
  intro rest
  have comp := flow_complete (show Wide J from (e.physical 0 (by decide)).1.1)
  have eq : flow J (y t,1) = y t := by
    apply comp.agree (o.safe t) (f := fun _ => y t) rfl zero_le_one
    intro u _
    rw [rest]
    exact hasDerivAt_const _ _
  rw [o.restart _ _ zero_le_one] at eq
  have bad := o.injective e eq
  linarith only [bad]

/-- One entire solution for each level of the closed interval. Every
pair of level and time gives a different physical state. No continuity
of the choice in the level is asserted. -/
theorem Nearby.escapeFamily {δ : ℝ} (h : Nearby δ) (hJ : |J-J0| ≤ δ) :
    ∃ (X : U → ℤ → State) (Y : U → ℝ → State),
      (∀ a : U, Escape J a (X a) ∧ EscapeSolution J (X a) (Y a) ∧
        ∀ t, field J (Y a t) ≠ 0) ∧
      Function.Injective (fun p : U × ℝ => Y p.1 p.2) := by
  choose X ex using fun a : U => h.escape hJ a a.property
  choose Y sol using fun a : U => (ex a).entire
  refine ⟨X,Y,fun a => ⟨ex a,sol a,(sol a).regular (ex a)⟩,?_⟩
  rintro ⟨a,s⟩ ⟨b,t⟩ eq
  obtain ⟨level,time⟩ := (sol a).separate (ex a) (sol b) (ex b) (s := s) (t := t) eq
  exact Prod.ext (Subtype.ext level) time

end HH10

#print axioms HH10.Escape.clockBounds
#print axioms HH10.Escape.entire
#print axioms HH10.EscapeSolution.beforeExit
#print axioms HH10.EscapeSolution.noEarlier
#print axioms HH10.EscapeSolution.separate
#print axioms HH10.EscapeSolution.injective
#print axioms HH10.EscapeSolution.regular
#print axioms HH10.Nearby.escapeFamily

````

### `formal/InstabilityTen.lean`

````lean
<!-- R10 formal/InstabilityTen.lean 7345 0973090e3a7a581be10b5c9a376246992595aa3c367d112c145624c4253d2548 -->
import LoopTen

/-!
# Return-map instability of the invariant kernel in patch 0

A launch can wait for arbitrarily many returns before reaching patch 3.
Center longer such histories far from both ends. Compactness in the
two-sided trajectory space produces a full orbit all of whose points
are limits of arbitrarily late departures. Taking the invariant core
of that closed condition gives a nonempty compact invariant subset.
Every neighborhood of any point in that subset contains a launch whose
first returns eventually separate from the *entire* patch-0 kernel.
This concerns return counts, without synchronizing the two flight clocks.
-/
noncomputable section
namespace HH10
open HHHit HH26 HHSection HH8 HH9 Set Function

/-- Start in 0, take d extra loops and then make the three returns to 3. -/
def departure (d k : ℕ) : ℤ := if k ≤ d then 0 else (k : ℤ) - d

def late (δ J : ℝ) (N : ℕ) : Set State :=
  {x | ∃ d : ℕ, N ≤ d ∧ (J,x) ∈ stays (departure d) (d+3) δ}

def limitSet (δ J : ℝ) : Set State := patch 0 ∩ ⋂ N, closure (late δ J N)

def sensitive (δ J : ℝ) := HH.core (nextAt J) (limitSet δ J)

structure Instability (δ J : ℝ) : Prop where
  inhabited : (sensitive δ J).Nonempty
  sub : sensitive δ J ⊆ kernelAt J
  compact : IsCompact (sensitive δ J)
  invariant : nextAt J '' sensitive δ J = sensitive δ J
  history : ∀ d, History (departure d) (d+3) δ
  leaves : ∀ x ∈ sensitive δ J, ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ y ∈ patch 0, dist x y < ε ∧ ∃ d : ℕ, N ≤ d ∧
      (J,y) ∈ stays (departure d) (d+3) δ ∧
      ∀ w ∈ kernelAt J, 1/10^12 < dist w ((nextAt J)^[d+3] y)

variable {δ J : ℝ}

theorem Nearby.departures (h : Nearby δ) (d : ℕ) : History (departure d) (d+3) δ := by
  refine history ⟨?_,h.small,?_⟩
  · intro k hk
    unfold Valid departure
    split_ifs <;> omega
  · intro k hk K hK
    apply h.all K hK <;> unfold departure
    · unfold HH.Edge
      split_ifs <;> omega
    · unfold Uncovered
      split_ifs <;> omega

private theorem shift_visit (n k : ℕ) (z : Aug) :
    visit k (recordAt n z) = visit (n+k) z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change nextAt z.1 (visit k (recordAt n z)) = nextAt z.1 (visit (n+k) z)
    rw [ih]

private theorem suffix {x : State} {d i N : ℕ} (hi : i + N ≤ d)
    (live : (J,x) ∈ stays (departure d) (d+3) δ) :
    visit i (J,x) ∈ late δ J N := by
  refine ⟨d-i,by omega,live.1,?_⟩
  intro k hk
  change visit k (recordAt i (J,x)) ∈ patch (departure (d-i) k)
  have idx : departure (d-i) k = departure d (i+k) := by
    unfold departure
    split_ifs <;> omega
  rw [shift_visit,idx]
  exact live.2 _ (by omega)

private theorem lim_compact (δ J : ℝ) : IsCompact (limitSet δ J) :=
  (patch_compact 0).inter_right (isClosed_iInter fun _ => isClosed_closure)

theorem sensitive_sub (δ J : ℝ) : sensitive δ J ⊆ kernelAt J := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨x,mem_iInter.mpr ?_,rfl⟩
  intro k
  have h := mem_iInter.mp hx k
  exact ⟨h.1.1,h.2⟩

private theorem cont_zero (h : Nearby δ) (hJ : |J-J0| ≤ δ) :
    ContinuousOn (nextAt J) (patch 0) :=
  Joint.next_cont (by unfold Valid; omega) (hJ.trans h.small) (h.zero_strip hJ)

/-- At a finite stage of radius n, start n steps into a wait of length
3n+1. Every observed state still has at least n steps left in patch 0. -/
theorem Nearby.sensitive_nonempty (h : Nearby δ) (hJ : |J-J0| ≤ δ) :
    (sensitive δ J).Nonempty := by
  let W : Set (ℤ → State) := {x | ∀ k, x k ∈ patch 0}
  have cw : IsCompact W := isCompact_pi_infinite (s := fun _ : ℤ => patch 0)
    (fun _ => patch_compact 0)
  let C : ℤ → Set (ℤ → State) := fun k =>
    HH.edgeSet (nextAt J) (patch 0) k ∩
    ⋂ j : ℤ, ⋂ (_ : j.natAbs ≤ k.natAbs), (fun x : ℤ → State => x j) ⁻¹'
      closure (late δ J k.natAbs)
  have cc : ∀ k, IsClosed (C k) := fun k =>
    (HH.edgeClosed (patch_compact 0) (cont_zero h hJ) k).inter
      (isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_closure.preimage (continuous_apply j))
  have localMatch : ∀ u : Finset ℤ, (W ∩ ⋂ k ∈ u, C k).Nonempty := by
    intro u
    let n := u.sup Int.natAbs
    let d := 3*n+1
    have zero : (0:ℝ) ∈ U := ⟨by norm_num,by norm_num⟩
    obtain ⟨s,_,live,_⟩ := (h.departures d).lines J hJ 0 zero 0 zero 0 zero
    let z : Aug := (J,tilt (departure d 0) (s,0,0))
    let idx := fun k : ℤ => min (k+(n:ℤ)).toNat d
    let x : ℤ → State := fun k => visit (idx k) z
    have mem (k : ℤ) : x k ∈ patch 0 := by
      have le : idx k ≤ d := min_le_right _ _
      have hx := live.2 (idx k) (by omega)
      rw [show departure d (idx k) = 0 from if_pos le] at hx
      exact hx
    refine ⟨x,mem,mem_iInter₂.mpr ?_⟩
    intro k hk
    have le : k.natAbs ≤ n := Finset.le_sup (f := Int.natAbs) hk
    refine ⟨⟨mem k,?_⟩,mem_iInter.mpr ?_⟩
    · have eq : idx (k+1) = (idx k).succ := by dsimp [idx,d]; omega
      change nextAt J (visit (idx k) z) = visit (idx (k+1)) z
      rw [eq,visit]
    · intro j
      apply mem_iInter.mpr
      intro hj
      have bound : idx j + k.natAbs ≤ d := by dsimp [idx,d]; omega
      exact subset_closure (suffix bound live)
  obtain ⟨x,wx,hx⟩ := cw.inter_iInter_nonempty C cc localMatch
  have full : x ∈ HH.full (nextAt J) (limitSet δ J) := by
    apply mem_iInter.mpr
    intro j
    refine ⟨⟨wx j,mem_iInter.mpr ?_⟩,(mem_iInter.mp hx j).1.2⟩
    intro N
    let k := ((N+j.natAbs : ℕ) : ℤ)
    have hj : j.natAbs ≤ k.natAbs := by dsimp [k]; omega
    have hk : N ≤ k.natAbs := by dsimp [k]; omega
    have inc : late δ J k.natAbs ⊆ late δ J N := by
      rintro y ⟨d,le,live⟩
      exact ⟨d,hk.trans le,live⟩
    exact closure_mono inc (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx k).2 j) hj)
  exact ⟨x 0,x,full,rfl⟩

theorem Nearby.instability (h : Nearby δ) (hJ : |J-J0| ≤ δ) : Instability δ J := by
  have sub : limitSet δ J ⊆ patch 0 := inter_subset_left
  refine ⟨h.sensitive_nonempty hJ,sensitive_sub δ J,
    HH.coreCompact (lim_compact δ J) ((cont_zero h hJ).mono sub),HH.coreInvariant _ _,
    h.departures,?_⟩
  intro x hx ε pos N
  have lim : x ∈ limitSet δ J := HH.coreSub _ hx
  obtain ⟨y,⟨d,le,live⟩,close⟩ :=
    Metric.mem_closure_iff.mp (mem_iInter.mp lim.2 N) ε pos
  have first := live.2 0 (Nat.zero_le _)
  rw [show departure d 0 = 0 from if_pos (Nat.zero_le d)] at first
  refine ⟨y,first,close,d,le,live,?_⟩
  intro w hw
  have terminal := live.2 (d+3) le_rfl
  rw [show departure d (d+3) = 3 by unfold departure; split <;> omega] at terminal
  have inside : w ∈ patch 0 := HH.coreSub _ hw
  have g := gap (by decide : (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 2) inside terminal
  have eq (i : ℕ) : (nextAt J)^[i] y = visit i (J,y) := by
    induction i with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',ih,visit]
  rw [eq]
  simp only [Prod.dist_eq]
  apply lt_of_lt_of_le _ (le_max_right _ _)
  apply lt_of_lt_of_le _ (le_max_right _ _)
  apply lt_of_lt_of_le _ (le_max_right _ _)
  rw [Real.dist_eq]
  exact g.trans_le (le_abs_self _)

end HH10

#print axioms HH10.Nearby.departures
#print axioms HH10.Nearby.sensitive_nonempty
#print axioms HH10.Nearby.instability

````

### `formal/LoopTen.lean`

````lean
<!-- R10 formal/LoopTen.lean 7782 967b93e1a4290955b47820b6e5b6929d0ed00919bd8e2120f35a27e0a83f6c4a -->
import RouteTen

/-!
# Infinite waiting and the dynamics inside patch zero

Compactness on each line of launches gives one physical trajectory
which never leaves patch 0 after entering it. Shifting longer and
longer segments of such an orbit gives a full two-sided orbit in 0.
The return is a homeomorphism on the resulting nonempty compact core.
Constancy of the patch label does not assert periodicity of the state.
-/
noncomputable section
namespace HH10
open HHHit HH26 HHSection HH8 HH9 Set

def waiting (k : ℕ) : ℤ := if k < 6 then 20 + (k : ℤ) else 0

def trappedSet (δ : ℝ) : Set Aug := ⋂ n, stays waiting n δ

variable {δ J : ℝ}

theorem Nearby.waiting_history (h : Nearby δ) (n : ℕ) : History waiting n δ := by
  refine history ⟨?_,h.small,?_⟩
  · intro k _
    unfold Valid waiting
    split_ifs <;> omega
  · intro k _ K hK
    apply h.all K hK <;> unfold waiting
    · unfold HH.Edge
      split_ifs <;> omega
    · unfold Uncovered
      split_ifs <;> omega

theorem Nearby.trapped_compact (h : Nearby δ) : IsCompact (trappedSet δ) :=
  (h.waiting_history 0).compact.of_isClosed_subset
    (isClosed_iInter fun n => (h.waiting_history n).compact.isClosed)
    (fun _ hz => mem_iInter.mp hz 0)

/-- The same launch parameter works for all future visits. -/
theorem Nearby.trapped (h : Nearby δ) (hJ : |J-J0| ≤ δ)
    (b c : ℝ) (hb : b ∈ U) (hc : c ∈ U) :
    ∃ s ∈ U, (J,tilt 20 (s,b,c)) ∈ trappedSet δ := by
  let g : ℝ → Aug := fun s => (J,tilt 20 (s,b,c))
  have gc : Continuous g := continuous_const.prodMk ((tilt_cont _).comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
  let C : ℕ → Set ℝ := fun n => g ⁻¹' stays waiting n δ
  have cc : ∀ n, IsClosed (C n) := fun n =>
    (h.waiting_history n).compact.isClosed.preimage gc
  have localMatch : ∀ u : Finset ℕ, (U ∩ ⋂ k ∈ u, C k).Nonempty := by
    intro u
    let n := u.sup id
    obtain ⟨s,hs,hit,_⟩ := (h.waiting_history n).lines J hJ b hb c hc b hb
    refine ⟨s,hs,mem_iInter₂.mpr ?_⟩
    intro k hk
    have le : k ≤ n := Finset.le_sup (f := id) hk
    exact Route.shrink le hit
  obtain ⟨s,hs,hc'⟩ := (show IsCompact U from isCompact_Icc).inter_iInter_nonempty C cc localMatch
  exact ⟨s,hs,mem_iInter.mpr fun n => mem_iInter.mp hc' n⟩

theorem trapped_disjoint (δ : ℝ) (d : ℕ) : Disjoint (trappedSet δ) (exits δ d) := by
  apply Set.disjoint_left.mpr
  intro z hz hy
  have a := (mem_iInter.mp hz (9+d)).2 (9+d) le_rfl
  have b := hy.2 (9+d) le_rfl
  rw [show waiting (9+d) = 0 by unfold waiting; split <;> omega] at a
  rw [last_index] at b
  have bad := gap (by decide : (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 2) a b
  rw [sub_self] at bad
  norm_num at bad

/-- The first-return sequence is physical at every step and cannot
accumulate at a finite time. Times are in milliseconds. -/
theorem Nearby.trapped_time (h : Nearby δ) {z : Aug} (hz : z ∈ trappedSet δ) (k : ℕ) :
    visit k z ∈ patch (waiting k) ∧
    FirstAt z.1 (visit k z) (intervalTime k z) ∧
    15 < intervalTime k z ∧ intervalTime k z < 19 ∧
    15 * (k:ℝ) ≤ totalTime k z ∧ flow z.1 (z.2,totalTime k z) = visit k z := by
  have live := mem_iInter.mp hz
  have duration (i : ℕ) : FirstAt z.1 (visit i z) (intervalTime i z) ∧
      15 < intervalTime i z ∧ intervalTime i z < 19 := by
    obtain ⟨f,near⟩ := (h.waiting_history (i+1)).first i (Nat.lt_succ_self _) z (live _)
    have v : Valid (waiting i) := by unfold Valid waiting; split <;> omega
    obtain ⟨_,_,_,c,d⟩ := center_box v
    obtain ⟨a,b⟩ := abs_lt.mp near
    refine ⟨f,?_⟩
    constructor <;> linarith only [a,b,c,d,eta_pos.2]
  refine ⟨(live k).2 k le_rfl,(duration k).1,(duration k).2.1,(duration k).2.2,?_,
    ((h.waiting_history k).physical k le_rfl z (live k)).2⟩
  induction k with
  | zero => simp [totalTime]
  | succ k ih =>
    rw [totalTime,Nat.cast_succ,mul_add,mul_one]
    exact add_le_add ih (duration k).2.1.le

def kernelAt (J : ℝ) := HH.core (nextAt J) (patch 0)

structure LoopCore (J : ℝ) : Prop where
  inhabited : (kernelAt J).Nonempty
  sub : kernelAt J ⊆ patch 0
  compact : IsCompact (kernelAt J)
  invariant : nextAt J '' kernelAt J = kernelAt J
  homeo : ∃ f : kernelAt J ≃ₜ kernelAt J, ∀ x, (f x).val = nextAt J x.val
  clock : ContinuousOn (waitAt J) (kernelAt J)
  physical : ∀ x ∈ kernelAt J, Joint.StartsAt (J,x) ∧ FirstAt J x (waitAt J x) ∧
    |waitAt J x - T 0| < eta ∧ flow J (x,waitAt J x) = nextAt J x

private theorem zero_valid : Valid 0 := by unfold Valid; omega

theorem Nearby.zero_strip (h : Nearby δ) (hJ : |J-J0| ≤ δ) : StripAt J 0 0 :=
  h.all J hJ _ _ (by unfold HH.Edge; omega) (by unfold Uncovered; omega)

theorem Nearby.two_sided (h : Nearby δ) (hJ : |J-J0| ≤ δ) :
    (HH.full (nextAt J) (patch 0)).Nonempty := by
  have zero : (0:ℝ) ∈ U := ⟨by norm_num,by norm_num⟩
  obtain ⟨s,_,hz⟩ := h.trapped hJ 0 0 zero zero
  let z : Aug := (J,tilt 20 (s,0,0))
  have tail (i : ℕ) : visit (6+i) z ∈ patch 0 := by
    have p := (h.trapped_time hz (6+i)).1
    rw [show waiting (6+i) = 0 by unfold waiting; split <;> omega] at p
    exact p
  let W : Set (ℤ → State) := {x | ∀ k, x k ∈ patch 0}
  have cw : IsCompact W := isCompact_pi_infinite (s := fun _ : ℤ => patch 0)
    (fun _ => patch_compact 0)
  let C : ℤ → Set (ℤ → State) := fun k => HH.edgeSet (nextAt J) (patch 0) k
  have cc : ∀ k, IsClosed (C k) := HH.edgeClosed (patch_compact _)
    (Joint.next_cont zero_valid (hJ.trans h.small) (h.zero_strip hJ))
  have localMatch : ∀ u : Finset ℤ, (W ∩ ⋂ k ∈ u, C k).Nonempty := by
    intro u
    let n := u.sup Int.natAbs
    let x : ℤ → State := fun k => visit (6 + (k+n).toNat) z
    refine ⟨x,fun _ => tail _,mem_iInter₂.mpr ?_⟩
    intro k hk
    have le : k.natAbs ≤ n := Finset.le_sup (f := Int.natAbs) hk
    change x k ∈ patch 0 ∧ nextAt J (x k) = x (k+1)
    refine ⟨tail _,?_⟩
    have eq : 6 + (k+1+n).toNat = (6 + (k+n).toNat).succ := by omega
    dsimp only [x]
    rw [eq,visit]
  obtain ⟨x,_,hx⟩ := cw.inter_iInter_nonempty C cc localMatch
  exact ⟨x,hx⟩

theorem Nearby.loopCore (h : Nearby δ) (hJ : |J-J0| ≤ δ) : LoopCore J := by
  obtain ⟨x,hx⟩ := h.two_sided hJ
  have strip := h.zero_strip hJ
  have wide : Wide J := hJ.trans h.small
  have sub : kernelAt J ⊆ patch 0 := HH.coreSub _
  have st (y) (hy : y ∈ kernelAt J) := Joint.starts zero_valid wide strip (sub hy)
  have cont := Joint.next_cont zero_valid wide strip
  have compact : IsCompact (kernelAt J) := HH.coreCompact (patch_compact _) cont
  have inv : nextAt J '' kernelAt J = kernelAt J := HH.coreInvariant _ _
  have inj : InjOn (nextAt J) (kernelAt J) :=
    fun _ hy _ hz => Joint.injective (st _ hy) (st _ hz)
  let : CompactSpace (kernelAt J) := isCompact_iff_compactSpace.mp compact
  have bij : BijOn (nextAt J) (kernelAt J) (kernelAt J) :=
    ⟨mapsTo_iff_image_subset.mpr inv.subset,inj,inv.symm.subset⟩
  have c := (cont.mono sub).mapsToRestrict bij.1
  let f := (Equiv.ofBijective _ bij.bijective).toHomeomorphOfContinuousClosed c c.isClosedMap
  refine ⟨⟨x 0,x,hx,rfl⟩,sub,compact,inv,⟨f,fun _ => rfl⟩,
    Joint.continuous_elapsed.comp (continuous_const.prodMk continuous_id).continuousOn st,?_⟩
  intro y hy
  refine ⟨st y hy,?_⟩
  obtain ⟨q,hq,rfl⟩ := sub hy
  obtain ⟨_,t,hit,err,_⟩ := strip q hq
  rw [waitAt,Joint.duration hit]
  exact ⟨hit,err,(Joint.returned hit).symm⟩

end HH10

#print axioms HH10.Nearby.trapped
#print axioms HH10.Nearby.trapped_compact
#print axioms HH10.trapped_disjoint
#print axioms HH10.Nearby.trapped_time
#print axioms HH10.Nearby.two_sided
#print axioms HH10.Nearby.loopCore

````

### `formal/MeshTen.lean`

````lean
<!-- R10 formal/MeshTen.lean 4187 9deb7b184f514a9b6082f45ce0782865699894773cefa21b686ae60c9df79fae -->
import Returns

/-!
# From changes of sign on a small cell to a common approximate zero
A zero on a face receives the label prescribed for that face. This
permits weak signs in the three-dimensional intermediate value theorem.
-/
noncomputable section
namespace HH10.Mesh
open HHSection

def axis (n i : ℕ) : ℝ := 2*i/(n:ℝ) - 1
def pt (n i j k : ℕ) : Y := (axis n i,axis n j,axis n k)

variable {n i j k : ℕ} {ε δ : ℝ}

theorem bot (n : ℕ) : axis n 0 = -1 := by simp [axis]

theorem top (hn : 0 < n) : axis n n = 1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold axis
  field_simp
  ring

theorem inside (hn : 0 < n) (hi : i ≤ n) : axis n i ∈ U := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
  have a : 0 ≤ 2*(i:ℝ)/n := by positivity
  have b : 2*(i:ℝ)/n ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  unfold axis
  exact ⟨by linarith,by linarith⟩

theorem close (hn : 0 < n) (fine : 2/(n:ℝ) < δ) (i a : ℕ) (ha : a ≤ 1) :
    dist (axis n i) (axis n (i+a)) < δ := by
  rw [Real.dist_eq,abs_sub_comm,show axis n (i+a) - axis n i = 2*(a:ℝ)/n by
    simp only [axis,Nat.cast_add]; ring,abs_of_nonneg (by positivity)]
  have ha' : (a:ℝ) ≤ 1 := by exact_mod_cast ha
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) (by positivity)) fine

def label (n t : ℕ) (x : ℝ) : ℤ := if t = 0 then 0 else if t = n ∨ 0 < x then 1 else 0

theorem signs {n : ℕ} {t : ℕ} {x : ℝ}
    (l : t = 0 → x ≤ 0) (r : t = n → 0 ≤ x) :
    (label n t x = 0 ∧ x ≤ 0) ∨ (label n t x = 1 ∧ 0 ≤ x) := by
  by_cases h : t = 0
  · exact Or.inl ⟨by simp [label,h],l h⟩
  by_cases u : t = n ∨ 0 < x
  · exact Or.inr ⟨by simp [label,h,u],u.elim r le_of_lt⟩
  exact Or.inl ⟨by simp [label,h,u],le_of_not_gt (fun y => u (.inr y))⟩

def ChangesAt (A : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) : Prop :=
  ∃ a ≤ 1, ∃ b ≤ 1, ∃ c ≤ 1, A (i+a) (j+b) (k+c) ≠ A i j k

theorem approx (hn : 0 < n) (hi : i < n) (hj : j < n) (hk : k < n)
    (fine : 2/(n:ℝ) < δ) (F : Y → ℝ) (A : ℕ → ℕ → ℕ → ℤ)
    (osc : ∀ x ∈ cube, ∀ y ∈ cube, dist x y < δ → dist (F x) (F y) < ε)
    (sg : ∀ a b c, pt n a b c ∈ cube →
      (A a b c = 0 ∧ F (pt n a b c) ≤ 0) ∨ (A a b c = 1 ∧ 0 ≤ F (pt n a b c)))
    (d : ChangesAt A i j k) : |F (pt n i j k)| < ε := by
  obtain ⟨a,ha,b,hb,c,hc,diff⟩ := d
  have p : pt n i j k ∈ cube :=
    ⟨inside hn hi.le,inside hn hj.le,inside hn hk.le⟩
  have q : pt n (i+a) (j+b) (k+c) ∈ cube :=
    ⟨inside hn (by omega),inside hn (by omega),inside hn (by omega)⟩
  have s := osc _ p _ q (by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_lt (close hn fine i a ha) (max_lt (close hn fine j b hb) (close hn fine k c hc)))
  rw [Real.dist_eq,abs_lt] at s
  apply abs_lt.mpr
  rcases sg i j k p with ⟨l,hl⟩|⟨l,hl⟩ <;>
    rcases sg _ _ _ q with ⟨r,hr⟩|⟨r,hr⟩
  · exact (diff (r.trans l.symm)).elim
  · constructor <;> linarith only [s,hl,hr]
  · constructor <;> linarith only [s,hl,hr]
  · exact (diff (r.trans l.symm)).elim

theorem compact : IsCompact cube :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem zero (F G H : Y → ℝ) (f : ContinuousOn F cube) (g : ContinuousOn G cube)
    (h : ContinuousOn H cube)
    (near : ∀ ε : ℝ, 0 < ε → ∃ q ∈ cube, |F q| < ε ∧ |G q| < ε ∧ |H q| < ε) :
    ∃ q ∈ cube, F q = 0 ∧ G q = 0 ∧ H q = 0 := by
  have nonempty : cube.Nonempty := ⟨(0,0,0),by norm_num [cube,U]⟩
  have cont : ContinuousOn (fun x => |F x|+|G x|+|H x|) cube :=
    (f.abs.add g.abs).add h.abs
  obtain ⟨x,hx,m⟩ := compact.exists_isMinOn nonempty cont
  have a := abs_nonneg (F x)
  have b := abs_nonneg (G x)
  have c := abs_nonneg (H x)
  have u : |F x| + |G x| + |H x| ≤ 0 := by
    by_contra! bad
    obtain ⟨y,hy,p,q,r⟩ := near ((|F x|+|G x|+|H x|)/3) (by linarith)
    have w : |F x|+|G x|+|H x| ≤ |F y|+|G y|+|H y| := m hy
    linarith
  exact ⟨x,hx,abs_eq_zero.mp (by linarith),abs_eq_zero.mp (by linarith),
    abs_eq_zero.mp (by linarith)⟩

end HH10.Mesh

````

### `formal/MirandaTen.lean`

````lean
<!-- R10 formal/MirandaTen.lean 2325 7b7ed630816ff636b9723ed2ec48301671bdb796617c4d8913d9b8d347fc3079 -->
import CubeTen
import MeshTen
import PeriodicTen

/-! # The three-dimensional intermediate value theorem from a grid lemma -/
noncomputable section
namespace HH10
open HHSection Mesh

theorem miranda : Miranda := by
  intro F G H f g h x0 x1 y0 y1 z0 z1
  apply Mesh.zero F G H f g h
  intro ε he
  obtain ⟨a,ha,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (Mesh.compact.uniformContinuousOn_of_continuous f) ε he
  obtain ⟨b,hb,hg⟩ := Metric.uniformContinuousOn_iff.mp
    (Mesh.compact.uniformContinuousOn_of_continuous g) ε he
  obtain ⟨c,hc,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (Mesh.compact.uniformContinuousOn_of_continuous h) ε he
  let δ := min a (min b c)
  have hp : 0 < δ := lt_min ha (lt_min hb hc)
  obtain ⟨n,hn⟩ := exists_nat_gt (2/δ)
  have np : (0:ℝ) < n := lt_trans (by positivity) hn
  have pos : 0 < n := by exact_mod_cast np
  have bounds : 2/(n:ℝ) < a ∧ 2/(n:ℝ) < b ∧ 2/(n:ℝ) < c := by
    have e : 2/(n:ℝ) < δ := (div_lt_iff₀ np).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp hn)
    exact ⟨(lt_min_iff.mp e).1,lt_min_iff.mp (lt_min_iff.mp e).2⟩
  let A := fun i j k => Mesh.label n i (F (pt n i j k))
  let B := fun i j k => Mesh.label n j (G (pt n i j k))
  let C := fun i j k => Mesh.label n k (H (pt n i j k))
  obtain ⟨i,hi,j,hj,k,hk,d,e,r⟩ := discrete_miranda A B C n pos
    (by simp [A,Mesh.label]) (by simp [A,Mesh.label,pos.ne'])
    (by simp [B,Mesh.label]) (by simp [B,Mesh.label,pos.ne'])
    (by simp [C,Mesh.label]) (by simp [C,Mesh.label,pos.ne'])
  refine ⟨pt n i j k,⟨inside pos hi.le,inside pos hj.le,inside pos hk.le⟩,
    Mesh.approx pos hi hj hk bounds.1 F A hf ?_ d,
    Mesh.approx pos hi hj hk bounds.2.1 G B hg ?_ e,
    Mesh.approx pos hi hj hk bounds.2.2 H C hh ?_ r⟩
  · intro u v w q
    exact Mesh.signs (fun p => x0 _ q (show axis n u = -1 by rw [p,Mesh.bot]))
      (fun p => x1 _ q (show axis n u = 1 by rw [p,Mesh.top pos]))
  · intro u v w q
    exact Mesh.signs (fun p => y0 _ q (show axis n v = -1 by rw [p,Mesh.bot]))
      (fun p => y1 _ q (show axis n v = 1 by rw [p,Mesh.top pos]))
  · intro u v w q
    exact Mesh.signs (fun p => z0 _ q (show axis n w = -1 by rw [p,Mesh.bot]))
      (fun p => z1 _ q (show axis n w = 1 by rw [p,Mesh.top pos]))

end HH10
#print axioms HH10.miranda

````

### `formal/OrbitTen.lean`

````lean
<!-- R10 formal/OrbitTen.lean 4555 581c047f3947f84edd60d0714b3c2f53302bda831f4dd6995a62a5cb18cf3300 -->
import PeriodicTen
import Mathlib.Algebra.Ring.Periodic

/-!
# Extending the return orbit to every real time

The physical flow laws are forward laws. To solve the physical ODE also
at negative times, translate the argument by enough full periods to
land strictly after time zero. A single translation works locally, even
at multiples of the period. This avoids a derivative claim at a seam.
-/
noncomputable section
namespace HH10
open HHHit HH26 HH8 HH9 Set Filter Topology

/-- An entire, regular periodic solution. The period is minimal at
every phase. Restarting the physical forward flow works at every phase. -/
def WholeOrbit (J : ℝ) : Prop :=
  ∃ (p : ℝ) (y : ℝ → State),
    15850307649/10^9 < p ∧ p < 15850307660/10^9 ∧
    y 0 ∈ kernelAt J ∧ y 0 ∈ patch 0 ∧ FirstAt J (y 0) p ∧ |p - T 0| < eta ∧
    Function.Periodic y p ∧
    (∀ s, Safe (y s) ∧ field J (y s) ≠ 0 ∧ HasDerivAt y (field J (y s)) s) ∧
    (∀ s u, 0 ≤ u → flow J (y s,u) = y (s+u)) ∧
    (∀ s u, 0 < u → u < p → y (s+u) ≠ y s)

variable {δ J : ℝ}

private theorem extension {p : ℝ} {x : State} (hp : 0 < p)
    (per : ∀ u, 0 ≤ u → flow J (x,u+p) = flow J (x,u)) :
    ∃ y : ℝ → State, ∀ (s : ℝ) (n : ℕ), 0 ≤ s + n * p → y s = flow J (x,s+n*p) := by
  have multi (u : ℝ) (hu : 0 ≤ u) (n : ℕ) : flow J (x,u+n*p) = flow J (x,u) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have l : 0 ≤ u + n * p := add_nonneg hu (mul_nonneg (Nat.cast_nonneg _) hp.le)
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,per _ l,ih]
  have forward (s : ℝ) : ∃ n : ℕ, 0 < s + n * p := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-s / p)
    exact ⟨n,by linarith only [(div_lt_iff₀ hp).mp hn]⟩
  choose N pos using forward
  refine ⟨fun s => flow J (x,s+N s*p),?_⟩
  intro s n hn
  dsimp only
  rw [← multi _ (pos s).le n,← multi _ hn (N s)]
  rw [add_right_comm s]

theorem PeriodicOrbit.whole (o : PeriodicOrbit J) (wide : Wide J) : WholeOrbit J := by
  obtain ⟨x,kx,hx,_,p,first,err,lo,hi,_,early,per,deriv⟩ := o
  have safe := (launch (by unfold Valid; omega : Valid 0) (patch_sub (by unfold Valid; omega : Valid 0) hx)).1
  have comp := flow_complete wide
  obtain ⟨y,shift⟩ := extension first.pos per
  have init : y 0 = x := by
    simpa only [Nat.cast_zero,zero_mul,zero_add,comp.start] using (shift 0 0 (by simp))
  have forward (s : ℝ) : ∃ n : ℕ, 0 < s + n * p := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-s / p)
    exact ⟨n,by linarith only [(div_lt_iff₀ first.pos).mp hn]⟩
  have safeAt (s : ℝ) : Safe (y s) := by
    obtain ⟨n,hn⟩ := forward s
    rw [shift _ _ hn.le]
    exact comp.safe x safe _ hn.le
  have physical (s u : ℝ) (hu : 0 ≤ u) : flow J (y s,u) = y (s+u) := by
    obtain ⟨n,hn⟩ := forward s
    have npos : 0 ≤ s+u+n*p := by linarith only [hn,hu]
    rw [shift _ _ hn.le,shift _ _ npos,← comp.add safe hn.le hu,add_right_comm s]
  have periodic : Function.Periodic y p := by
    intro s
    obtain ⟨n,hn⟩ := forward s
    have npos : 0 ≤ s+p+n*p := by linarith only [hn,first.pos]
    rw [shift _ _ npos,shift _ _ hn.le,add_right_comm s,per _ hn.le]
  have minimal (s u : ℝ) (pos : 0 < u) (lt : u < p) : y (s+u) ≠ y s := by
    intro eq
    obtain ⟨n,hn⟩ := forward s
    have npos : 0 ≤ s+u+n*p := by linarith only [hn,pos]
    rw [shift _ _ npos,shift _ _ hn.le,add_comm s u,add_assoc,comp.add safe pos.le hn.le] at eq
    exact early u pos lt (comp.injOn hn.le (comp.safe x safe _ pos.le) safe eq)
  have regular (s : ℝ) : field J (y s) ≠ 0 := by
    intro eq
    have h := half_pos first.pos
    apply minimal s _ h (half_lt_self first.pos)
    rw [← physical s _ h.le]
    apply comp.agree (safeAt s) (f := fun _ => y s) rfl h.le
    intro u _
    rw [eq]
    exact hasDerivAt_const _ _
  refine ⟨p,y,lo,hi,by rwa [init],by rwa [init],by rwa [init],err,periodic,?_,physical,minimal⟩
  intro s
  obtain ⟨n,hn⟩ := forward s
  refine ⟨safeAt s,regular s,?_⟩
  rw [shift s n hn.le]
  apply ((deriv _ hn.le).comp_add_const s (n*p)).congr_of_eventuallyEq
  have near : ∀ᶠ u : ℝ in 𝓝 s, 0 < u + n*p :=
    (continuous_id'.add continuous_const).continuousAt.eventually (lt_mem_nhds hn)
  exact near.mono fun u hu => shift u n hu.le

theorem Nearby.whole (h : Nearby δ) (mir : Miranda) (hJ : |J-J0| ≤ δ) : WholeOrbit J :=
  (h.periodic mir hJ).whole (hJ.trans h.small)

end HH10

#print axioms HH10.PeriodicOrbit.whole
#print axioms HH10.Nearby.whole

````

### `formal/PeriodicTen.lean`

````lean
<!-- R10 formal/PeriodicTen.lean 6258 e6ed6f87bb6cda9a4ebc83aed19184c2d4d71bfa91d762631a91f253acf2d097 -->
import LoopTen

/-!
# From the self-crossing to a periodic orbit via Poincaré–Miranda

Match all three section coordinates. Compare the first component in
the output chart with the expanded launch coordinate. The two other
components are compared in the opposite order. The strict inequalities
on the six faces force any matching point into the open launch cube.
-/
noncomputable section
namespace HH10
open HHHit HH26 HHSection HH8 HH9 Set

def Miranda : Prop :=
  ∀ F G H : Y → ℝ, ContinuousOn F cube → ContinuousOn G cube → ContinuousOn H cube →
    (∀ q ∈ cube, q.1 = -1 → F q ≤ 0) → (∀ q ∈ cube, q.1 = 1 → 0 ≤ F q) →
    (∀ q ∈ cube, q.2.1 = -1 → G q ≤ 0) → (∀ q ∈ cube, q.2.1 = 1 → 0 ≤ G q) →
    (∀ q ∈ cube, q.2.2 = -1 → H q ≤ 0) → (∀ q ∈ cube, q.2.2 = 1 → 0 ≤ H q) →
    ∃ q ∈ cube, F q = 0 ∧ G q = 0 ∧ H q = 0

def PeriodicOrbit (J : ℝ) : Prop :=
  ∃ x ∈ kernelAt J, x ∈ patch 0 ∧ nextAt J x = x ∧
    ∃ t : ℝ, FirstAt J x t ∧ |t - T 0| < eta ∧
      15850307649/10^9 < t ∧ t < 15850307660/10^9 ∧
      flow J (x,t) = x ∧ (∀ u, 0 < u → u < t → flow J (x,u) ≠ x) ∧
      (∀ u, 0 ≤ u → flow J (x,u+t) = flow J (x,u)) ∧
      (∀ u, 0 ≤ u → HasDerivAt (fun s => flow J (x,s)) (field J (flow J (x,u))) u)

variable {δ J : ℝ}

private theorem valid_zero : Valid 0 := by unfold Valid; omega

private theorem launch_coord {q : Y} (hq : q ∈ cube) : (expand 0 q).1 ∈ U := by
  obtain ⟨p,hp,e⟩ := patch_sub valid_zero (show tilt 0 q ∈ patch 0 from ⟨q,hq,rfl⟩)
  have eq : p = expand 0 q := point_inj 0 e
  rw [← eq]
  exact hp.1

/-- A solution in the open tilted launch cube, including at nearby currents. -/
theorem fixed_in_strip (wide : Wide J) (strip : StripAt J 0 0) (mir : Miranda) :
    ∃ q ∈ cube, |q.1| < 1 ∧ |q.2.1| < 1 ∧ |q.2.2| < 1 ∧
      nextAt J (tilt 0 q) = tilt 0 q := by
  let P : Y → Y := fun q => HH26.inv 0 (nextAt J (tilt 0 q))
  let F : Y → ℝ := fun q => (P q).1 - (expand 0 q).1
  let G : Y → ℝ := fun q => q.2.1 - (P q).2.1
  let H : Y → ℝ := fun q => q.2.2 - (P q).2.2
  have cp : ContinuousOn P cube := (inv_cont 0).comp_continuousOn
    ((Joint.next_cont valid_zero wide strip).comp
      (tilt_cont 0).continuousOn (fun q hq => ⟨q,hq,rfl⟩))
  have ce : Continuous (expand 0) := by unfold expand; fun_prop
  have cf : ContinuousOn F cube := cp.fst.sub ce.fst.continuousOn
  have cg : ContinuousOn G cube := continuous_snd.fst.continuousOn.sub cp.snd.fst
  have ch : ContinuousOn H cube := continuous_snd.snd.continuousOn.sub cp.snd.snd
  have bounds (q : Y) (hq : q ∈ cube) :
      (nextAt J (tilt 0 q)).1 = 9/2 ∧ |(P q).1 - 3/2*q.1| < 1/2 ∧
      |(P q).2.1| < 1 ∧ |(P q).2.2| < 1 := by
    have b := Joint.output valid_zero strip (show tilt 0 q ∈ patch 0 from ⟨q,hq,rfl⟩)
    rw [read_tilt valid_zero] at b
    exact b
  have left (q : Y) (hq : q ∈ cube) (eq : q.1 = -1) : F q < 0 := by
    unfold F
    linarith only [eq,(abs_lt.mp (bounds q hq).2.1).2,(launch_coord hq).1]
  have right (q : Y) (hq : q ∈ cube) (eq : q.1 = 1) : 0 < F q := by
    unfold F
    linarith only [eq,(abs_lt.mp (bounds q hq).2.1).1,(launch_coord hq).2]
  have match_point : ∃ q ∈ cube, F q = 0 ∧ G q = 0 ∧ H q = 0 := by
    refine mir F G H cf cg ch (fun q hq eq => (left q hq eq).le)
      (fun q hq eq => (right q hq eq).le) ?_ ?_ ?_ ?_
    · intro q hq eq
      unfold G
      linarith only [eq,(abs_lt.mp (bounds q hq).2.2.1).1]
    · intro q hq eq
      unfold G
      linarith only [eq,(abs_lt.mp (bounds q hq).2.2.1).2]
    · intro q hq eq
      unfold H
      linarith only [eq,(abs_lt.mp (bounds q hq).2.2.2).1]
    · intro q hq eq
      unfold H
      linarith only [eq,(abs_lt.mp (bounds q hq).2.2.2).2]
  obtain ⟨q,hq,a,b,c⟩ := match_point
  obtain ⟨volts,_,y,z⟩ := bounds q hq
  have x : |q.1| < 1 := by
    refine abs_lt.mpr ⟨lt_of_le_of_ne hq.1.1 ?_,lt_of_le_of_ne hq.1.2 ?_⟩
    · exact fun eq => (left q hq eq.symm).ne a
    · exact fun eq => (right q hq eq).ne a.symm
  have by' : q.2.1 = (P q).2.1 := sub_eq_zero.mp b
  have cz : q.2.2 = (P q).2.2 := sub_eq_zero.mp c
  have eq : P q = expand 0 q :=
    Prod.ext (sub_eq_zero.mp a) (Prod.ext by'.symm cz.symm)
  refine ⟨q,hq,x,by rwa [by'],by rwa [cz],?_⟩
  exact (point_inv 0 volts).symm.trans (congrArg (point 0) eq)

private theorem period_bounds {t : ℝ} (h : |t - T 0| < eta) :
    15850307649/10^9 < t ∧ t < 15850307660/10^9 := by
  have centerTime : 15850307654/10^9 < T 0 ∧ T 0 < 15850307655/10^9 := by
    rw [show T 0 = val (grid 15850307654632102090508994) by rfl]
    norm_num [val,grid,HH26.S]
  obtain ⟨a,b⟩ := abs_lt.mp h
  constructor <;> linarith only [a,b,centerTime.1,centerTime.2,eta_pos.2]

/-- The first upward return gives the least positive period. -/
theorem periodic_in_strip (wide : Wide J) (strip : StripAt J 0 0) (mir : Miranda) : PeriodicOrbit J := by
  obtain ⟨q,hq,_,_,_,fixed⟩ := fixed_in_strip wide strip mir
  let x := tilt 0 q
  have hx : x ∈ patch 0 := ⟨q,hq,rfl⟩
  have core : x ∈ kernelAt J := ⟨fun _ => x,mem_iInter.mpr fun _ => ⟨hx,fixed⟩,rfl⟩
  have st := Joint.starts valid_zero wide strip hx
  have data : FirstAt J x (waitAt J x) ∧ |waitAt J x - T 0| < eta ∧
      flow J (x,waitAt J x) = nextAt J x := by
    obtain ⟨_,t,hit,err,_⟩ := strip q hq
    unfold x waitAt
    rw [Joint.duration hit]
    exact ⟨hit,err,(Joint.returned hit).symm⟩
  obtain ⟨hit,err,endpt⟩ := data
  have back : flow J (x,waitAt J x) = x := endpt.trans fixed
  obtain ⟨lo,hi⟩ := period_bounds err
  have complete := flow_complete st.1
  refine ⟨x,core,hx,fixed,waitAt J x,hit,err,lo,hi,back,?_,?_,complete.solves x st.2.1⟩
  · intro u low high eq
    have down := hit.earlier u low high (by rw [eq,st.2.2.1])
    rw [eq] at down
    exact st.2.2.2.1.not_ge down.le
  · intro u hu
    rw [add_comm,complete.add st.2.1 hit.pos.le hu,back]

theorem Nearby.periodic (h : Nearby δ) (mir : Miranda) (hJ : |J-J0| ≤ δ) : PeriodicOrbit J :=
  periodic_in_strip (hJ.trans h.small) (h.zero_strip hJ) mir

end HH10

#print axioms HH10.fixed_in_strip
#print axioms HH10.Nearby.periodic

````

### `formal/RouteTen.lean`

````lean
<!-- R10 formal/RouteTen.lean 5163 e6999b8b37771c5baccb4194ae0023531760c402f1617b16cd30e28f9f659136 -->
import GraphBaseTen
import GapTen

/-!
# One current interval for all finite delays

The witnesses at the common current interval are physical trajectories.
Launching from 20, follow 21 through 25 to 0, wait there d more returns,
then leave through 1, 2, 3. The witnesses for different d are separated
at the earlier terminal visit. No bound on d enters the radius.
-/
noncomputable section
namespace HH10
open HHHit HH26 HHSection HH8 HH9 Set Filter Topology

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

variable {δ : ℝ} {d e : ℕ} {z w : Aug}

theorem Nearby.long (h : Nearby δ) (d : ℕ) :
    History (delayed d) (9+d) δ := by
  refine history ⟨delayed_valid d,h.small,?_⟩
  intro k hk J hJ
  obtain ⟨ed,src⟩ := delayed_edge d k hk
  exact h.all J hJ _ _ ed (by unfold Uncovered; omega)

theorem Nearby.short (h : Nearby δ) : History HH9.itinerary 3 δ := by
  refine history ⟨?_,h.small,?_⟩
  · intro k hk
    unfold Valid HH9.itinerary
    omega
  · intro k hk J hJ
    apply h.all J hJ <;> unfold HH9.itinerary
    · unfold HH.Edge
      omega
    · unfold Uncovered
      omega

def exits (δ : ℝ) (d : ℕ) := stays (delayed d) (9+d) δ

theorem last_index (d : ℕ) : delayed d (9+d) = 3 := by
  unfold delayed
  split_ifs <;> omega

/-- On every input line one may prescribe the exit level, at any delay. -/
theorem Nearby.line (h : Nearby δ) (d : ℕ) (J : ℝ) (hJ : |J-J0| ≤ δ)
    (b c r : ℝ) (hb : b ∈ U) (hc : c ∈ U) (hr : r ∈ U) :
    ∃ s ∈ U, (J,tilt 20 (s,b,c)) ∈ exits δ d ∧
      ν 3 (visit (9+d) (J,tilt 20 (s,b,c))) = r := by
  obtain ⟨s,hs,live,out⟩ := (h.long d).lines J hJ b hb c hc r hr
  rw [last_index] at out
  exact ⟨s,hs,live,out⟩

theorem separated (lt : d < e) (hz : z ∈ exits δ d) (hw : w ∈ exits δ e) :
    1/10^12 < (visit (9+d) w).2.2.2 - (visit (9+d) z).2.2.2 := by
  have a := hz.2 (9+d) le_rfl
  rw [last_index] at a
  have b := hw.2 (9+d) (by omega)
  have hi : 0 ≤ delayed e (9+d) ∧ delayed e (9+d) ≤ 2 := by
    unfold delayed
    split_ifs <;> omega
  exact gap hi b a

theorem disjoint_exits (δ : ℝ) (lt : d < e) : Disjoint (exits δ d) (exits δ e) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have sep := separated lt hx hy
  rw [sub_self] at sep
  norm_num at sep

set_option maxHeartbeats 1000000 in
/-- Milliseconds for the nine successive upward returns without extra loops. -/
theorem Nearby.elapsed_nine (h : Nearby δ) (hz : z ∈ exits δ 0) :
    142652769029/10^9 < totalTime 9 z ∧ totalTime 9 z < 142652769120/10^9 := by
  have bound : |totalTime 9 z - nominal (delayed 0) 9| < ((9:ℕ):ℝ) * eta :=
    (h.long 0).estimate 9 le_rfl (by decide) z hz
  have lower : 142652769029/10^9 < nominal (delayed 0) 9 - (9:ℕ) * eta ∧
      nominal (delayed 0) 9 + (9:ℕ) * eta < 142652769120/10^9 := by
    rw [show nominal (delayed 0) 9 = 0 + val (grid 15850307775895603729526823) +
        val (grid 15850307688994920293064986) + val (grid 15850307664330742862485366) +
        val (grid 15850307657330549000265897) + val (grid 15850307655343762682191213) +
        val (grid 15850307654780229601113322) + val (grid 15850307654632102090508994) +
        val (grid 15850307654980828392578626) + val (grid 15850307668004433246213228) by rfl]
    norm_num [val,grid,eta,B,HH26.S]
  obtain ⟨l,r⟩ := abs_lt.mp bound
  refine ⟨lower.1.trans ?_,lt_trans ?_ lower.2⟩
  · rw [sub_eq_add_neg,add_comm]
    exact lt_sub_iff_add_lt.mp l
  · rw [add_comm]
    exact sub_lt_iff_lt_add.mp r

end HH10

#print axioms HH10.interval
#print axioms HH10.Nearby.long
#print axioms HH10.Nearby.short
#print axioms HH10.Nearby.line
#print axioms HH10.disjoint_exits
#print axioms HH10.Nearby.elapsed_nine

````

### `formal/StressTen.lean`

````lean
<!-- R10 formal/StressTen.lean 2116 78b74b904277cb565dd53b70cbd8f3bcb62d6162b6da8a9dcc8dd2c0b4f1b0d2 -->
import RowsTen0

/-!
# Negative controls on the common flight

Source 0 needs the signed correction Vh to the nominal reference voltage.
Its raw offset alone exceeds the voltage budget by a factor of eight.

Keeping that correction but replacing target 1 by target 2 spoils the
first signed projection. The inequalities concern certificate costs.
They do not rule out a crossing obtained by a different argument.
-/
noncomputable section
namespace HH10.S0
open HH8 HH26 HH26.Gram HH9 HH9.Shared HHLink
open scoped Matrix

theorem raw_offset : 8 * (49/10^10) < |Δ 0| := by
  norm_num [Δ, posN, Pi.sub_apply, pack, center, abs_of_pos, abs_of_neg]

/-- Reuse the same four position samples and change only the subtracted center. -/
def wrongOffset : RV := (fun k => (posN k : ℝ)/10^20) - pack (center 2)

private theorem cons2 {α : Type} {m : ℕ} (x : α) (v : Fin (m+2) → α) :
    Matrix.vecCons x v 2 = v 1 := rfl
private theorem cons3 {α : Type} {m : ℕ} (x : α) (v : Fin (m+3) → α) :
    Matrix.vecCons x v 3 = v 2 := rfl

set_option maxHeartbeats 8000000 in
theorem wrong_target :
    5/4 < cost w h L wrongOffset (Signed.Hrow v 0) 0 := by
  have c0 : (0 : Fin 3).castSucc = 0 := rfl
  simp only [cost, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    Matrix.vecMul, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    liftV, mat, vec, Matrix.of_apply]
  norm_num [Signed.Hrow, Signed.extended, allowance, vtol, v, HH9.speed, speedN, h, L,
    wrongOffset, posN, Pi.sub_apply, pack, center, show (2 : ℤ).toNat = 2 from rfl,
    trial, grid, w, c0, HH8.S, HH8.A, cons2, cons3, params, determinant, HH26.cross,
    HH26.dot, M, N, H, HH26.row, val, HH26.S, B, aim, Pi.single_apply,
    show (2 : Fin 3) ≠ 0 by decide, abs_of_pos, abs_of_neg]

theorem target_test :
    cost w h L Δ (Signed.Hrow v 0) 0 < limit 0 ∧
    limit 0 < cost w h L wrongOffset (Signed.Hrow v 0) 0 :=
  ⟨(caps 0).trans_le (ok 0), lt_trans (by norm_num [limit]) wrong_target⟩

end HH10.S0
#print axioms HH10.S0.raw_offset
#print axioms HH10.S0.wrong_target
#print axioms HH10.S0.target_test

````

### `formal/TimingAllTen.lean`

````lean
<!-- R10 formal/TimingAllTen.lean 948 f53e3a0b8a0bae69932df9a27e64eb1754f3beba8271d7345809d4b2653fa18c -->
import TimingRouteTen
import TimingTen20
import TimingTen21
import TimingTen22
import TimingTen23
import TimingTen24
import TimingTen25
import TimingTen0
import TimingTen1
import TimingTen2

/-! Uniform timing for all nine launches and all repetitions of the self-loop. -/
namespace HH10
open HH26

theorem clockBand : ClockBand := by
  intro i valid src
  unfold Valid at valid
  rcases (show i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨
      i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact elapsed_of_result S20.precise
  · exact elapsed_of_result S21.precise
  · exact elapsed_of_result S22.precise
  · exact elapsed_of_result S23.precise
  · exact elapsed_of_result S24.precise
  · exact elapsed_of_result S25.precise
  · exact elapsed_of_result S0.precise
  · exact elapsed_of_result S1.precise
  · exact elapsed_of_result S2.precise

end HH10
#print axioms HH10.clockBand

````

### `formal/TimingOrbitTen.lean`

````lean
<!-- R10 formal/TimingOrbitTen.lean 1023 623e41c4d80779431110ae98f2d933fdb1c89baf7d4398a4f164434cd8186edc -->
import OrbitTen
import TimingRouteTen

/-! Applying the launch clock to a complete orbit at the distinguished current. -/
noncomputable section
namespace HH10
open HHHit HH26 HH8 HH9

def RefinedOrbit : Prop :=
  ∃ (p : ℝ) (y : ℝ → State),
    15850307652787/10^12 < p ∧ p < 15850307656478/10^12 ∧
    y 0 ∈ kernelAt J0 ∧ y 0 ∈ patch 0 ∧ FirstAt J0 (y 0) p ∧ |p - T 0| < 1845/10^12 ∧
    Function.Periodic y p ∧
    (∀ s, Safe (y s) ∧ field J0 (y s) ≠ 0 ∧ HasDerivAt y (field J0 (y s)) s) ∧
    (∀ s u, 0 ≤ u → flow J0 (y s,u) = y (s+u)) ∧
    (∀ s u, 0 < u → u < p → y (s+u) ≠ y s)

theorem WholeOrbit.refined (h : WholeOrbit J0) (c : ClockBand) : RefinedOrbit := by
  obtain ⟨p,y,_,_,kx,hx,first,_,rest⟩ := h
  have endpoints := c.zero_time hx
  have close := c 0 (by norm_num [Valid]) (by norm_num) _ hx
  rw [Joint.duration first] at endpoints close
  exact ⟨p,y,endpoints.1,endpoints.2,kx,hx,first,close,rest⟩

end HH10
#print axioms HH10.WholeOrbit.refined

````

### `formal/TimingRouteTen.lean`

````lean
<!-- R10 formal/TimingRouteTen.lean 3682 fece5de2796b7bcf0b7a7661dc11b7e12ac417a644878cd4ec7984f30dfcd437 -->
import RouteTen
import Finish9

/-!
# Accumulated timing along the route from 20

At the distinguished current, the error bound applies to every prefix
of every delayed passage, including all extra visits to patch 0.
Times in theorem statements are in milliseconds.
-/
noncomputable section
namespace HH10
open HH8 HH9 HH26 HHHit

def ClockBand : Prop :=
  ∀ i, Valid i → (i ≤ 2 ∨ 20 ≤ i) →
    ∀ x ∈ patch i, |elapsed (J0,x) - T i| < 1845/10^12

theorem elapsed_of_result {i j : ℤ} {b : HH26.Gram.V3} (f : Result i j b 1845)
    (x : State) (hx : x ∈ patch i) :
    |elapsed (J0,x) - T i| < 1845/10^12 := by
  have hit := Single.timing f.edge hx
  have e : FirstAt J0 x (HH26.clock x) := ⟨hit.pos, hit.hit, hit.up, hit.earlier⟩
  rw [Joint.duration e]
  exact (f.timing x hx).trans_eq (by norm_num)

variable {x : State} {δ : ℝ} {k d : ℕ}

theorem ClockBand.prefix_time (h : ClockBand) (hz : (J0,x) ∈ exits δ d)
    (l : k ≤ 9+d) (hk : 0 < k) :
    |totalTime k (J0,x) - nominal (delayed d) k| < k * (1845/10^12) := by
  have step (j : ℕ) (hj : j < 9+d) :
      |intervalTime j (J0,x) - T (delayed d j)| < 1845/10^12 :=
    h _ (delayed_valid d j hj.le) (delayed_edge d j hj).2 _ (hz.2 j hj.le)
  suffices le : ∀ j ≤ 9+d,
      |totalTime j (J0,x) - nominal (delayed d) j| ≤ j * (1845/10^12) by
    cases k with
    | zero => exact (Nat.not_lt_zero _ hk).elim
    | succ j =>
      rw [totalTime, nominal, add_sub_add_comm, Nat.cast_succ, add_mul, one_mul]
      exact (abs_add_le _ _).trans_lt
        (add_lt_add_of_le_of_lt (le j (Nat.le_of_succ_le l)) (step j l))
  intro j lj
  induction j with
  | zero => simp [totalTime, nominal]
  | succ j ih =>
    rw [totalTime, nominal, add_sub_add_comm, Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le lj)) (step j lj).le)

set_option maxHeartbeats 1000000 in
theorem ClockBand.nine_time (h : ClockBand) (hz : (J0,x) ∈ exits δ 0) :
    142652769057688/10^12 < totalTime 9 (J0,x) ∧
    totalTime 9 (J0,x) < 142652769090899/10^12 := by
  have bound := h.prefix_time hz (k:=9) le_rfl (by decide)
  have endpoints : 142652769057688/10^12 < nominal (delayed 0) 9 - (9:ℕ) * (1845/10^12) ∧
      nominal (delayed 0) 9 + (9:ℕ) * (1845/10^12) < 142652769090899/10^12 := by
    rw [show nominal (delayed 0) 9 = 0 + val (grid 15850307775895603729526823) +
        val (grid 15850307688994920293064986) + val (grid 15850307664330742862485366) +
        val (grid 15850307657330549000265897) + val (grid 15850307655343762682191213) +
        val (grid 15850307654780229601113322) + val (grid 15850307654632102090508994) +
        val (grid 15850307654980828392578626) + val (grid 15850307668004433246213228) by rfl]
    norm_num [val,grid,HH26.S]
  obtain ⟨l,r⟩ := abs_lt.mp bound
  refine ⟨endpoints.1.trans ?_,lt_trans ?_ endpoints.2⟩
  · rw [sub_eq_add_neg, add_comm]
    exact lt_sub_iff_add_lt.mp l
  · rw [add_comm]
    exact sub_lt_iff_lt_add.mp r

theorem ClockBand.zero_time (h : ClockBand) (hx : x ∈ patch 0) :
    15850307652787/10^12 < elapsed (J0,x) ∧ elapsed (J0,x) < 15850307656478/10^12 := by
  obtain ⟨l,r⟩ := abs_lt.mp (h 0 (by norm_num [Valid]) (by norm_num) x hx)
  have endpoints : 15850307652787/10^12 < T 0 - 1845/10^12 ∧
      T 0 + 1845/10^12 < 15850307656478/10^12 := by
    rw [show T 0 = val (grid 15850307654632102090508994) by rfl]
    norm_num [val,grid,HH26.S]
  constructor <;> linarith only [l,r,endpoints.1,endpoints.2]

end HH10
#print axioms HH10.elapsed_of_result
#print axioms HH10.ClockBand.prefix_time
#print axioms HH10.ClockBand.nine_time
#print axioms HH10.ClockBand.zero_time

````

### `formal/TimingTen.lean`

````lean
<!-- R10 formal/TimingTen.lean 3267 77124907e44fdab94ab4c972e08af3d25f18340fb56d57b8b7358847e1eda11a -->
import SharedEnd9

/-!
# Tightening the clock after the signed correction

Once the first hit lies within 2 ps, the corrected voltage row controls
its time more sharply. The argument uses the same point and signed frame
as the original crossing. The reference rounding allowance is retained
in both estimates.
-/
noncomputable section
namespace HH10
open HH8 HHTrial HHHit HHLink HHSection HH26 Set HH26.Gram HH9.Shared
open scoped Matrix

variable {i j : ℤ} {n : ℕ} {p : Packet} {a w : Frame} {J F : PM}
  {M C Cp : IM} {W E e : IV} {h : V3} {L : Matrix (Fin 3) (Fin 3) ℝ} {v Δ : RV}
  {d : ℝ}

theorem clockCorrection {q : Y} {z : RV} {r : ℝ} (hq : q ∈ cube)
    (fz : w.holds (h + L *ᵥ params q) z) (up : 0 < v 0)
    (budget : nominal w h L Δ + allowance 0 < d * v 0)
    (err : |0 - r * v 0 - z 0 - Δ 0| ≤ allowance 0) : |r| < d := by
  have x := HH9.Shared.voltage hq fz (Δ := Δ) (y := 9/2 + Δ 0)
    (by rw [add_sub_cancel_left, sub_self, abs_zero]; norm_num)
  rw [show z 0 + (9/2 + Δ 0) - 9/2 = z 0 + Δ 0 by ring] at x
  have b := (abs_add_le _ _).trans (add_le_add x err)
  rw [show z 0 + Δ 0 + (0 - r * v 0 - z 0 - Δ 0) = -(r * v 0) by ring,
    abs_neg, abs_mul, abs_of_pos up] at b
  exact (mul_lt_mul_iff_left₀ up).mp (b.trans_lt budget)

theorem refinedTime (live : InTube i h L n p a)
    (base : HH9.audit p = true) (an : anOK p.y.u p.e.an p.r.an p.D = true)
    (bx : HH9.boxOK p = true) (good : jOK p J (nearN p) = true)
    (con : HH9.control i n true a w J F M C Cp W E e = true)
    (band : Icc (T i - eta) (T i + eta) ⊆ Icc (time n) (time (n+1)))
    (riseP : rising p)
    (pos : ∀ k, |p.ref (T i - time n) k - pack (center j) k - Δ k| ≤ 1/10^16)
    (speed : ∀ s ∈ Icc (T i - eta) (T i + eta), ∀ k, |p.vel (s-time n) k - v k| ≤ vtol k)
    (small : nominal w h L Δ ≤ 49/10^10) (up : 0 < v 0)
    (tight : nominal w h L Δ + 2*vtol 0*(5/10^9) < (2/10^9)*v 0)
    (budget : nominal w h L Δ + allowance 0 < d * v 0) :
    ∀ x ∈ patch i, |HH26.clock x - T i| < d := by
  rintro _ ⟨q,hq,rfl⟩
  have whenNear {s : ℝ} (hs : s ∈ Icc (T i - eta) (T i + eta)) :
      s - time n ∈ Icc (0:ℝ) (1/16) := by
    obtain ⟨l,r⟩ := band hs
    rw [time_next] at r
    exact ⟨sub_nonneg.mpr l,by linarith only [r]⟩
  have η : 0 ≤ eta := by norm_num [eta,HH26.val,HH26.B,HH26.S]
  have mem : HH9.stop i n true ∈ Icc (0:ℝ) (1/16) :=
    whenNear (s:=T i) ⟨sub_le_self _ η,le_add_of_nonneg_right η⟩
  obtain ⟨close,f,vel⟩ := HH9.Shared.transport live base an bx good con mem q hq
  simp only [HH8.δ,HH9.stop,ite_true,add_sub_cancel] at f
  obtain ⟨t,hit,_,_,corrected⟩ :=
    HH9.Shared.arrive hq (live q hq).2.1 close band riseP rfl f pos (by
      intro s hs k
      have hv := vel rfl _ (whenNear hs) k
      simp only [δv,add_sub_cancel,Pi.sub_apply] at hv
      rw [two_mul]
      exact (abs_sub_le _ (p.vel (s-time n) k) _).trans (add_le_add hv (speed s hs k)))
      small up tight
  rw [hit.time]
  apply clockCorrection hq f up budget
  have err := corrected 0
  change |(flow J0 (tilt i q,t)).1 - 9/2 - (t-T i)*v 0 - _ - Δ 0| ≤ _ at err
  rw [hit.hit, sub_self] at err
  exact err

end HH10
#print axioms HH10.clockCorrection
#print axioms HH10.refinedTime

````

### `generate10.py`

````python
<!-- R10 generate10.py 6805 9bd8e045698f5673f7cc6115bc9965e81ee71f38392ad84b06ab2a2d2f017cb4 -->
"""Emit one universal prefix and nine terminal specializations.
Pass the root of a reconstructed Round 9 kit as the sole argument.
The generator is outside the Lean trust boundary.
"""
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
import runpy, sys

root = Path(__file__).resolve().parent
out = root/'formal'
out.mkdir(exist_ok=True)
old = Path(sys.argv[1]).resolve()
centers = old/'numeric/centers.py'
source = runpy.run_path(str(centers))
b = runpy.run_path(str(old/'num/bundle9.py'), init_globals={'tr':source['tr']})
g = b['g']
emit = runpy.run_path(str(old/'emit9x.py'))
ls,v,m,p,frame = (emit[k] for k in ['ls','v','m','p','frame'])
ids = [20,21,22,23,24,25,0,1,2]
letters = 'ABCDEFGHIJKLMNOP'
fields = [('J','jj','PM',p),('F','ff','PM',p),('M','mm','IM',m),
          ('C','cc','IM',m),('Cp','cp','IM',m),('W','ww','IV',v),
          ('E','ee','IV',v),('e','ex','IV',v)]
opts = ['set_option maxHeartbeats 0','set_option maxRecDepth 20000']

def put(name,imports,body,ns='HH10',post=()):
    lines = ['import '+x for x in imports]+['','noncomputable section','namespace '+ns]
    path = out/(name+'.lean')
    text = '\n'.join(lines+body+['end '+ns]+list(post)+[''])
    if not path.exists() or path.read_text()!=text:
        path.write_text(text)

def advance(w,O,z,phase=None,D=None):
    last = phase is not None
    M = [[g['final'](f,phase) for f in row] for row in z['F']] if last else z['M']
    W,E,e = g['tube'](w,z['J'],z['F'],last)
    nxt,O,C,Cp = g['propagate'](w,O,M,e,D)
    row = dict(frame=w,J=z['J'],F=z['F'],M=M,C=C,Cp=Cp,W=W,E=E,e=e,next=nxt)
    b['plan']['transfer'](row,last,phase)
    return row,O

def packet(t):
    names = source['names']
    def rec(xs): return '⟨'+','.join(xs)+'⟩'
    def group(keys): return rec([ls(t[k]) for k in keys])
    s = '⟨1,1,1,1⟩'
    return rec([group(names[:4]),group(names[4:10]),group(names[10:]),s,s,'10^38'])

def arrivals(t,w,O,z,maps):
    for i in ids:
        j = (i+1)%26
        pos,vel,inv = b['reference'](t,i)
        D = [[round(x*10**6) for x in row] for row in inv]
        row,_ = advance(w,O,z,b['tick'](i),D)
        last = row['next']
        loss,clock,*_ = b['endpoint'](i,j,last,maps[i],pos,vel,inv)
        caps = [ceil(x*10**6) for x in loss]
        if not all(x<Q(y,10**6)<=z for x,y,z in zip(loss,caps,b['targets'],strict=True)):
            raise ValueError('projection cap')
        print(i,'to',j,'ppm',caps,'time error fs <=',ceil(clock*10**12),flush=True)
        h,L = maps[i]
        s = ['open HH8 HH26.Gram',
             'def h : V3 := '+v(h),
             'def L : Matrix (Fin 3) (Fin 3) ℝ := '+m(L),
             'def speedN : IV := '+v([int(x*10**10) for x in vel]),
             'def v : RV := HH9.speed speedN',
             'def posN : IV := '+v([int(x*10**20) for x in pos]),
             f'def Δ : RV := (fun k => (posN k : ℝ)/10^20) - HHLink.pack (HH26.center {j})',
             'def cap : V3 := '+v([f'{x}/10^6' for x in caps]),
             'def w : Frame := '+frame(last)]
        s += [f'def {k} : {ty} := '+fn(row[key]) for key,k,ty,fn in fields[2:]]
        ns = f'HH10.S{i}'
        put(f'DataTen{i}',['CommonTen','Phase9','GramTilt'],s,ns)
        put(f'FlightTen{i}',['SharedEnd9','PrefixTen',f'RowsTen{i}',f'ArrivalTen{i}',f'SeedTen{i}'],
            opts+[f'theorem control_checked : HH9.control {i} 253 true fr253 w jj253 ff253 mm cc cp ww ee ex = true := by',
                  '  decide +kernel','',
                  f'theorem certificate : HH9.Result {i} {j} cap 2000 :=',
                  '  HH9.Shared.finish (by norm_num [HH26.Valid]) (prefixAll start) au253 an253 bx253 jac253',
                  '    control_checked band riseP pos speed small up tight caps ok'],ns,
            [f'#print axioms {ns}.certificate'])

def blocks(tables,rows):
    for d,a in enumerate(letters):
        lo,hi = 16*d,min(16*d+16,254)
        end = min(hi,253)
        nexts = [letters[d+1]] if hi<254 else []
        put('PacketTen'+a,['Packet'],['open HHTrial']+
            [f'def p{j} : Packet := '+packet(tables[j]) for j in range(lo,hi)])
        raw = ['open HH8']
        au = ['open HHTrial']+opts
        check = ['open HH8']+opts
        chain = opts+[f'theorem part{a} : HH9.Shared.Prefix {lo} p{lo} fr{lo} {end} p{end} fr{end} := by',
                      f'  intro i h L s{lo}']
        for j in range(lo,hi):
            row = rows[j]
            raw += [f'def fr{j} : Frame := '+frame(row['frame'])]
            raw += [f'def {k}{j} : {ty} := '+fn(row[key]) for key,k,ty,fn in fields if key in row]
            au += [f'theorem au{j} : HH9.audit p{j} = true := by decide +kernel',
                   f'theorem an{j} : anOK p{j}.y.u p{j}.e.an p{j}.r.an p{j}.D = true := by decide +kernel']
            check += [f'theorem jac{j} : jOK p{j} jj{j} (nearN p{j}) = true := by decide +kernel',
                      f'theorem bx{j} : HH9.boxOK p{j} = true := by decide +kernel']
            if j<253:
                args = ' '.join(k+str(j) for _,k,_,_ in fields)
                au += [f'theorem ln{j} : HH8.linkOK p{j} p{j+1} = true := by decide +kernel',
                       f'theorem side{j} : HHTransit.valid {j} p{j} = true := by decide +kernel']
                check += [f'theorem ctl{j} : HH9.control 0 {j} false fr{j} fr{j+1} {args} = true := by decide +kernel']
                chain += [f'  have s{j+1} := HH9.Shared.carry s{j} au{j} an{j} bx{j} jac{j} ctl{j} ln{j} side{j}']
        put('FrameTen'+a,['Polys8','Wrap8'],raw)
        put('RunTen'+a,['Audit9','AnTrial','LocalCore8','PacketTen'+a]+['PacketTen'+x for x in nexts],au)
        put('TestTen'+a,['JCode8','Box9','End9','FrameTen'+a,'PacketTen'+a]+['FrameTen'+x for x in nexts],check)
        put('ChainTen'+a,['RunTen'+a,'TestTen'+a,'SharedFlight9'],chain+[f'  exact s{end}'])
    s = ['theorem prefixAll : HH9.Shared.Prefix 0 p0 fr0 253 p253 fr253 := by',
         '  intro i h L q0']
    s += [f'  have q{min(16*d+16,253)} := part{a} q{16*d}' for d,a in enumerate(letters)]
    put('PrefixTen',['ChainTen'+a for a in letters],s+['  exact q253'],post=['#print axioms HH10.prefixAll'])

w,maps,radii = b['bundle'](21,ids)
print('scales in hundredths',radii,flush=True)
X = [[x*Q(y,100) for x,y in zip(row,radii,strict=True)] for row in b['launch'](21)]
put('CommonTen',['Wrap8'],['open HH8','def X : T3 := '+m(X)])
tables = list(source['trajectory'](21))
data,_ = runpy.run_path(str(old/'num/gen9.py'))['produce'](centers,21)
if len(data)!=254 or len(tables)!=254: raise ValueError('length')
O = g['mat'](lambda i,k:int(i==k)*g['G'])
rows = []
for z in data[:-1]:
    row,O = advance(w,O,z)
    rows.append(row)
    w = row['next']
rows.append(dict(frame=w,J=data[-1]['J'],F=data[-1]['F']))
arrivals(tables[-1],w,O,data[-1],maps)
blocks(tables,rows)


````

### `launch10.py`

````python
<!-- R10 launch10.py 2853 c47b7795cddac47212580003ca73d1d31f94079455499a99ccd8f0b8a30a5b48 -->
"""Generate the Lean proofs embedding nine original strips in one launch.

Only the indices are taken as inputs. Lean reads the actual rational matrix
entries, grid centers and frame from the formal problem and data modules.
Run with python3 -I launch10.py.
"""

from pathlib import Path


SOURCES = (20, 21, 22, 23, 24, 25, 0, 1, 2)
COMMON = """import CommonTen
import PacketTenA
import FrameTenA
import SharedFlight9

/-!
# Initial enclosure of the common flight

Check the time-zero packet at center 21, then charge the sum of the
three absolute coefficient errors in each state coordinate to the
initial residual. These two bounds are shared by all nine strips.
-/
namespace HH10
open HH8
set_option maxHeartbeats 6000000

theorem seedOK : HH9.Launch.startOK 21 p0 fr0 = true := by
  decide +kernel

theorem rounded : ∀ k, (∑ j, |(X - liftV fr0.V) k j|) ≤ vec HH8.Ends.three k := by
  intro k
  simp only [Matrix.sub_apply]
  fin_cases k <;>
    norm_num [X, fr0, liftV, vec, HH8.Ends.three, Fin.sum_univ_succ,
      HH8.A, abs_of_pos, abs_of_neg]

end HH10
#print axioms HH10.seedOK
#print axioms HH10.rounded
"""


def strip(i):
    nat = ", ".join(f"show ({k}:ℤ).toNat = {k} from rfl" for k in dict.fromkeys((i, 21)))
    return f"""import SeedTen
import DataTen{i}

/-! The translated and rescaled coordinates of strip {i} in the common flight. -/
namespace HH10.S{i}
open HH26 HH9.Launch HHLink
open scoped Matrix
set_option maxHeartbeats 6000000

private theorem source_shift : pack (center {i}) - pack (center 21) = X *ᵥ h := by
  funext k
  simp only [Matrix.mulVec, dotProduct]
  fin_cases k <;>
    norm_num [pack, center, trial, {nat},
      grid, val, HH26.S, X, h, Fin.sum_univ_succ]

private theorem source_linear : exactMap {i} = X * L := by
  apply Matrix.ext
  intro k j
  simp only [Matrix.mul_apply]
  fin_cases k <;> fin_cases j <;>
    norm_num [exactMap, raw, α, β, γ, show ({i}:ℤ).toNat = {i} from rfl,
      tilts, M, N, H, HH26.row, val, B, HH26.S, X, L, Fin.sum_univ_succ]

private theorem source_domain : ∀ j, |h j| + ∑ k, |L j k| ≤ 1 := by
  intro j
  fin_cases j <;>
    norm_num [h, L, Fin.sum_univ_succ, abs_of_pos, abs_of_neg]

theorem start : HH9.Shared.InTube {i} h L 0 p0 fr0 :=
  HH9.Shared.seed_strip (base := 21) (X := X) (by norm_num [Valid])
    seedOK rounded source_shift source_linear source_domain

end HH10.S{i}
#print axioms HH10.S{i}.start
"""


def generate(folder):
    folder.mkdir(parents=True, exist_ok=True)
    files = {"SeedTen": COMMON, **{f"SeedTen{i}": strip(i) for i in SOURCES}}
    for name, body in files.items():
        path = folder / f"{name}.lean"
        if not path.is_file() or path.read_text(encoding="utf-8") != body:
            path.write_text(body, encoding="utf-8")


if __name__ == "__main__":
    generate(Path(__file__).resolve().parent / "formal")

````

### `arrival10.py`

````python
<!-- R10 arrival10.py 1754 2728710b1f3d9d8940579de5fd39b30edcb287044fd3674bfcf711fcb3876d0f -->
"""Generate the exact terminal checks for nine phases of packet 253.

Run with python3 -I arrival10.py. No numerical inputs are read by this
script. Each theorem checks the corresponding data inside Lean.
"""

from pathlib import Path


SOURCES = (20, 21, 22, 23, 24, 25, 0, 1, 2)


def strip(i):
    j = (i + 1) % 26
    return f"""import ArrivalTenCore
import PacketTenP
import DataTen{i}

/-! Checked time bracket, signed position and velocity for {i} → {j}. -/
namespace HH10.S{i}
open HH8 HHTrial HHHit HHLink HHSection HH26 Set
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem arrival_checked : EndCheck.check {i} 253 p253 posN speedN = true := by
  decide +kernel

theorem band : Icc (T {i} - eta) (T {i} + eta) ⊆ Icc (time 253) (time (253+1)) :=
  EndCheck.band arrival_checked

theorem riseP : rising p253 := (EndCheck.arrival_parts arrival_checked).2.2.1

theorem pos : ∀ k, |p253.ref (T {i} - time 253) k - pack (center {j}) k - Δ k| ≤ 1/10^16 :=
  EndCheck.position arrival_checked {j}

theorem speed : ∀ s ∈ Icc (T {i} - eta) (T {i} + eta), ∀ k,
    |p253.vel (s-time 253) k - v k| ≤ vtol k :=
  fun _ hs k => EndCheck.speedTrial arrival_checked k hs

end HH10.S{i}
#print axioms HH10.S{i}.arrival_checked
#print axioms HH10.S{i}.band
#print axioms HH10.S{i}.riseP
#print axioms HH10.S{i}.pos
#print axioms HH10.S{i}.speed
"""


def generate(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for i in SOURCES:
        path = folder / f"ArrivalTen{i}.lean"
        body = strip(i)
        if not path.is_file() or path.read_text(encoding="utf-8") != body:
            path.write_text(body, encoding="utf-8")


if __name__ == "__main__":
    generate(Path(__file__).resolve().parent / "formal")

````

### `rows10.py`

````python
<!-- R10 rows10.py 3784 14180bdf4c62d3ed286114266ee0c9e80e092d612b7928ef9ad4c09ed9abc714 -->
"""Generate Lean terminal checks for the nine strips sharing the trial at 21.

All real data are read by Lean from the DataTen modules. The same translated
reference and affine launch appear in both the voltage and projection tests.
Run with python3 -I rows10.py.
"""

from pathlib import Path


SOURCES = (20, 21, 22, 23, 24, 25, 0, 1, 2)


def strip(i):
    return f"""import DataTen{i}
import SharedHit9
import SharedRows9

/-! Nominal voltage, timing and three signed target bounds for {i} → {(i+1)%26}. -/
namespace HH10.S{i}
open HH8 HH26 HH26.Gram HH9 HH9.Shared HHLink
open scoped Matrix

private theorem cons2 {{α : Type}} {{m : ℕ}} (x : α) (v : Fin (m+2) → α) :
    Matrix.vecCons x v 2 = v 1 := rfl
private theorem cons3 {{α : Type}} {{m : ℕ}} (x : α) (v : Fin (m+3) → α) :
    Matrix.vecCons x v 3 = v 2 := rfl

set_option maxHeartbeats 16000000

theorem voltage_bound : nominal w h L Δ ≤ 23341/10^13 := by
  simp only [nominal, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    liftV, vec, Matrix.of_apply]
  norm_num [h, L, Δ, posN, Pi.sub_apply, pack, center, w, HH8.A, cons2, cons3,
    abs_of_pos, abs_of_neg]

theorem small : nominal w h L Δ ≤ 49/10^10 :=
  voltage_bound.trans (by norm_num)

theorem up : 0 < v 0 := by norm_num [v, HH9.speed, speedN]

theorem tight : nominal w h L Δ + 2*vtol 0*(5/10^9) < (2/10^9)*v 0 := by
  exact (add_le_add_left voltage_bound _).trans_lt (by norm_num [v, HH9.speed, speedN, vtol])

theorem caps (k : Fin 3) :
    cost w h L Δ (Signed.Hrow v k) k < cap k := by
  have c0 : (0 : Fin 3).castSucc = 0 := rfl
  have c1 : (1 : Fin 3).castSucc = 1 := rfl
  have c2 : (2 : Fin 3).castSucc = 2 := rfl
  simp only [cost, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    Matrix.vecMul, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    liftV, mat, vec, Matrix.of_apply]
  fin_cases k <;>
    norm_num [Signed.Hrow, Signed.extended, allowance, vtol, v, HH9.speed, speedN, h, L,
      Δ, posN, Pi.sub_apply, pack, center, show ({(i+1)%26} : ℤ).toNat = {(i+1)%26} from rfl, trial, grid, w,
      c0, c1, c2, HH8.S, HH8.A, cons2, cons3, params, determinant, HH26.cross,
      HH26.dot, M, N, H, HH26.row, val, HH26.S, B, aim, cap, Pi.single_apply,
      show (2 : Fin 3) ≠ 0 by decide, abs_of_pos, abs_of_neg]

theorem ok (k : Fin 3) : cap k ≤ limit k := by
  fin_cases k <;> norm_num [cap, limit, cons2]

end HH10.S{i}
#print axioms HH10.S{i}.small
#print axioms HH10.S{i}.up
#print axioms HH10.S{i}.tight
#print axioms HH10.S{i}.caps
#print axioms HH10.S{i}.ok
"""


def timing(i):
    return f"""import FlightTen{i}
import TimingTen

/-! The actual first-return time in strip {i} is within 1845 fs of T {i}. -/
namespace HH10.S{i}
open HH8 HH26 HH9.Shared

theorem timing : ∀ x ∈ patch {i}, |HH26.clock x - T {i}| < 1845/10^12 := by
  refine refinedTime (prefixAll start) au253 an253 bx253 jac253 control_checked
    band riseP pos speed small up tight ?_
  exact (add_le_add_left voltage_bound _).trans_lt
    (by norm_num [allowance, vtol, v, HH9.speed, speedN])

theorem precise : HH9.Result {i} {(i+1)%26} cap 1845 := by
  refine ⟨certificate.edge, certificate.sharp, ?_⟩
  intro x hx
  exact (timing x hx).trans_eq (by norm_num)

end HH10.S{i}
#print axioms HH10.S{i}.timing
#print axioms HH10.S{i}.precise
"""


def generate(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for i in SOURCES:
        for name, body in (("RowsTen", strip(i)), ("TimingTen", timing(i))):
            path = folder / f"{name}{i}.lean"
            if not path.is_file() or path.read_text(encoding="utf-8") != body:
                path.write_text(body, encoding="utf-8")


if __name__ == "__main__":
    generate(Path(__file__).resolve().parent / "formal")

````

### `check10.py`

````python
<!-- R10 check10.py 3864 5fbb9ce5adb6fcb0560fc2f0d112aa2197411cbf16946e21951cb42a1b1cc1bf -->
"""Recreate, validate, compile and replay a Round 10 source tree.
From the pinned Mathlib directory run
  lake env python3 -I /path/to/round10/check10.py /path/to/r9 /path/to/work
The work directory must be new unless --resume is specified.
Use --stage-only to regenerate and compare without Lean. With --all,
kernel replay includes earlier rounds too. No downloaded oleans needed
except Mathlib, Lean and their dependencies.
"""
import argparse, hashlib, os, re, shutil, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('old',type=Path)
ap.add_argument('work',type=Path)
ap.add_argument('--resume',action='store_true')
ap.add_argument('--stage-only',action='store_true')
ap.add_argument('--all',action='store_true')
args = ap.parse_args()
old = args.old.resolve()
work = args.work.resolve()
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def match(p,expected):
    if sha(p)!=expected: raise ValueError('hash mismatch for '+str(p))
def manifest(p):
    pairs = [line.split() for line in p.read_text().splitlines()]
    names = {}
    for value,name in pairs:
        if not re.fullmatch(r'(?:formal/\w+\.lean|num/\w+\.json)',name) or name in names:
            raise ValueError(name)
        names[name] = value
    return names
def run(script,*args):
    subprocess.run([sys.executable,'-I',script,*args],check=True)

match(old/'proofs.sha256','0ac2eed50671f6163d6aa1190ab89073860112f7f08e155ac53579ff7db73eee')
match(old/'check.py','c5ed4a8def672c0181525e2947cecb88b0548300c4b3a946c0f7ca7f33db7bc0')
previous = manifest(old/'proofs.sha256')
current = manifest(here/'ten.sha256')
if current.keys() & previous.keys(): raise ValueError('duplicate module')
for name,val in previous.items(): match(old/name,val)
work.mkdir(exist_ok=args.resume)
formal = work/'formal'
formal.mkdir(exist_ok=args.resume)
def stage(src,name,value):
    match(src,value)
    dst = work/name
    if not dst.exists(): shutil.copyfile(src,dst)
    match(dst,value)
for name,val in previous.items():
    if name.endswith('.lean'): stage(old/name,name,val)
with TemporaryDirectory() as temp:
    path = Path(temp)
    for script in ('generate10','launch10','arrival10','rows10'):
        fn = script+'.py'
        shutil.copyfile(here/fn,path/fn)
        run(path/fn,*([old] if script=='generate10' else []))
    generated = {str(p.relative_to(path)) for p in (path/'formal').glob('*.lean')}
    if not generated <= current.keys(): raise ValueError('unexpected generated file')
    for name,val in current.items():
        if (here/name).exists(): match(here/name,val)
        stage((path if name in generated else here)/name,name,val)
wanted = {Path(x).stem for x in list(previous)+list(current) if x.endswith('.lean')}
if {p.stem for p in formal.glob('*.lean')}!=wanted: raise ValueError('module set')
print('PASS',len(generated),'regenerated,',len(current),'new,',len(wanted),'total modules',flush=True)
if args.stage_only: sys.exit(0)
shutil.copyfile(old/'check.py',work/'check.py')
run(work/'check.py','--compile-only',*(['--resume'] if args.resume else []))
os.environ['LEAN_PATH'] = os.pathsep.join([str(formal),os.environ['LEAN_PATH']])
os.environ['LEAN_NUM_THREADS'] = '1'
os.environ.setdefault('MIMALLOC_PURGE_DELAY','1')
names = sorted(wanted if args.all else {Path(x).stem for x in current})
for j in range(0,len(names),4):
    group = names[j:j+4]
    r = subprocess.run(['leanchecker','-v',*group],cwd=formal,stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT,text=True,check=True)
    print(r.stdout,end='',flush=True)
    if set(re.findall(r'^replaying (\w+)$',r.stdout,re.M))!=set(group):
        raise ValueError('missing replay '+str(group))
print('PASS kernel replay of',len(names),'modules')

````

### `num/audit10.py`

````python
<!-- R10 num/audit10.py 11880 7c2814c11f9cf6645488b9f490886c7b873367b3aec3cfc91aae00cf95379b03 -->
"""Arithmetic replay from the emitted Lean data, using only the standard library.

Run python3 -I num/audit10.py ../r9 formal inside the Round 10 kit. The first
argument is the reconstructed Round 9 kit. This reuses its independent scalar,
Jacobian and control checkers. It never calls the trajectory or frame generators.
Lean supplies the analytic implications, including existence and first return.
"""
import ast
from fractions import Fraction as Q
from math import ceil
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
require, shape, scale, norm, cost, dot, mm, sub, frame, step, at = (
    d[k] for k in 'require shape scale norm cost dot mm sub frame step evalpoly'.split())
I, U = range(4), range(3)
G = 2**118
eta = Q(500*(G//10**11), G)
vtol = d['v']
limit = [Q(1, 2), Q(1), Q(1)]
indices = [20, 21, 22, 23, 24, 25, 0, 1, 2]
tail = 'mm cc cp ww ee ex'.split()


def ppm(xs):
    return [ceil(x*10**6) for x in xs]


def literal(s):
    """Accept nested lists, integers, fractions and powers of ten only."""
    def read(x):
        if isinstance(x, ast.List):
            return [read(a) for a in x.elts]
        if isinstance(x, ast.Constant) and type(x.value) is int:
            return x.value
        if isinstance(x, ast.UnaryOp) and isinstance(x.op, ast.USub):
            return -read(x.operand)
        if isinstance(x, ast.BinOp):
            a, b = read(x.left), read(x.right)
            if isinstance(x.op, ast.Div):
                return Q(a, b)
            if isinstance(x.op, ast.Pow) and a == 10 and type(b) is int and 0 <= b <= 55:
                return 10**b
        raise ValueError('unexpected data syntax')

    s = s.removeprefix('Matrix.of ').replace('!', '').replace('⟨', '[').replace('⟩', ']')
    return read(ast.parse(s.replace('^', '**'), mode='eval').body)


def declarations(name, expected):
    out = {}
    for line in (folder/(name+'.lean')).read_text().splitlines():
        if not line.startswith('def '):
            continue
        key = line.split()[1]
        if key in expected:
            require(key not in out, 'duplicate '+key)
            out[key] = literal(line.split(' := ')[1])
    require(out.keys() == set(expected), 'missing data in '+name)
    return out


def schema(key, x):
    if key[:2] == 'fr':
        dims = ((4, 3), (4, 4), (4,), (4,))
        ok = len(x) == 4 and all(shape(y, s) for y, s in zip(x, dims))
    elif key[:2] in ('ff', 'jj'):
        ok = shape(x, (4, 4, None))
    else:
        ok = shape(x, (4, 4) if key[:2] in tail[:3] else (4,))
    require(ok, 'shape '+key)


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
    B = G//10**11
    basis = [[Q(0)]*3]+[[Q(x*w//10**16, G) for x, w in zip(row, [B//12, B, B//12], strict=True)]
                        for row in chart]
    require(basis[1:] == d['basis'], 'chart rounding')
    grid = {i: [Q(x*G//10**24, G) for x in row] for i, row in trial.items()}
    center = {i: [Q(9, 2)]+row[:3] for i, row in grid.items()}
    phase = {i: 16*row[3]-253 for i, row in grid.items()}
    tilt = {i: scale(row, 10**12) for i, row in angles.items()}
    return center, phase, tilt, basis


def link(x, y):
    require(all(sum(x[k]) == y[k][0] for k in 'umnh'), 'packet link')


def load():
    raw, tables, scores, crossings = {}, [], [], []
    for n, letter in enumerate('ABCDEFGHIJKLMNOP'):
        span = range(16*n, min(16*n+16, 254))
        packets = declarations('PacketTen'+letter, ['p'+str(i) for i in span])
        keys = [s+str(i) for i in span for s in ['fr', 'jj', 'ff']+(tail if i < 253 else [])]
        raw.update(declarations('FrameTen'+letter, keys))
        for i in span:
            y, rates, exps, a, b, D = packets['p'+str(i)]
            require(shape(y, (4, None)) and shape(rates, (6, None)) and shape(exps, (6, None))
                    and a == b == [1]*4 and type(D) is int, 'packet shape')
            t = dict(zip(c['names'], y+rates+exps, strict=True))
            if i:
                link(tables[-1], t)
            else:
                require(scale([t[k][0] for k in 'umnh'], 2**220) == center[21], 'seed')
            near, score = scalar(t, D, i, i == 253)
            if near:
                crossings.append(i)
            tables.append(t)
            scores.append(score)
    for key, value in raw.items():
        schema(key, value)
    val, name, idx = max(scores)
    print('PASS 254 reference windows, 253 links, 4064 scalar residuals, near steps', crossings)
    print('Peak scalar budget ppm rounded up', ceil(val*10**6), name, 'window', idx)
    jac(21, tables, [{'J': raw['jj'+str(i)]} for i in range(254)])
    return raw, tables


def embed(i, h, L):
    require(all(dot(X[k], h) == center[i][k]-center[21][k] for k in I), 'source shift')
    require(mm(X, L) == mm(basis, [tilt[i], [0, 1, 0], [0, 0, 1]]), 'source matrix')
    width = [abs(h[k])+norm(L[k]) for k in U]
    require(max(width) <= 1, 'parameter cube')
    return max(width)


def reference(p, phase, pos, speed):
    require(Q(49, 10**10) < eta <= Q(5, 10**9), 'clock band')
    require(0 < phase-16*eta < phase+16*eta < 1, 'final phase')
    for i, key in enumerate('umnh'):
        x = scale(p[key], 2**220)
        vel = [16*k*z for k, z in enumerate(x) if k]
        acc = [16*k*z for k, z in enumerate(vel) if k]
        require(abs(at(x, phase)-pos[i]) <= Q(1, 10**20), 'nominal position')
        # Mean-value bound on velocity over the whole band.
        require(abs(at(vel, phase)-speed[i])+eta*norm(acc) <= vtol[i], 'band velocity')
        if i == 0:
            require(speed[0] > 0 and vel[0]-norm(vel[1:]) >= Q(9, 8), 'rising')


def project(data, h, L, pos, speed, j, cap):
    V, D, R, r = frame(data, 254)
    # Invert with the time direction as fourth column. Each of the
    # first three inverse rows annihilates that same time direction.
    P = [basis[k]+[speed[k]] for k in I]
    H = d['inverse'](P)
    require(mm(H, P) == d['unit'], 'inverse')
    Y = mm(V, L)
    shift = [pos[k]-center[j][k]+dot(V[k], h) for k in I]
    voltage = abs(shift[0])+norm(Y[0])+R[0]+Q(1, 10**16)
    require(voltage <= Q(24, 10**10), 'nominal voltage')
    clock = (voltage+2*vtol[0]*Q(5, 10**9))/speed[0]
    require(0 < clock < Q(2, 10**9), 'tight clock')
    allowance = [Q(1, 10**16)+2*w*Q(2, 10**9) for w in vtol]
    rows = mm(H[:3], Y)
    rows[0][0] -= Q(3, 2)
    bounds = []
    for k in U:
        delta = [H[k][l]-10**12*D[k][l] for l in I]
        bounds.append(norm(rows[k])+abs(dot(H[k], shift))+cost(H[k], allowance)
                      + cost(delta, R)+10**12*r[k])
        require(bounds[k] < cap[k] <= limit[k], 'coordinate '+str(k))
    return bounds, clock, H


def self_loop(cap, H):
    gap = [center[1][k]-center[0][k] for k in I]
    shift = [abs(dot(H[k], gap)) for k in U]
    require(all(shift[k] < Q([23694, 47304, 1][k], 10**6) for k in U), 'translation')
    require(all(cap[k] <= Q([470, 950, 999][k], 1000) for k in U), 'translation premise')
    margin = [limit[k]-cap[k]-shift[k] for k in U]
    require(min(margin) > 0, 'self-loop')
    print('0 to 0 translation ppm up', ppm(shift), 'remaining margin ppm down',
          [x*10**6//1 for x in margin])


def reject(reason, fn, *args):
    try:
        fn(*args)
    except ArithmeticError as exc:
        require(str(exc) == reason, 'unexpected failure '+str(exc))
    else:
        raise ArithmeticError('negative control accepted for '+reason)


def negatives(data, tables, h, L, pos, speed, cap):
    bad = tables[1] | {'u': tables[1]['u'][:]}
    bad['u'][0] += 1
    reject('packet link', link, tables[0], bad)
    for n, row, k, delta, reason in [
        (0, data['ff0'][0][0], 1, 10**15, 'matrix ODE'),
        (144, data['fr145'][0][0], 0, 10**21, 'signed propagation'),
        (253, data['mm253'][0], 0, 10**9, 'end tick'),
        (253, data['ww253'], 0, -1, 'trial tube')
    ]:
        row[k] += delta
        try:
            reject(reason, step, data, n, 254, phase[0])
        finally:
            row[k] -= delta
    reject('source shift', embed, 0, [0]*3, L)
    reject('source matrix', embed, 0, h, [[0]*3]+L[1:])
    reject('nominal position', reference, tables[-1], phase[0], center[1], speed)
    reject('band velocity', reference, tables[-1], phase[0], pos, [-v for v in speed])
    reject('nominal voltage', project, data, [0]*3, L, pos, speed, 1, cap)
    reject('coordinate 0', project, data, h, L, pos, speed, 1, [0]+cap[1:])
    reject('coordinate 0', project, data, h, L, pos, speed, 2, limit)
    print('PASS 12 negative controls including dropped shift and wrong target 0 to 2')


def main():
    raw, tables = load()
    V, D, R, r = frame(raw, 0)
    for k, row in enumerate(sub(X, V)):
        eps = Q(3, 10**30)
        require(norm(row) <= eps <= R[k] and norm(D[k])*eps <= r[k], 'launch frame')
    residuals = [step(raw, k, 254, 0) for k in range(253)]
    print('PASS launch rounding and 253 shared transfer steps')
    widths, bounds = [], []
    for i in indices:
        j = (i+1)%26
        file = 'DataTen'+str(i)
        source = (folder/(file+'.lean')).read_text().splitlines()
        require('def v : RV := HH9.speed speedN' in source and
                f'def Δ : RV := (fun k => (posN k : ℝ)/10^20) - HHLink.pack (HH26.center {j})'
                in source, 'speed and target offset')
        z = declarations(file, ['h', 'L', 'speedN', 'posN', 'cap', 'w']+tail)
        h, L, cap = z['h'], z['L'], z['cap']
        require(len(cap) == 3 and shape(z['speedN'], (4,)) and shape(z['posN'], (4,)),
                'endpoint shape')
        widths.append(embed(i, h, L))
        pos, speed = scale(z['posN'], 10**20), scale(z['speedN'], 10**10)
        reference(tables[-1], phase[i], pos, speed)
        extra = {s+'253': z[s] for s in tail} | {'fr254': z['w']}
        for key, value in extra.items():
            schema(key, value)
        data = raw | extra
        residuals.append(step(data, 253, 254, phase[i]))
        loss, clock, H = project(data, h, L, pos, speed, j, cap)
        bounds.append(loss)
        print(i, 'to', j, 'error ppm up', ppm(loss), 'clock fs up', ceil(clock*10**12))
        if i == 0:
            self_loop(cap, H)
            direct, _, _ = project(data, h, L, pos, speed, 0, limit)
            bounds.append(direct)
            print('0 to 0 direct error ppm up', ppm(direct))
            negatives(data, tables, h, L, pos, speed, cap)
    print('PASS 4064 distinct matrix residuals, maximum times 10^36', max(residuals)*10**36)
    print('PASS 9 source embeddings, maximum parameter magnitude ppm up', ceil(max(widths)*10**6))
    print('PASS 9 terminal transfers and 10 target checks, peak error ppm up',
          ppm(map(max, zip(*bounds))))


center, phase, tilt, basis = geometry()
X = declarations('CommonTen', ['X'])['X']
require(len(X) == 4 and all(len(row) == 3 for row in X), 'launch shape')
if __name__ == '__main__':
    main()

````

### `num/audit10.log`

````text
<!-- R10 num/audit10.log 1815 361c6b2c95bc623046d9fe403ffa86dc4a918741a9ed1036f51b134361831cf1 -->
PASS 254 reference windows, 253 links, 4064 scalar residuals, near steps [78, 141]
Peak scalar budget ppm rounded up 292 ebh window 151
source 21 PASS 4064 Jacobian residuals on 254 steps, 39 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 141]
row 0 max digit ratio <= 45683 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 125
row 1 max digit ratio <= 632583 /10^6 at step 196 max fraction of Jacobian tolerance <= 124 /10^6 at step 79
row 2 max digit ratio <= 825209 /10^6 at step 71 max fraction of Jacobian tolerance <= 143 /10^6 at step 137
row 3 max digit ratio <= 380596 /10^6 at step 193 max fraction of Jacobian tolerance <= 125 /10^6 at step 193
PASS four signed coefficient mutations rejected
PASS launch rounding and 253 shared transfer steps
20 to 21 error ppm up [469628, 304581, 6570] clock fs up 1845
21 to 22 error ppm up [469289, 304554, 6568] clock fs up 1845
22 to 23 error ppm up [469316, 304556, 6568] clock fs up 1845
23 to 24 error ppm up [469335, 304557, 6568] clock fs up 1845
24 to 25 error ppm up [469340, 304558, 6568] clock fs up 1845
25 to 0 error ppm up [469342, 304558, 6568] clock fs up 1845
0 to 1 error ppm up [469342, 304558, 6568] clock fs up 1845
0 to 0 translation ppm up [23694, 47304, 1] remaining margin ppm down [6964, 648138, 993431]
0 to 0 direct error ppm up [493036, 351861, 6568]
PASS 12 negative controls including dropped shift and wrong target 0 to 2
1 to 2 error ppm up [469342, 304558, 6568] clock fs up 1845
2 to 3 error ppm up [469314, 304555, 6568] clock fs up 1845
PASS 4064 distinct matrix residuals, maximum times 10^36 33181899225234080161541782
PASS 9 source embeddings, maximum parameter magnitude ppm up 999962
PASS 9 terminal transfers and 10 target checks, peak error ppm up [493036, 351861, 6570]

````

### `pilot/README.md`

````markdown
<!-- R10 pilot/README.md 3470 a0cb2eea58951e31841ae91c7429e2ad5f94208c5360496703590e4bda79d2a9 -->
# Optional planning experiment for the fourteen open successors

The Round 10 proof uses the original full packets. The files here test a
smaller witness for future flights. No new crossing is counted here.

Run from the Round 10 kit with a reconstructed Round 9 kit at `../r9`.

```sh
python3 -I pilot/short10.py ../r9 formal
python3 -I pilot/emit10.py ../r9 formal trial-short 3
python3 -I pilot/emit10.py ../r9 formal --baseline trial-full 3
```

The first command reproduces `short10.log`. Source 21 uses the actual Lean
data as a control. For the fourteen open successors the script generates
degree-36 reference polynomials with Round 9's `centers.py` and computes
the Jacobian proposals from these full polynomials. For a proposed degree
$k$ on a nonterminal window it keeps state coefficients through $k-1$
and sums the rest into coefficient $k$. This preserves both state endpoints
exactly. The twelve auxiliary arrays can simply end at $k$. Each accepted
packet passes the Round 9 direct scalar and Jacobian residual tests, including
the near branch. Terminal packets retain degree 36.

The new packet parameter is $D=10^{36}$ on ordinary steps, with $10^{38}$
on the terminal step. In `Box9.lean`, `HH9.boxOK` and `HH9.box_sound` use
the inclusive lower bound $10^{36}$. In `JBound9.lean`, `HH9.resid9` and
`HH9.jac_approx` use this same hypothesis for the existing field and Jacobian
error budgets. `HH9.transport` consumes these results without a fixed degree.
The analytic lemmas therefore need no change. The full-degree Jacobian,
matrix response and transfer data can be retained provided all checks pass
on the new scalar packets.

The log counts coefficients across all sixteen polynomials. The character
count charges decimal digits, signs and one separator per integer. Neither
measure includes the surrounding Lean declarations or the matrix files.
These measurements do not predict wall-clock savings.

The other commands create separate, previously nonexistent directories of
candidate Lean source files. Pass one or more distinct source indices from
3–6 and 10–19. The generator reads `InitialX7.lean` and `Rows7X.lean` from
the Round 9 kit as templates. The shortened variant changes only `SetX*`
relative to the full-degree comparison. Build each directory separately
using the pinned Round 9 environment, with that directory ahead of the
Round 9 modules on the Lean search path. For source 3 the top module is
`FlightX3`, with the statement `HH9.S3.crossing`. The two directories use
the same module names, so keep their build products separate.

Only kernel checking of the generated declarations can establish these
candidate crossings. In particular the Python pilot alone does not check
packed Lean arithmetic, completed transports, terminal projections or
graph composition. Compare `SetX*`, `RunX*` and `TestX*` compile times
with identical flags and concurrency before estimating any speedup.

For a small, reproducible Lean test, run the following from this kit with
the Lean toolchain on PATH, Mathlib in LEAN_PATH and all Round 9 modules
already compiled in the indicated directory.

```sh
python3 -I pilot/compare10.py ../r9 trial-short trial-full
```

It checks the launch and first block of 16 steps of source 3 in each
representation. It also compiles the next block's data for the boundary
link. The reported child CPU times are machine- and load-dependent. This
partial test supplies no estimate for the entire trajectory.

````

### `pilot/short10.py`

````python
<!-- R10 pilot/short10.py 4174 ec81772b2a96a35b5e96c1e6a8c7f625cab9bd2edf49d87125d9ccecb5c4bbef -->
"""Planning only. Can a shorter scalar certificate pass the same arithmetic tests?

Run python3 -I pilot/short10.py ../r9 formal. Uses the Round 10 packets for 21
and separate proposals for each of the remaining fourteen sources. No
Lean inputs are modified. The counts measure emitted coefficients and decimal
text only, with no timing prediction or claim of additional Lean proofs.
"""
from collections import Counter
from pathlib import Path
import runpy
import sys

old, folder = map(Path, sys.argv[1:])
audit = runpy.run_path(str(Path(__file__).resolve().parents[1]/'num/audit10.py'))
c, scalar, link, decl, need = (audit[k] for k in ('c', 'scalar', 'link', 'declarations', 'require'))
jac = runpy.run_path(str(old/'num/checkj9.py'))
gen = runpy.run_path(str(old/'num/gen9.py'))
D, S = 10**36, 2**220
missing = [*range(3, 7), *range(10, 20)]


def packets(i):
    if i == 21:
        for n, letter in enumerate('ABCDEFGHIJKLMNOP'):
            span = range(16*n, min(16*n+16, 254))
            pkts = decl('PacketTen'+letter, ['p'+str(j) for j in span])
            mats = decl('FrameTen'+letter, ['jj'+str(j) for j in span])
            for j in span:
                y, r, e, *_ = pkts['p'+str(j)]
                yield dict(zip(c['names'], y+r+e, strict=True)), mats['jj'+str(j)]
    else:
        for t in c['trajectory'](i):
            yield t, gen['reducej'](gen['jac'](t), gen['Jmax'])


def shorter(t, j, last):
    # Keep the terminal packet intact, including every nominal-time input.
    # Replace the kth state coefficient by the sum from k onward. At phase
    # one this preserves the exact endpoint. Rates and exponentials do not
    # have endpoint constraints and can simply be truncated.
    if last:
        return t, scalar(t, 10**38, j, True)[1]
    for k in range(1, 37):
        # Fast screening. The field defect at k-1 changes by 16*k times
        # the tail added to the state, since the right side uses no terms
        # of order k there. Check the full residuals on every survivor.
        if any(16*k*D*abs(sum(t[s][k+1:])) > 2*S for s in 'umnh'):
            continue
        z = {s: a[:k]+[sum(a[k:])] if s in 'umnh' else a[:k+1] for s, a in t.items()}
        try:
            score = scalar(z, D, j, False)[1]
        except ArithmeticError:
            continue
        return z, score
    raise ArithmeticError(('no order', j))


def cost(t):
    return Counter(terms=sum(map(len, t.values())),
                   chars=sum(len(str(x))+1 for a in t.values() for x in a))


def run(i):
    flight = list(packets(i))
    before, after, hist = Counter(), Counter(), Counter()
    scores, count, prev = [], 0, None
    for j, (t, J) in enumerate(flight):
        last = j == len(flight)-1
        z, score = shorter(t, j, last)
        need(all(z[k][0] == t[k][0] and sum(z[k]) == sum(t[k]) for k in 'umnh'), 'endpoints')
        if prev is not None:
            link(prev, z)
        prev = z
        scores.append(score)
        near = jac['check_box'](z, j)
        count += len(list(jac['probe'](z, {'J': J}, j, near)))
        before += cost(t)
        after += cost(z)
        hist[len(z['u'])-1] += 1
    need(count == len(flight)*16, 'Jacobian count')
    print('source', i, 'windows', len(flight), 'scalar and Jacobian checks each', count)
    print('degree counts', dict(sorted(hist.items())))
    print('peak scalar budget ppm up', audit['ppm']([max(scores)[0]])[0])
    for key in ('terms', 'chars'):
        print(key, before[key], 'to', after[key], 'savings basis points down',
              (before[key]-after[key])*10000//before[key], flush=True)
    return Counter(windows=len(flight), terms_old=before['terms'], terms_new=after['terms'],
                   chars_old=before['chars'], chars_new=after['chars'])


if __name__ == '__main__':
    run(21)
    total = sum((run(i) for i in missing), Counter())
    print('Remaining sources', len(missing), 'windows', total['windows'],
          'scalar and Jacobian checks each', total['windows']*16)
    for key in ('terms', 'chars'):
        b, a = total[key+'_old'], total[key+'_new']
        print('total', key, b, 'to', a, 'savings basis points down', (b-a)*10000//b)

````

### `pilot/short10.log`

````text
<!-- R10 pilot/short10.log 5235 5722ac5472998a7cc3bb9150d3111e76817985922f02f0e58ed48f9027ea0670 -->
source 21 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 7, 29: 5, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 986580
terms 150368 to 94912 savings basis points down 3688
chars 5293889 to 4511750 savings basis points down 1477
source 3 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 7, 29: 5, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 986578
terms 150368 to 94912 savings basis points down 3688
chars 5293889 to 4511749 savings basis points down 1477
source 4 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 7, 29: 5, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 986509
terms 150368 to 94912 savings basis points down 3688
chars 5293887 to 4511747 savings basis points down 1477
source 5 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 7, 29: 5, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 984235
terms 150368 to 94912 savings basis points down 3688
chars 5293900 to 4511756 savings basis points down 1477
source 6 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 27, 22: 20, 23: 15, 24: 14, 25: 11, 26: 8, 27: 8, 28: 6, 29: 6, 30: 8, 31: 9, 32: 8, 36: 1}
peak scalar budget ppm up 965742
terms 150368 to 94992 savings basis points down 3682
chars 5294282 to 4514286 savings basis points down 1473
source 10 windows 255 scalar and Jacobian checks each 4080
degree counts {18: 36, 19: 45, 20: 33, 21: 27, 22: 20, 23: 14, 24: 15, 25: 10, 26: 10, 27: 6, 28: 7, 29: 7, 30: 7, 31: 9, 32: 8, 36: 1}
peak scalar budget ppm up 984289
terms 150960 to 95344 savings basis points down 3684
chars 5312614 to 4530628 savings basis points down 1471
source 11 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 6, 29: 6, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 993130
terms 150368 to 94928 savings basis points down 3686
chars 5294098 to 4512383 savings basis points down 1476
source 12 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 7, 29: 5, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 973006
terms 150368 to 94912 savings basis points down 3688
chars 5293965 to 4511820 savings basis points down 1477
source 13 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 7, 29: 5, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 982715
terms 150368 to 94912 savings basis points down 3688
chars 5293906 to 4511765 savings basis points down 1477
source 14 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 7, 29: 5, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 985482
terms 150368 to 94912 savings basis points down 3688
chars 5293882 to 4511738 savings basis points down 1477
source 15 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 7, 29: 5, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 986269
terms 150368 to 94912 savings basis points down 3688
chars 5293887 to 4511747 savings basis points down 1477
source 16 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 7, 29: 5, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 986492
terms 150368 to 94912 savings basis points down 3688
chars 5293888 to 4511746 savings basis points down 1477
source 17 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 7, 29: 5, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 986555
terms 150368 to 94912 savings basis points down 3688
chars 5293889 to 4511749 savings basis points down 1477
source 18 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 7, 29: 5, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 986573
terms 150368 to 94912 savings basis points down 3688
chars 5293890 to 4511749 savings basis points down 1477
source 19 windows 254 scalar and Jacobian checks each 4064
degree counts {18: 36, 19: 45, 20: 32, 21: 28, 22: 20, 23: 14, 24: 15, 25: 10, 26: 8, 27: 8, 28: 7, 29: 5, 30: 9, 31: 8, 32: 8, 36: 1}
peak scalar budget ppm up 986578
terms 150368 to 94912 savings basis points down 3688
chars 5293889 to 4511749 savings basis points down 1477
Remaining sources 14 windows 3557 scalar and Jacobian checks each 56912
total terms 2105744 to 1329296 savings basis points down 3687
total chars 74133866 to 63186612 savings basis points down 1476

````

### `pilot/emit10.py`

````python
<!-- R10 pilot/emit10.py 8326 d927cea9030b96b5e6cf9d1ca35f611b524041a6e4bd98082ea1dc988d9ec003 -->
"""Propose standalone Round 9 style Lean flights with shorter scalar packets.

    python3 -I pilot/emit10.py ../r9 formal NEW_DIRECTORY 3 4

Use --baseline before NEW_DIRECTORY for the full degree-36 comparison.
Inputs are the two kit directories used by short10.py. The output directory
must be new to keep existing witnesses intact. Check the resulting modules
with the pinned Lean toolchain and the Round 9 libraries. This script does
not run Lean or establish any new crossing.
"""
import argparse
from pathlib import Path
import re
import runpy
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('r9', type=Path)
parser.add_argument('formal', type=Path)
parser.add_argument('--baseline', action='store_true')
parser.add_argument('directory', type=Path)
parser.add_argument('sources', type=int, nargs='+')
args = parser.parse_args()
sys.argv[1:] = [str(args.r9), str(args.formal)]
pilot = runpy.run_path(str(Path(__file__).with_name('short10.py')))
c, gen, jac, need, audit = (pilot[k] for k in ('c', 'gen', 'jac', 'need', 'audit'))
d = audit['d']
fields = [('jj', 'J', 'PM'), ('ff', 'F', 'PM'), ('mm', 'M', 'IM'),
          ('cc', 'C', 'IM'), ('cp', 'Cp', 'IM'), ('ww', 'W', 'IV'),
          ('ee', 'E', 'IV'), ('ex', 'e', 'IV')]


def br(items):
    return '⟨'+','.join(items)+'⟩'


def vec(items):
    return '!['+','.join(items)+']'


def show(x, depth):
    if depth:
        return vec(show(y, depth-1) for y in x)
    return str(x).replace(' ', '')


def pack(t, exponent):
    rows = [show(t[k], 0) for k in c['names']]
    ones = '⟨1,1,1,1⟩'
    return br([br(rows[:4]), br(rows[4:10]), br(rows[10:]), ones, ones, '10^'+str(exponent)])


def frame(w):
    return [w[k] for k in ('V', 'D', 'R', 'r')]


def show_frame(w):
    return br(show(y, k) for y, k in zip(frame(w), (2, 2, 1, 1), strict=True))


def write(module, lines):
    with (args.directory/(module+'.lean')).open('x', encoding='utf-8') as f:
        f.write('\n'.join(lines)+'\n')


def bookends(i, length, rows, end, letter):
    # Reuse the two algebraic proofs, specialized to the new chart and final
    # frame. Derive strict caps and clock from the unrounded rational costs.
    suffix = str(i)+letter
    initial = (args.r9/'formal/InitialX7.lean').read_text().replace('7', str(i))
    write('InitialX'+str(i), initial.splitlines())
    data = {'fr0': frame(rows[0]['frame']), 'fr'+str(length): frame(rows[-1]['next'])}
    caps, _, clock = d['ends'](data, length, audit['tilt'][i], d['scale'](end['speedN'], 10**10))
    ppm = [x*10**6//1+1 for x in caps]
    radius = clock*10**12//1+1
    need(all(b <= a*10**6 for a, b in zip(audit['limit'], ppm, strict=True)), 'cap')
    proof = (args.r9/'formal/Rows7X.lean').read_text()
    proof = proof.replace('import Speed9', 'import Clock9\nimport SetX'+suffix)
    proof = proof.replace('RawX7S', 'RawX'+suffix).replace('HH9.S7', 'HH9.S'+str(i))
    proof = proof.replace('fr294', 'fr'+str(length))
    header = [f"def speedN : HH8.IV := {show(end['speedN'], 1)}",
              'def cap : V3 := '+vec(f'{x}/10^6' for x in ppm),
              'set_option maxRecDepth 20000', 'set_option maxHeartbeats 0',
              f'theorem arrival_checked : arrivalOK {i} {i+1} {length-1} p{length-1} '
              f'fr{length} speedN = true := by decide +kernel',
              f'theorem clock_checked : clockOK fr{length} speedN {radius} = true := by decide +kernel']
    proof, n = re.subn(r'^def cap : V3 := .+$', '\n'.join(header), proof, flags=re.M)
    need(n == 1, 'Rows7X template')
    write('Rows'+str(i)+'X', proof.splitlines())
    return f'Result {i} {i+1} cap {radius}'


def flight(i):
    # Generate all matrix inputs from the original unshortened tables.
    # No regeneration from a shortened table is needed or intended.
    tables = list(c['trajectory'](i))
    rows, end = gen['generate'](tables, i, c['tr'])
    length = len(rows)
    letters = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'[:(length+15)//16]
    result = bookends(i, length, rows, end, letters[-1])
    ns, close = f'namespace HH9.S{i}', f'end HH9.S{i}'
    options = ['set_option maxHeartbeats 0', 'set_option maxRecDepth 20000']
    proof = [f'import InitialX{i}']+[f'import ChainX{i}{a}' for a in letters]+[
        '', ns, f'theorem certificate : {result} := by', '  have h0 := initial']
    prev = None
    for n, a in enumerate(letters):
        lo, hi = 16*n, min(16*(n+1), length)
        last = hi == length
        tag = str(i)+a
        packets = ['import Packet', ns, 'open HHTrial']
        raw = ['import Polys8', 'import Wrap8', ns, 'open HH8']
        scalar = ['import Audit9', 'import AnTrial', 'import LocalCore8', 'import SetX'+tag]
        matrix = ['import JCode8', 'import Box9', 'import End9', 'import RawX'+tag, 'import SetX'+tag]
        chain = ['import RunX'+tag, 'import TestX'+tag]
        if last:
            chain += ['import Finish9', f'import Rows{i}X']
            proof.append(f'  exact block{a} h{lo}')
        else:
            scalar.append(f'import SetX{i}{letters[n+1]}')
            matrix.append(f'import RawX{i}{letters[n+1]}')
            chain.append('import Transport9')
            proof.append(f'  have h{hi} := block{a} h{lo}')
        scalar += [ns, 'open HHTrial']+options
        matrix += [ns, 'open HH8']+options
        goal = result if last else f'Active {i} {hi} p{hi} fr{hi}'
        chain += ['', ns, 'set_option maxHeartbeats 2000000', 'set_option maxRecDepth 20000', '',
                  f'theorem block{a} (h{lo} : Active {i} {lo} p{lo} fr{lo}) : {goal} := by']
        for j in range(lo, hi):
            terminal = j+1 == length
            z = tables[j] if args.baseline else pilot['shorter'](tables[j], j, terminal)[0]
            exponent = 38 if terminal or args.baseline else 36
            if prev is not None:
                pilot['link'](prev, z)
            prev = z
            row = rows[j]
            near = jac['check_box'](z, j)
            need(len(list(jac['probe'](z, row, j, near))) == 16, 'Jacobian')
            packets.append(f'def p{j} : Packet := {pack(z, exponent)}')
            raw.append(f"def fr{j} : Frame := {show_frame(row['frame'])}")
            for key, field, tp in fields:
                raw.append(f'def {key}{j} : {tp} := {show(row[field], 1 if tp=="IV" else 2)}')
            check = ' = true := by decide +kernel'
            scalar += [f'theorem au{j} : HH9.audit p{j}'+check,
                       f'theorem an{j} : anOK p{j}.y.u p{j}.e.an p{j}.r.an p{j}.D'+check]
            matrix += [f'theorem jac{j} : jOK p{j} jj{j} (nearN p{j})'+check,
                       f'theorem bx{j} : HH9.boxOK p{j}'+check,
                       f'theorem ctl{j} : HH9.control {i} {j} {str(terminal).lower()} fr{j} fr{j+1} '
                       +' '.join(key+str(j) for key, _, _ in fields)+check]
            terms = f'h{j} au{j} an{j} bx{j} jac{j} ctl{j}'
            if terminal:
                raw.append(f"def fr{length} : Frame := {show_frame(row['next'])}")
                chain.append('  exact HH9.finish (by norm_num [HH26.Valid]) '+terms
                             +' arrival_checked clock_checked terminalOK rows')
            else:
                scalar += [f'theorem ln{j} : HH8.linkOK p{j} p{j+1}'+check,
                           f'theorem side{j} : HHTransit.valid {j} p{j}'+check]
                chain.append(f'  have h{j+1} : Active {i} {j+1} p{j+1} fr{j+1} := '
                             f'HH9.carry {terms} ln{j} side{j}')
        if not last:
            chain.append(f'  exact h{hi}')
        for key, body in [('Set', packets), ('Raw', raw), ('Run', scalar), ('Test', matrix)]:
            write(key+'X'+tag, body+[close])
        write('ChainX'+tag, chain+[close, f'#print axioms HH9.S{i}.block{a}'])
    write('FlightX'+str(i), proof+['', f'theorem crossing : HH26.TiltedEdge {i} {i+1} := certificate.edge',
                                  close, f'#print axioms HH9.S{i}.certificate', f'#print axioms HH9.S{i}.crossing'])
    print('Proposed source', i, 'windows', length, 'goal', result, flush=True)


if __name__ == '__main__':
    need(set(args.sources) <= set(pilot['missing']) and len(set(args.sources)) == len(args.sources),
         'specify distinct remaining sources')
    args.directory.mkdir()
    for i in args.sources:
        flight(i)

````

### `pilot/compare10.py`

````python
<!-- R10 pilot/compare10.py 1333 3c252c694ab4c0bb5f6d877c0364796d5fc87d8bf44d001eee89e171f4488750 -->
"""Smoke-test both representations at the first 16 steps of source 3.
Run with the pinned Lean environment, an already compiled Round 9 kit
and the two *separate* directories generated in pilot/README.md.
"""
from pathlib import Path
import os, resource, subprocess, sys
old,short,full = (Path(p).resolve() for p in sys.argv[1:])
if len({old,short,full})!=3: raise ValueError('directories must be different')
def cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime+r.ru_stime
def record(path,m):
    env = dict(os.environ)
    env.update(LEAN_NUM_THREADS='1',MIMALLOC_PURGE_DELAY='1',
               LEAN_PATH=os.pathsep.join((str(path),str(old/'formal'),env['LEAN_PATH'])))
    t = cpu()
    subprocess.run(['lean','-j1','-s65536','-DElab.async=false','-DwarningAsError=true',
                    '-o',m+'.olean',m+'.lean'],cwd=path,env=env,check=True)
    dt = cpu()-t
    print('short' if path==short else 'full',m,round(dt,3),'CPU seconds',flush=True)
    return dt
totals = {full:0.,short:0.}
for i,m in enumerate(('SetX3A','SetX3B','RawX3A','RawX3B','RunX3A','TestX3A','ChainX3A','InitialX3')):
    for p in ((short,full) if i%2==0 else (full,short)):
        totals[p]+=record(p,m)
print('PASS first 16 windows only, CPU seconds full',round(totals[full],3),
      'short',round(totals[short],3))

````

### `ten.sha256`

````text
<!-- R10 ten.sha256 14381 0233c06e2594752661cfe2d57f11048fb360d3aeb3d298618d9c06a078123f8b -->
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
8107779c9918dc68c612f4d721cce55775fe7c39365107040e92d8020cd98395  formal/BundleTen.lean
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
d77f201d9c6ef30518b0efb55d902c10ec65cfa23568052aed61b4fc555246c3  formal/CommonTen.lean
f4f713fca5f296e41bb95f44d437056306b035d031f0850d7230dc7804e8a5ba  formal/CountTen.lean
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
093c67d15816548a1e7d0a0b797ca1d5a5a23469b7188a23c40cf235d40fca2a  formal/DirectTen.lean
76a9cd94d6f8f7d8803b7e829654cc4fd3dfe549bc2b4fc0f7f08fe2422634f4  formal/DynamicsTen.lean
f672fb9ba043cbfa51b0145535914fe72269a6fe340291259f308aaf0074f94d  formal/EscapeTen.lean
014198cca8563274cd58bb69a0a9b08bf11755eabd3980c29073375c439a5625  formal/FlightTen0.lean
6f6a48cad5becf4a888517034b6bd2cdd5d3da9dfd4469ae419847c7bfb04391  formal/FlightTen1.lean
42cbfeb461c01a30397f7c98d93b2ff0c6ae12181f9e40ca75b42b52628200a7  formal/FlightTen2.lean
6ba887c8f4efd47e134a9988bc55836743a946eab48a7a499688a903631c00c8  formal/FlightTen20.lean
660aa950200a04977044450658394ae09e8490340ab3513a5c136a70eacd6cc0  formal/FlightTen21.lean
eafe693be733adc4c7b9e61e1d5410b62cf0450c75d49ccd8716dbd523f5313f  formal/FlightTen22.lean
04ee002950ffb199a650bcc84984c87e7057b07b6e50851df3d1fce43f27c27b  formal/FlightTen23.lean
23537d62f53ae1e490492c4f1b6004c421cc45031a0fa6ba460c6704ba590e84  formal/FlightTen24.lean
bd62215442a9c81ffb3c2ea701595e086c906f8d18ef8c87509ab5a5fb6019d1  formal/FlightTen25.lean
b056e92bdee7ca596b248dbec028fd32fa0866c1259fd9f674e004789419841c  formal/FlowInstabilityTen.lean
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
0bec4f0d8a84c41ae50310c3eac9d481d448720914227607d162c9e2e6c79beb  formal/GraphBaseTen.lean
2754ac5590185b3c9513dc8e207544de7a4e7dda6338bf9c7b55a94e2d2cac82  formal/GraphTen.lean
20d5c71fcd16e1bed6ea62af1afd063d9b86a10485d2cac6edc342881d0a6529  formal/HistoryTen.lean
0973090e3a7a581be10b5c9a376246992595aa3c367d112c145624c4253d2548  formal/InstabilityTen.lean
967b93e1a4290955b47820b6e5b6929d0ed00919bd8e2120f35a27e0a83f6c4a  formal/LoopTen.lean
9deb7b184f514a9b6082f45ce0782865699894773cefa21b686ae60c9df79fae  formal/MeshTen.lean
7b7ed630816ff636b9723ed2ec48301671bdb796617c4d8913d9b8d347fc3079  formal/MirandaTen.lean
581c047f3947f84edd60d0714b3c2f53302bda831f4dd6995a62a5cb18cf3300  formal/OrbitTen.lean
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
e6ed6f87bb6cda9a4ebc83aed19184c2d4d71bfa91d762631a91f253acf2d097  formal/PeriodicTen.lean
05397d120ffab9796dc0ad86f4953a77d02e0fc54b96395c81353d80a6487af2  formal/PrefixTen.lean
3abc5c8a61c8c95c6d54acdad6895cc44eddc64f1c26c61e4ea6ccf50f4c92b7  formal/RoundTen.lean
e6999b8b37771c5baccb4194ae0023531760c402f1617b16cd30e28f9f659136  formal/RouteTen.lean
fb4e372c5fbca57324bd06b86df7e63d02b903b4ed21b2c08e778ce79a4491aa  formal/RowsTen0.lean
7b5c76f92b761380cd2040ae7c27f71487aa985ad08ac54812c03b610df75031  formal/RowsTen1.lean
5ad2173601f64721a5e59f2d2f79d548ee79aba318a62053b29fbfe2d26689bb  formal/RowsTen2.lean
83a856fe4fdefd2c7107518d458a334e0cc22de680466a0d00ea3efc178ca780  formal/RowsTen20.lean
4d02ff25b1aa6023d4a1592e1f60f6077dd9fc1cc21cc27cc5022cf960d5a21f  formal/RowsTen21.lean
57e33bdd17e28379aafbd528bf0da60a1e76dd29e3c4a1617c0e57d7b828fcf0  formal/RowsTen22.lean
047420f0ae509602d8fef45c049cda9334a3ff861fe50b8ca435fb08af7f79f0  formal/RowsTen23.lean
0893e55ca8586ddb9a50f8d1c03be63e1f474df8f1110af50226e2262314c5a0  formal/RowsTen24.lean
aacf34809677e38b46676b1d7095a58450b2ed6fee7cd99eac1c12201880ab0b  formal/RowsTen25.lean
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
78b74b904277cb565dd53b70cbd8f3bcb62d6162b6da8a9dcc8dd2c0b4f1b0d2  formal/StressTen.lean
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
f53e3a0b8a0bae69932df9a27e64eb1754f3beba8271d7345809d4b2653fa18c  formal/TimingAllTen.lean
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

````

### `source.sha256`

````text
<!-- R10 source.sha256 3360 050136140bbaac15e99388d1a64f53756a8ba346216b76c840d3efc04237cbab -->
2728710b1f3d9d8940579de5fd39b30edcb287044fd3674bfcf711fcb3876d0f  arrival10.py
5fbb9ce5adb6fcb0560fc2f0d112aa2197411cbf16946e21951cb42a1b1cc1bf  check10.py
2092bf1b52a94bbcceab26dd1db3a2a45fe46d45d00ca4155231a765d6a7c489  formal/ArrivalTenCore.lean
8107779c9918dc68c612f4d721cce55775fe7c39365107040e92d8020cd98395  formal/BundleTen.lean
f4f713fca5f296e41bb95f44d437056306b035d031f0850d7230dc7804e8a5ba  formal/CountTen.lean
c359c461816e1a3fd43b9854bf0640252f4419af88632065e2e643c75c3b8034  formal/CubeTen.lean
c48bae7a15b843b211b10000ac43afcdcfb43d75eb4242e93226f3cb893fd4d4  formal/CycleTen.lean
093c67d15816548a1e7d0a0b797ca1d5a5a23469b7188a23c40cf235d40fca2a  formal/DirectTen.lean
76a9cd94d6f8f7d8803b7e829654cc4fd3dfe549bc2b4fc0f7f08fe2422634f4  formal/DynamicsTen.lean
f672fb9ba043cbfa51b0145535914fe72269a6fe340291259f308aaf0074f94d  formal/EscapeTen.lean
b056e92bdee7ca596b248dbec028fd32fa0866c1259fd9f674e004789419841c  formal/FlowInstabilityTen.lean
ff8a674a5de940fcfa9f404706c083b8e5a59e25740babc1d3e1b4a6ae47a3a5  formal/GapTen.lean
0bec4f0d8a84c41ae50310c3eac9d481d448720914227607d162c9e2e6c79beb  formal/GraphBaseTen.lean
2754ac5590185b3c9513dc8e207544de7a4e7dda6338bf9c7b55a94e2d2cac82  formal/GraphTen.lean
20d5c71fcd16e1bed6ea62af1afd063d9b86a10485d2cac6edc342881d0a6529  formal/HistoryTen.lean
0973090e3a7a581be10b5c9a376246992595aa3c367d112c145624c4253d2548  formal/InstabilityTen.lean
967b93e1a4290955b47820b6e5b6929d0ed00919bd8e2120f35a27e0a83f6c4a  formal/LoopTen.lean
9deb7b184f514a9b6082f45ce0782865699894773cefa21b686ae60c9df79fae  formal/MeshTen.lean
7b7ed630816ff636b9723ed2ec48301671bdb796617c4d8913d9b8d347fc3079  formal/MirandaTen.lean
581c047f3947f84edd60d0714b3c2f53302bda831f4dd6995a62a5cb18cf3300  formal/OrbitTen.lean
e6ed6f87bb6cda9a4ebc83aed19184c2d4d71bfa91d762631a91f253acf2d097  formal/PeriodicTen.lean
3abc5c8a61c8c95c6d54acdad6895cc44eddc64f1c26c61e4ea6ccf50f4c92b7  formal/RoundTen.lean
e6999b8b37771c5baccb4194ae0023531760c402f1617b16cd30e28f9f659136  formal/RouteTen.lean
78b74b904277cb565dd53b70cbd8f3bcb62d6162b6da8a9dcc8dd2c0b4f1b0d2  formal/StressTen.lean
f53e3a0b8a0bae69932df9a27e64eb1754f3beba8271d7345809d4b2653fa18c  formal/TimingAllTen.lean
623e41c4d80779431110ae98f2d933fdb1c89baf7d4398a4f164434cd8186edc  formal/TimingOrbitTen.lean
fece5de2796b7bcf0b7a7661dc11b7e12ac417a644878cd4ec7984f30dfcd437  formal/TimingRouteTen.lean
77124907e44fdab94ab4c972e08af3d25f18340fb56d57b8b7358847e1eda11a  formal/TimingTen.lean
9bd8e045698f5673f7cc6115bc9965e81ee71f38392ad84b06ab2a2d2f017cb4  generate10.py
c47b7795cddac47212580003ca73d1d31f94079455499a99ccd8f0b8a30a5b48  launch10.py
361c6b2c95bc623046d9fe403ffa86dc4a918741a9ed1036f51b134361831cf1  num/audit10.log
7c2814c11f9cf6645488b9f490886c7b873367b3aec3cfc91aae00cf95379b03  num/audit10.py
a0cb2eea58951e31841ae91c7429e2ad5f94208c5360496703590e4bda79d2a9  pilot/README.md
3c252c694ab4c0bb5f6d877c0364796d5fc87d8bf44d001eee89e171f4488750  pilot/compare10.py
d927cea9030b96b5e6cf9d1ca35f611b524041a6e4bd98082ea1dc988d9ec003  pilot/emit10.py
5722ac5472998a7cc3bb9150d3111e76817985922f02f0e58ed48f9027ea0670  pilot/short10.log
ec81772b2a96a35b5e96c1e6a8c7f625cab9bd2edf49d87125d9ccecb5c4bbef  pilot/short10.py
14180bdf4c62d3ed286114266ee0c9e80e092d612b7928ef9ad4c09ed9abc714  rows10.py
0233c06e2594752661cfe2d57f11048fb360d3aeb3d298618d9c06a078123f8b  ten.sha256

````

