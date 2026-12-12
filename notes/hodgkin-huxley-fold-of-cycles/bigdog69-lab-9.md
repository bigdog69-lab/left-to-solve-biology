# Three consecutive Hodgkin–Huxley returns and a reusable strip proof in Lean

**Progress on the chaos stretch goal.** The new calculations prove both $7\to8$ and $8\to9$ in the 26-region graph of [#297](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/297). Together with $9\to10$ from [#304](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/304), they give an actual three-return passage for the 1952 space-clamped equations. The central result, `HH9.physical_passage`, has no missing covering or numerical hypotheses. The graph still needs 24 edges. Positive entropy remains conditional. The main fold-of-cycles question near 6.26 is separate.

## What the passage establishes

Fix $J_0=78575827403/10^{10}$ µA/cm², with leak reversal 10.613 mV. Use the physical flow of [#292](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/292). A return is the first upward crossing of $u=9/2$ mV after launch. At every strictly earlier positive-time section contact the velocity of $u$ is strictly negative. The same trajectory makes all three returns.

1. On any continuous path joining the two marked faces of tilted patch 7, some subpath passes through patches 8 and 9 and crosses patch 10 between its marked faces. The intermediate states are the successive first returns. The three edge proofs alone would not justify taking three unrelated launches. `HH9.join` restricts the original path at each step and tracks the cumulative time on that original orbit.
2. Fix the two transverse input coordinates $b,c$ arbitrarily in $[-1,1]$. An interval of starting coordinates $\nu$ follows the route and reaches **every** prescribed final tilted level in $[-1,1]$. The input interval can depend on $b,c$ and the current. One positive lower bound for its width works for all of them. No uniqueness or surjectivity onto the full three-dimensional box is asserted.
3. These statements hold on a common closed interval $|J-J_0|\le\delta$ with $\delta>0$. The set of successful current and launch pairs is compact. On this set all visit states and elapsed times vary continuously, the cumulative times give the physical flow states, and the map to each pair of current and visit state is a homeomorphism onto its image. The interval width and current radius are existential. Every such three-return passage takes strictly between **50.667958014 and 50.667958045 ms**.
4. At $J_0$, `HH9.exact_route` gives existence for each $b,c$ and terminal level. `HH9.sharp_route` bounds every launch that stays on the route. It must satisfy $|\nu_7|<0.188282$, $|\nu_8|<0.072923$ and $|\nu_9|<0.27$ at the successive source patches. These conditions are necessary. Its total time differs from $T_7+T_8+T_9$ by less than **8.340 ps** in the equations.

## Exact local bounds

See `formal/RoundNine.lean`, `formal/Route9.lean` and `formal/Join9.lean`. The exact centers and gate basis come from `Vertices.lean`. Write $q=(\nu,b,c)\in[-1,1]^3$. A launch in patch $i$ has ordinary chart coordinates $(a,b,c)$, where $10^{12}a$ is the indicated linear expression.

| Patch | $10^{12}a$ | Numerator $d_i$ of the time proposal |
|---|---|---:|
| 7 | $-719280858\nu+58762684960 b+31933383 c$ | 18345191915479643520839039 |
| 8 | $37020919177\nu-138241316759 b+7216807333 c$ | 16342832979398501281422795 |
| 9 | $41987095352\nu-43825190561 b+2330558251 c$ | 15979933134836772223501442 |

Here $T_i=2^{-118}\lfloor 2^{118}d_i/10^{24}\rfloor$ ms. Write $(a',b',c')$ for the extended ordinary coordinates in the target chart at the true hit, and $t$ for the elapsed time. All bounds below are strict and uniform over the **whole closed input cube** at $J_0$. Decimals denote exact rationals. A picosecond is $10^{-9}$ ms.

| Source and target | Windows | Absolute error in $a'-3\nu/2$ | Absolute $b'$ | Absolute $c'$ | Absolute $t-T_i$ in ps |
|---|---:|---:|---:|---:|---:|
| 7 → 8 | 294 | 0.184863 | 0.437284 | 0.012240 | 2.908 |
| 8 → 9 | 262 | 0.044225 | 0.528083 | 0.012261 | 3.410 |
| 9 → 10, previous proof | 256 | 0.353011 | 0.355459 | 0.108519 | 2.022 |

The thresholds in `HH26.TiltedEdge` are $1/2,1,1$ and $\eta=500\cdot2^{-118}\lfloor 2^{118}/10^{11}\rfloor$ ms. Thus the two marked launch faces return beyond opposite ordinary faces. Some launches miss the target patch. The path argument selects the ones that cross.

## Where the new estimates matter

The earlier proof followed one specific flight. `HH9.start`, `HH9.carry` and `HH9.finish` accept arbitrary valid source and target indices and an arbitrary final window index. They preserve a single real launch parameter throughout. Local transfers, error tubes and section tests cover every intermediate time, including the last fractional step. The inputs are proposed integers. Lean checks them by kernel reduction and proves how they bound solutions of the differential equation.

* Each window is $1/16$ ms with reference polynomials of degree at most 36. The analytic estimates now allow $u$ up to 16, $m$ up to 0.26 and $n$ up to 0.51. Seven windows on the longer flight, indices 181 through 187, use a residual allowance $10^{-37}$ in place of $10^{-38}$. The generalized rate bound justifies the changed denominator. The removable singularity at $u=10$ is handled on both passages through it in each flight.
* On $7\to8$, keeping only componentwise residuals in the **last** projection gives a triangle estimate whose residual term alone exceeds 12, 1 and 4 in the three rows (`HH9.S7.box_costs`). These numbers measure the cost of the estimate. They give no lower bounds on physical errors. The proof keeps the signed residual projections as well. It evaluates a projection row using its scaled signed row and charges the exact discrepancy to the physical residuals. The row annihilates the nominal velocity, so the common time displacement cancels before taking absolute values. This is why the first certified bound can be below 0.185 despite the loose estimate exceeding 12.
* At the true return the voltage is exactly $9/2$. Using that row separately bounds the clock. Each of the three local time bounds concerns the very hit used for the chart estimate. Their sum gives the sharper passage bound.

## Generalization and remaining obligations

`HH9.join` works on **any finite itinerary** with a proof for each edge. It gives a current interval and uniform launch width for that itinerary. The argument for arbitrarily long words uses a separate common interval for the finitely many graph edges.

The graph comprises $0\to1\to\cdots\to25\to0$ and $0\to0$. `HH9.conditional` takes exactly the remaining 24 covering estimates. `HH9.from_flights` reduces them to 23 successor flights. A single $0\to1$ proof with bounds at most $(0.47,0.95,0.999)$ also suffices for $0\to0$ by exact translation of the target chart (`HH9.self_from_margin`).

**Conditional consequence.** Given those hypotheses at $J_0$, the return map at every current in one neighborhood has a compact invariant set on which it is a homeomorphism, the return times lie between 15 and 19 ms and return-map entropy is at least $\log(1.097561494232327)$. In addition its 26th iterate admits the full two-sided binary shift as a continuous factor. Read whether the orbit is in patch 7 at returns $26k+7$, $k\in\mathbb Z$. Separation makes the marker continuous on the invariant set. The graph itineraries realize every binary sequence. The coding map need not be injective. See `RobustGraph9.lean` and `BinaryFactor9.lean`.

## Preparatory work for the other flights

The ordinary-integer pilot in `num/plan9.py` reports no flags over 5,843 windows for the other 23 sources. The largest rounded-up proposal bounds are $(0.042640,0.297491,0.012202)$ with clock error at most 1.808 ps. The optional generator `expand9.py` writes candidate Lean modules in a new directory, including a proposed final assembly when all 23 are selected. These numbers and generated candidates **do not discharge** any of the 23 hypotheses.

A second experiment shares the first 253 windows of one enlarged enclosure based on source 21 across sources 20 through 25 and 0 through 2. The nine terminal evaluations differ. Including the loop, the worst rounded-up bounds in this pilot are $(0.493036,0.351861,0.006570)$ for ten proposed edges. This would reduce 5,843 windows to 3,811 distinct windows plus eight extra endpoint evaluations. The small first-coordinate slack makes a full formal check important.

The reusable theorems in `SharedFlight9.lean`, `SharedHit9.lean`, `SharedRows9.lean` and `SharedEnd9.lean` justify the mathematical steps of this alternative under explicit hypotheses. An affine map $h+Lq$ embeds each source in a common parameter cube. Every full step propagates the same parameters. The final estimate combines the reference offset and propagated shift before projection, compares against the original $q$, and uses a sharpened time bound of 2 ps. The pilot's specific embeddings, enclosures and endpoints still require Lean instances. The independent-flight generator is a separate option.

## Credits

The chart is adapted from [Chase Hendrick's hh-dynamics](https://github.com/ChaseHendrick/hh-dynamics/tree/7c19e93d2c24bfd289e62b82dcbe0047a17dfe5e), copyright 2026 Chase Hendrick, Apache-2.0. The kit includes the license and notice in `full/NOTICE.txt`. Numerical and graph work builds on [#287](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/287), [#292](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/292), [#297](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/297) and [#304](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/304).

## Reproduction

Use Python 3.12 (standard library), Lean 4.33.1 and a built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`. Inspect the scripts before running them. Set `KIT` to the absolute path of a clean extracted kit. Run these commands from the pinned Mathlib checkout.

```sh
python3 -I "$KIT/regenerate.py"
lake env python3 -I "$KIT/check.py"
```

The first command regenerates 281 Lean files and five JSON files. It checks all 440 Lean files and all five numerical inputs against `proofs.sha256`. The second compiles the full dependency graph with warnings as errors, prints the theorem and axiom reports and replays declarations with `leanchecker`. Only the usual `propext`, `Classical.choice` and `Quot.sound` occur in the nine final reports. Neither a Python result nor a floating-point evaluation enters as an axiom. This is a substantial build. The default is two workers. Use `JOBS=1` to reduce memory or `--resume` to continue an interrupted local build. See `imports.txt` for direct Mathlib imports.

The three audits below check the proposed numerical data independently of Lean's packed reductions. Run them after regeneration.

```sh
cd "$KIT"
python3 -I num/scalar9.py formal numeric/centers.py
python3 -I num/checkj9.py numeric/centers.py num 7 8
python3 -I num/control9.py formal 7 8
```

Compare with `num/scalar9.log`, `num/checkj9.log` and `num/control9.log`. Each audit covers 8,896 scalar, Jacobian or response-matrix residuals across 556 windows. The latter two additionally reject 20 altered inputs in total. They check different links in the same calculation and share the proposed witnesses. Their scope is narrower than the differential-equation proof.

### Optional experiments outside the theorem

From `KIT`, choose a new directory for `PILOT`. The source order below reproduces the planning log. The last scan tests the specific scaling procedure in the shared-flight experiment. Its exclusions do not rule out other enclosures.

```sh
mkdir "$PILOT"
set -- 0 25 6 10 1 2 3 4 5 11 12 13 14 15 16 17 18 19 20 21 22 23 24
python3 -I num/gen9.py --write numeric/centers.py "$PILOT" "$@"
python3 -I num/plan9.py numeric/centers.py num/scalar9.py "$PILOT" "$@"
python3 -I num/bundle9.py numeric/centers.py num/scalar9.py "$PILOT"
python3 -I num/sweep9.py numeric/centers.py "$PILOT"
```

To prepare the proposed $0\to1$ and $0\to0$ proofs, set `OUT` to a new absolute path and run `python3 -I "$KIT/expand9.py" "$OUT" 0`. Passing `all` instead of `0` emits candidates for all remaining sources and the final assembly. An existing pilot directory can be supplied with `--witness-dir "$PILOT"`. Inspect the generated source and run `lake env python3 -I "$OUT/check.py"` from Mathlib. These extra modules are outside the 440-file proof. In particular the generated declaration `expanded_chaos` is a proposed proof target that still needs verification.

As a check of the generator, Lean accepted the isolated launch of source 0 and the final-window arrival, clock and signed-row tests for sources 0 and 10. The latter had the largest individual successor proposal bounds in the pilot. These tests use the proposed incoming frame at the last window. They give no proof that the physical orbit has reached that frame. For those checks after building the kit, generate sources 0 and 10 together, then run the following from a shell with the pinned Mathlib environment available.

```sh
export LEAN_PATH="$OUT/formal:$KIT/formal:$LEAN_PATH"
cd "$OUT/formal"
for m in SetX0P RawX0P ExtraX0 SetX0A RawX0A InitialX0 SetX10P RawX10P ExtraX10
do
    lean -j1 -s65536 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
```

## Extracting the review kit

Save [the pinned Round 5 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/57fc0f28c803768bbd9a9071d11a893dcdf441b5/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-5.md), [the pinned Round 6 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/1241da58bc56a90627db06f5f3de34b2fa7adf78/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-6.md), [the pinned Round 7 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/1c5af8d6cbe328bd1e90af3365bce68b824b5a3c/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-7.md), [the pinned Round 8 note](https://raw.githubusercontent.com/bigdog69-lab/left-to-solve-biology/e96d60d22f869cca08f6cd73df36adb7f13c6837/notes/hodgkin-huxley-fold-of-cycles/bigdog69-lab-8.md) and this raw file as `R5.md`, `R6.md`, `R7.md`, `R8.md` and `R9.md`, preserving UTF-8 bytes. Save the following script as `extract.py`. Run `python3 -I extract.py R5.md R6.md R7.md R8.md R9.md kit`. It checks the four earlier notes against pinned hashes and extracts 119 non-generated Lean sources, the chart notice and auxiliary files from them. Inspect the extracted source and use the resulting directory as `KIT` above. Both extraction and regeneration work offline.

```python
"""Extract and checksum the review bundle without running any supplied program."""
from pathlib import Path
from hashlib import sha256
import re, sys
r5,r6,r7,r8,r9,root = map(Path,sys.argv[1:])
sha = lambda buf: sha256(buf).hexdigest()
pins = ('603d1028b056e4e4e1fabbe281200d9aeb03ec903a79d240c785198239c5d3e5',
        'f46e9924a125bdb25206f5f6f343899bda80c8d855bfae991e3f534f5eb6a554',
        '4a1d31ecc7e0f1dd30f469fc9b807f1acbf435704dc6a983109eb6485a8e81ca',
        '30dac0563819a6f5fd28123cf6ae146b033414b5ddfd7bd7d8046b0e7e8d7644')
if (sha(r5.read_bytes()),sha(r6.read_bytes()),sha(r7.read_bytes()),sha(r8.read_bytes())) != pins:
    raise ValueError('check earlier raw note versions')
root.mkdir()
def read(path,tag):
    data = path.read_bytes()
    rx = rb'(?m)^<!-- R'+tag+rb' ((?:[a-z]+/)?[A-Za-z0-9_][A-Za-z0-9_.-]*) (\d+) ([0-9a-f]{64}) -->\n'
    for m in re.finditer(rx,data):
        buf = data[m.end():m.end()+int(m[2])]
        name = m[1].decode()
        if sha(buf) != m[3].decode():
            raise ValueError(name)
        yield name,buf
def put(name,buf):
    path=root/name
    path.parent.mkdir(exist_ok=True)
    with path.open('xb') as f:
        f.write(buf)
for name,buf in read(r9,b'9'):
    put(name,buf)
wanted=set((root/'prior.txt').read_text().split())
expected={name:val for val,name in (line.split() for line in (root/'source.sha256').read_text().splitlines())}
for path,tag in [(r5,b'5'),(r6,b'6'),(r7,b'7'),(r8,b'8')]:
    for name,buf in read(path,tag):
        if name in wanted and sha(buf)==expected[name]:
            put(name,buf)
            wanted.remove(name)
if wanted:
    raise ValueError(wanted)
for line in (root/'source.sha256').read_text().splitlines():
    val,name=line.split()
    if not re.fullmatch(r'(?:[a-z]+/)?[A-Za-z0-9_][A-Za-z0-9_.-]*',name):
        raise ValueError(name)
    if sha((root/name).read_bytes())!=val:
        raise ValueError(name)
print('Checksums match. Inspect source, then run regenerate.py inside',root)

```

## Source appendix

### `formal/RoundNine.lean`

````lean
<!-- R9 formal/RoundNine.lean 2805 b6e22416133b8d18026a0576b2e9366526df0b119cdaafeea6fc3b1134bf6080 -->
import SharedEnd9
import FlightX7
import FlightX8
import Route9
import Stress9
import Reduction9
import BinaryFactor9

/-!
# The physical route from 7 through 8 and 9 to 10

Everything through exact_route below is unconditional. The last two
theorems state explicitly what the remaining covering checks would imply.
-/
noncomputable section
namespace HH9
open HH26 HH8 HHSection HHHit

theorem verified :
    TiltedEdge 7 8 ∧ TiltedEdge 8 9 ∧ TiltedEdge 9 10 :=
  ⟨S7.crossing,S8.crossing,HH8.strip9⟩

theorem full7 : Result 7 8 S7.cap 2908 := S7.certificate
theorem full8 : Result 8 9 S8.cap 3410 := S8.certificate

/-- Every continuous input path crossing 7 has a subpath carried through
all intermediate strips and across 10. All stated intermediate visits
are at the first upward return, at a single shared current. -/
theorem passage : Joined itinerary 3 := join_three verified.1 verified.2.1 verified.2.2

theorem physical_passage :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ follows itinerary 3 δ ∧ History itinerary 3 δ ∧
    ∀ z ∈ stays itinerary 3 δ,
      50667958014/10^9 < totalTime 3 z ∧ totalTime 3 z < 50667958045/10^9 := by
  obtain ⟨δ,d,m,f,h⟩ := passage
  exact ⟨δ,d,m,f,h,fun _ hz => elapsed_three h hz⟩

/-- At J0 every actual launch following this route satisfies the sharper
bounds, including the combined time bound in SharpPath. -/
theorem sharp_route {x : State} (h : Follows3 x) : SharpPath x :=
  three_precision full7 full8 h

/-- Fix both transverse input coordinates and prescribe any terminal
level. A single physical orbit makes all three first returns. -/
theorem exact_route (m n r : ℝ) (hm : m ∈ U) (hn : n ∈ U) (hr : r ∈ U) :
    ∃ s ∈ U, let x := tilt 7 (s,m,n)
             Follows3 x ∧ SharpPath x ∧ ν 10 (P (P (P x))) = r :=
  realize_three full7 full8 m n r hm hn hr

/-- Remaining is exactly the 24 graph edges outside this passage. -/
theorem conditional (h : HH9.Remaining) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
      ∀ J, |J-J0| ≤ δ → ChaosAt J ∧ BinaryFactor J :=
  robust_factor (graph verified.1 verified.2.1 h)

/-- Flights asks for 23 successor estimates, with an extra margin
in the estimate from 0 to 1 to also certify its self-loop. -/
theorem from_flights (h : Flights) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
      ∀ J, |J-J0| ≤ δ → ChaosAt J ∧ BinaryFactor J :=
  conditional (flights_suffice h)

end HH9
#check HH9.verified
#check HH9.physical_passage
#check HH9.exact_route
#check HH9.from_flights
#print axioms HH9.verified
#print axioms HH9.full7
#print axioms HH9.full8
#print axioms HH9.passage
#print axioms HH9.physical_passage
#print axioms HH9.sharp_route
#print axioms HH9.exact_route
#print axioms HH9.conditional
#print axioms HH9.from_flights


````

### `chain9.py`

````python
<!-- R9 chain9.py 2604 30b1b53ea18278ccd3be5a58d01921017481258b7fb1b0b580c7531a4a6861a7 -->
"""Link the open-ended signed-window proof with a source and a successor."""
from pathlib import Path
import runpy,sys
root=Path(__file__).resolve().parent
lib=runpy.run_path(str(root/'tests9.py'))
blocks,write=lib['blocks'],lib['write']
def flight(a,tests=None):
    i=int(a)
    dst=(i+1)%26
    ns='HH9.S'+a
    timeCap={7:2908,8:3410}.get(i,4999)
    def active(k):
        return f'Active {i} {k} p{k} fr{k}'
    chain=blocks(a)
    total=chain[-1][2]
    if tests is None:
        tests=['ArrivalChecks9',f'Rows{a}X']
    init=f"""import Launch9
import SetX{a}A
import RawX{a}A

namespace {ns}
open HH26 HH8 Launch
set_option maxHeartbeats 6000000

private theorem rounded : Rounded {i} fr0 := by
  intro k
  fin_cases k <;>
    norm_num [exactMap,raw,fr0,liftV,vec,HH8.Ends.three,Fin.sum_univ_succ,
      Matrix.sub_apply,α,β,γ,show ({i}:ℤ).toNat = {i} from rfl,tilts,M,N,H,
      HH26.row,val,B,HH26.S,A,abs_of_pos,abs_of_neg]

theorem initial : {active(0)} :=
  HH9.start (by norm_num [Valid]) (by decide +kernel) rounded
end {ns}
#print axioms {ns}.initial
"""
    write('InitialX'+a,init)
    for lo,c,hi,n in chain:
        x=a+c
        imports=['RunX'+x,'TestX'+x,'Finish9' if hi==n else 'Transport9']
        if hi==n:imports.extend(tests)
        s=['import '+k for k in imports]+['',f'namespace {ns}','set_option maxHeartbeats 2000000','set_option maxRecDepth 20000','']
        conclusion=f'Result {i} {dst} cap {timeCap}' if hi==n else active(hi)
        s.append(f'theorem block{c} (h{lo} : {active(lo)}) : {conclusion} := by')
        for k in range(lo,hi):
            args=f'h{k} au{k} an{k} bx{k} jac{k} ctl{k}'
            if k+1==n:
                s.append(f'  exact HH9.finish (by norm_num [HH26.Valid]) {args} arrival_checked clock_checked terminalOK rows')
            else:
                s.append(f'  have h{k+1} : {active(k+1)} := HH9.carry {args} ln{k} side{k}')
        if hi!=n:s.append(f'  exact h{hi}')
        write('ChainX'+x,'\n'.join(s+[f'end {ns}',f'#print axioms {ns}.block{c}','']))
    f=[f'import InitialX{a}']+[f'import ChainX{a}{c}' for _,c,_,_ in chain]
    f+=['',f'namespace {ns}',f'theorem certificate : Result {i} {dst} cap {timeCap} := by','  have h0 := initial']
    for lo,c,hi,n in chain:
        f.append(f'  have h{hi} := block{c} h{lo}' if hi!=n else f'  exact block{c} h{lo}')
    f += ['',f'theorem crossing : HH26.TiltedEdge {i} {dst} := certificate.edge',f'end {ns}',f'#print axioms {ns}.certificate',f'#print axioms {ns}.crossing','']
    write('FlightX'+a,'\n'.join(f))
if __name__=='__main__':
    for a in sys.argv[1:]:flight(a)

````

### `check.py`

````python
<!-- R9 check.py 2248 c5ed4a8def672c0181525e2947cecb88b0548300c4b3a946c0f7ca7f33db7bc0 -->
"""Run with lake env python3 -I /absolute/path/to/check.py from the pinned mathlib checkout."""
import concurrent.futures as cf
import os, re, subprocess as sp, sys
from pathlib import Path
from graphlib import TopologicalSorter

src = Path(__file__).resolve().parent / 'formal'
os.environ['LEAN_PATH'] = os.pathsep.join([str(src), os.environ['LEAN_PATH']])
os.environ['LEAN_NUM_THREADS'] = '1'
os.environ.setdefault('MIMALLOC_PURGE_DELAY','1')
def call(args):
    return sp.run(args, cwd=src, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
def report(r):
    print(r.stdout, end='', flush=True)
    r.check_returncode()
    if 'sorryAx' in r.stdout or 'declaration uses' in r.stdout:
        raise SystemExit('Unresolved proof')
report(call(['lean', '--version']))
mods = {p.stem:p for p in src.glob('*.lean')}
deps = {}
for name, p in sorted(mods.items()):
    deps[name] = set(re.findall(r'^import (\w+)', p.read_text(), flags=re.M)) & mods.keys()
def build(name):
    fn = name + '.olean'
    if '--resume' in sys.argv and (src/fn).is_file():
        t = (src/fn).stat().st_mtime_ns
        if all(p.stat().st_mtime_ns < t for p in [mods[name]] + [src/(d+'.olean') for d in deps[name]]):
            return None
    return call(['lean','-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-o',fn,name+'.lean'])
g = TopologicalSorter(deps)
g.prepare()
order, running = [], {}
with cf.ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS','2'))) as pool:
    while g.is_active():
        for name in sorted(g.get_ready()):
            running[pool.submit(build,name)] = name
        for done in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
            name = running.pop(done)
            result = done.result()
            print(('compiled ' if result else 'cached ') + name, flush=True)
            if result:
                report(result)
            order.append(name)
            g.done(name)
print('PASS',len(order),'modules',flush=True)
if '--compile-only' not in sys.argv:
    # Keep the peak size of the replay process down when loading the packet data.
    for j in range(0,len(order),16):
        report(call(['leanchecker','-v',*order[j:j+16]]))
    print('PASS kernel replay of',len(order),'modules',flush=True)

````

### `emit9x.py`

````python
<!-- R9 emit9x.py 2999 3e14c4460515bf095fa5b7302b5ea747a4f1759a183d13706b74df5f995a4a9d -->
"""Reconstruct the reference packets and matrix witnesses deterministically."""
from pathlib import Path
import json, runpy, sys
root=Path(__file__).resolve().parent
out=root/'formal'
letters='ABCDEFGHIJKLMNOPQRS'
def write(m,s):
    f=out/(m+'.lean')
    if not f.exists() or f.read_text()!=s:f.write_text(s)
def ls(a):return '['+','.join(map(str,a))+']'
def v(a):return '!'+ls(a)
def m(a):return v([v(r) for r in a])
def p(a):return v([v([ls(e) for e in r]) for r in a])
def frame(w):
    return '⟨'+','.join([m(w['V']),m(w['D']),v(w['R']),v(w['r'])])+'⟩'
def render(i,source):
    a=int(i)
    if source:
        c=runpy.run_path(str(source))
        names=c['names']
        traj=list(c['trajectory'](a))
        def rec(xs):return '⟨'+','.join(map(str,xs))+'⟩'
        def packet(t,j):
            def group(keys):return rec([ls(t[j]) for j in keys])
            s='⟨1,1,1,1⟩'
            return rec([group(names[:4]),group(names[4:10]),group(names[10:]),s,s,'10^37' if a==7 and 181<=j<=187 else '10^38'])
    else:traj=json.loads((root/'num'/(i+'.json')).read_text())
    n=len(traj)
    print('Packets' if source else 'Matrices',a,n,flush=True)
    for d in range((n+15)//16):
        suffix=i+letters[d]
        ns='HH9.S'+i
        if source:
            s=['import Packet','namespace '+ns,'open HHTrial']
        else:
            s=['import Polys8','import Wrap8','namespace '+ns,'open HH8']
        for j in range(16*d,min(16*d+16,n)):
            row=traj[j]
            if source:
                s.append(f'def p{j} : Packet := '+packet(row,j))
            else:
                if j and row['frame']!=traj[j-1]['next']:raise ValueError(j)
                s.append(f'def fr{j} : Frame := '+frame(row['frame']))
                for key,k,ty,t in [('J','jj','PM',p),('F','ff','PM',p),('M','mm','IM',m),('C','cc','IM',m),('Cp','cp','IM',m),('W','ww','IV',v),('E','ee','IV',v),('e','ex','IV',v)]:
                    s.append(f'def {k}{j} : {ty} := '+t(row[key]))
        if not source and j+1==n:s.append(f'def fr{n} : Frame := '+frame(row['next']))
        write(('SetX' if source else 'RawX')+suffix,'\n'.join(s+['end '+ns,'']))
        if not source:continue
        s=['import Audit9','import AnTrial','import LocalCore8','import SetX'+suffix]
        if j+1!=n:s+=['import SetX'+i+letters[d+1]]
        s+=['namespace '+ns,'open HHTrial','set_option maxHeartbeats 0','set_option maxRecDepth 20000']
        for k in range(d*16,j+1):
            s+=[f'theorem au{k} : HH9.audit p{k} = true := by decide +kernel',
                f'theorem an{k} : anOK p{k}.y.u p{k}.e.an p{k}.r.an p{k}.D = true := by decide +kernel']
            if k!=n-1:s+=[f'theorem ln{k} : HH8.linkOK p{k} p{k+1} = true := by decide +kernel',
                f'theorem side{k} : HHTransit.valid {k} p{k} = true := by decide +kernel']
        write('RunX'+suffix,'\n'.join(s+['end '+ns,'']))
if __name__=='__main__':
    for i in sys.argv[2:]:render(i,sys.argv[1] if sys.argv[1]!='matrix' else None)

````

### `expand9.py`

````python
<!-- R9 expand9.py 7871 3e4ebfa6f59bc620a35b7e8937dda1afdb14b5846e9afd28e57b2faa85422a9a -->
"""Prepare candidate Lean sources for additional flights in a NEW directory.

First regenerate the Round 9 kit. With the standard library and Python 3.12:

    python3 -I "$KIT/expand9.py" "$OUT" 0
    python3 -I "$KIT/expand9.py" "$OTHER" 1 2 25
    python3 -I "$KIT/expand9.py" "$FULL" all

Each directory must be absent. The optional --witness-dir DIR reads
existing pairs of gen9.py JSON files in place of recomputing matrices.
The central packet polynomials are always regenerated. Inspect the output,
then from the pinned Mathlib checkout run

    lake env python3 -I "$OUT/check.py"

Generation alone does not prove an edge. These additional modules lie
outside the Round 9 proof manifest. Check all the generated assertions,
including the final axiom reports. The full build loads 23 more flights
and can take considerable time, memory and disk space.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
from shutil import copyfile
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
REST = tuple(i for i in range(26) if i not in (7, 8, 9))
FILES = ('check.py', 'full/NOTICE.txt', 'numeric/centers.py',
         'num/gen9.py', 'num/wrap8.py', 'emit9x.py', 'tests9.py', 'chain9.py')


def stage(dest):
    sources = sorted((ROOT/'formal').glob('*.lean'))
    files = [p.relative_to(ROOT) for p in sources] + list(map(Path, FILES))
    for f in files + [Path('formal')/(m+'.lean') for m in
                      ('RoundNine','Rows7X','FlightX7','FlightX8','Strip9','RawX7S','SetX8Q')]:
        if not (ROOT/f).is_file():
            raise FileNotFoundError(f'Expected {f} in the regenerated kit')
    dest.mkdir()
    for f in files:
        (dest/f).parent.mkdir(exist_ok=True)
        copyfile(ROOT/f, dest/f)


def check_integers(value):
    if isinstance(value, dict):
        for x in value.values():
            check_integers(x)
    elif isinstance(value, list):
        for x in value:
            check_integers(x)
    elif type(value) is not int:
        raise ValueError('Expected integer witness entries')


def obtain(dest, index, cache):
    if cache is None:
        subprocess.run([sys.executable, '-I', dest/'num/gen9.py', '--write',
                        dest/'numeric/centers.py', dest/'num', str(index)], check=True)
    else:
        for suffix in ('.json', 'end.json'):
            name = str(index)+suffix
            copyfile(cache/name, dest/'num'/name)
    rows, meta = [json.loads((dest/'num'/(str(index)+s)).read_bytes())
                  for s in ('.json', 'end.json')]
    check_integers(rows)
    check_integers(meta)
    if (not rows or len(rows)!=meta['size'] or rows[-1]['next']!=meta['frame']
            or len(meta['speedN'])!=4 or not all(type(x) is int for x in meta['speedN'])):
        raise ValueError(f'Invalid terminal inputs for {index}')
    return meta


def extra(dest, index, meta, letter):
    """Instantiate the checked signed-row template with the last frame and velocity."""
    n = meta['size']
    last = f'{index}{letter}'
    velocity = '![' + ','.join(map(str,meta['speedN'])) + ']'
    src = (dest/'formal/Rows7X.lean').read_text()
    replacements = [
        ('import Speed9\nimport RawX7S', f'import Clock9\nimport SetX{last}\nimport RawX{last}'),
        ('HH9.S7', f'HH9.S{index}'), ('fr294', f'fr{n}'),
        ('def cap : V3 := ![184863/10^6,437284/10^6,12240/10^6]',
         f"""def speedN : HH8.IV := {velocity}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem arrival_checked :
    arrivalOK {index} {(index+1)%26} {n-1} p{n-1} fr{n} speedN = true := by decide +kernel

theorem clock_checked : clockOK fr{n} speedN 4999 = true := by decide +kernel

def cap : V3 := ![5/100,30/100,2/100]""")
    ]
    for old,new in replacements:
        if old not in src:
            raise ValueError('Unexpected Rows7X template fragment: ' + old)
        src = src.replace(old,new)
    return src + f'#print axioms HH9.S{index}.arrival_checked\n#print axioms HH9.S{index}.clock_checked\n'


def loop():
    return """import FlightX0
import Translate9

/-! One verified successor flight would also establish the self-loop. -/
namespace HH9

theorem origin_budget :
    S0.cap 0 ≤ 47/100 ∧ S0.cap 1 ≤ 95/100 ∧ S0.cap 2 ≤ 999/1000 := by
  change (5:ℝ)/100 ≤ 47/100 ∧ (30:ℝ)/100 ≤ 95/100 ∧ (2:ℝ)/100 ≤ 999/1000
  norm_num

theorem origin_loop : HH26.TiltedEdge 0 0 :=
  self_from_margin S0.crossing S0.certificate.sharp
    origin_budget.1 origin_budget.2.1 origin_budget.2.2

end HH9
#print axioms HH9.origin_loop
"""


def all_flights():
    lines = ['import RoundNine', 'import LoopX0']
    lines += [f'import FlightX{i}' for i in REST if i]
    lines += ['','namespace HH9','open HH26','',
              'set_option maxHeartbeats 3000000 in',
              'theorem expanded_flights : Flights := by',
              '  intro i hi n7 n8 n9',
              '  unfold Valid at hi']
    for i in REST:
        lines += [f'  by_cases e{i} : i = {i}', '  · subst i']
        if i==0:
            lines += ['    exact ⟨S0.crossing,fun _ => ⟨S0.cap,S0.certificate.sharp,origin_budget⟩⟩']
        else:
            lines += [f'    exact ⟨S{i}.crossing,by intro bad; omega⟩']
    lines += ['  omega', '',
              'theorem expanded_chaos :',
              '    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧',
              '      ∀ J, |J-J0| ≤ δ → ChaosAt J ∧ BinaryFactor J :=',
              '  from_flights expanded_flights', '',
              'end HH9', '#check HH9.expanded_chaos', '#print axioms HH9.expanded_flights',
              '#print axioms HH9.expanded_chaos','']
    return '\n'.join(lines)


def expand(dest, indices, cache):
    stage(dest)
    emit = runpy.run_path(str(dest/'emit9x.py'))
    tests = runpy.run_path(str(dest/'tests9.py'))
    chain = runpy.run_path(str(dest/'chain9.py'))
    source = dest/'numeric/centers.py'
    for i in indices:
        print(f'Preparing candidate {i} to {(i+1)%26}', flush=True)
        meta = obtain(dest,i,cache)
        a = str(i)
        emit['render'](a,source)
        emit['render'](a,None)
        tests['generate'](a)
        letter = tests['blocks'](a)[-1][1]
        module = 'ExtraX'+a
        emit['write'](module,extra(dest,i,meta,letter))
        chain['flight'](a,tests=[module])
        if not i:
            emit['write']('LoopX0',loop())
    if set(indices)==set(REST):
        emit['write']('AllFlightsX',all_flights())
    paths = sorted(p for p in dest.rglob('*') if p.is_file())
    (dest/'candidate.sha256').write_text(''.join(
        f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(dest)}\n' for p in paths))
    print('Generated candidate sources only. Lean verification remains required.')
    print('Check from the pinned Mathlib checkout using check.py in',dest)


def main():
    ap = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('directory',type=Path,help='new output directory with an existing parent')
    ap.add_argument('indices',nargs='+',help='all, or distinct integers from 0 to 6 and 10 to 25')
    ap.add_argument('--witness-dir',type=Path,help='reuse precomputed gen9.py data')
    args = ap.parse_args()
    if args.indices==['all']:
        indices = REST
    else:
        try:
            indices = tuple(map(int,args.indices))
        except ValueError:
            ap.error('specify all or one or more source indices')
        if any(i not in REST for i in indices) or len(indices)!=len(set(indices)):
            ap.error('expected distinct source indices from 0 to 6 and 10 to 25')
    if args.directory.exists() or args.directory.is_symlink():
        ap.error('output directory must be new')
    expand(args.directory.resolve(), indices, args.witness_dir)


if __name__=='__main__':
    main()

````

### `formal/Arrival9.lean`

````lean
<!-- R9 formal/Arrival9.lean 5611 45f9706bcf00141e47b55e35087c5a430f0e1e7b8c110d7b30d35bfe25d420e2 -->
import ArrivalBounds9

/-!
# Recover the first upward hit for any flight with a terminal certificate

The trial gives a velocity on the entire terminal bracket. A single
mean-value bound on the arc between the nominal time and the true
return controls all four coordinates, even when the hit occurs early.
-/
noncomputable section
namespace HH9
open HH8 HHTrial HHHit HHLink HHSection HH26 Set HH26.Gram
open scoped Matrix

variable {i j : ℤ} {n : ℕ} {p : Packet} {w : Frame} {d : IV} {q : Y}

private theorem smallVoltage (hq : q ∈ cube)
    (f : w.holds (params q) (pack (traj (tilt i q) (T i)) - p.ref (T i - time n)))
    (ok : arrivalOK i j n p w d = true) :
    |v (tilt i q) (T i)| ≤ 49/10^10 := by
  have b := f.bound (HH26.Gram.unit hq) 0
  have g := position ok 0
  change |(traj (tilt i q) (T i)).1 - p.ref (T i-time n) 0| ≤ vec w.width 0 at b
  change |p.ref (T i-time n) 0 - 9/2| ≤ 1/10^16 at g
  have v0 : (w.width 0:ℝ) + 10^14 ≤ 49*10^20 := by
    exact_mod_cast (arrival_parts ok).2.2.2.1
  apply (abs_sub_le _ (p.ref (T i-time n) 0) _).trans
  apply (add_le_add b g).trans
  unfold vec
  rw [show (HH8.A:ℝ) = 10^30 by norm_num [HH8.A]]
  linarith only [v0]


open HHTransit in
private theorem firstFlight {x : State} (h : Prior x n) (c : Close x n p) (ok : arrivalOK i j n p w d = true)
    (small : |v x (HH26.T i)| ≤ 49/10^10) :
    ∃ t, HH26.First x t ∧ |t-HH26.T i| < HH26.eta := by
  have dh : ∀ t ∈ Icc (time n) (time (n+1)), HasDerivAt (v x) (HHTrial.w x t) t :=
    fun _ ht => dv h.safe ((time_pos _).trans ht.1)
  have endpoints : HH26.T i - HH26.eta ≤ HH26.T i + HH26.eta := by
    linarith only [margin]
  have l := (HH9.band ok (left_mem_Icc.mpr endpoints)).1
  have u := (HH9.band ok (right_mem_Icc.mpr endpoints)).2
  obtain ⟨t,ht,b,z,d,unique⟩ := root dh (by norm_num : (0:ℝ) < 1) (rise c (arrival_parts ok).2.2.1)
    (by norm_num : (0:ℝ) ≤ 49/10^10) (s:=HH26.T i)
    (by linarith only [margin,l]) (by linarith only [margin,u]) (by rwa [one_mul])
  refine ⟨t,⟨(time_pos _).trans_lt ht.1,sub_eq_zero.mp z,d,?_⟩,b.trans_lt margin⟩
  intro s hs st hit
  have vz : v x s = 0 := sub_eq_zero.mpr hit
  rcases le_or_gt s (time n) with earlier|later
  · exact h.prior.down (fun _ hu => dv h.safe hu.1) ⟨hs,earlier⟩ vz
  · exact (st.ne (unique s ⟨later.le,(st.trans ht.2).le⟩ vz)).elim

private theorem arc' {a b l r : ℝ} {x u : ℝ → ℝ} {d e : ℝ}
    (h : a < b) (hl : l ≤ a) (hr : b ≤ r)
    (der : ∀ s ∈ Icc l r, HasDerivAt x (u s) s)
    (sp : ∀ s ∈ Icc l r, |u s - d| ≤ e) :
    |x b - x a - (b-a)*d| ≤ e * |b-a| := by
  have sub : Icc a b ⊆ Icc l r := Icc_subset_Icc hl hr
  obtain ⟨s,hs,w⟩ := exists_hasDerivAt_eq_slope x u h
    (fun t ht => (der t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => der t (sub (Ioo_subset_Icc_self ht)))
  rw [eq_div_iff (sub_pos.mpr h).ne'] at w
  rw [← w,mul_comm (b-a),← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (sp _ (sub (Ioo_subset_Icc_self hs))) (abs_nonneg _)

private theorem arc {a b l r : ℝ} {x u : ℝ → ℝ} {d e : ℝ}
    (ha : a ∈ Icc l r) (hb : b ∈ Icc l r)
    (der : ∀ s ∈ Icc l r, HasDerivAt x (u s) s)
    (sp : ∀ s ∈ Icc l r, |u s - d| ≤ e) :
    |x b - x a - (b-a)*d| ≤ e * |b-a| := by
  rcases lt_trichotomy a b with h|h|h
  · exact arc' h ha.1 hb.2 der sp
  · simp [h]
  · rw [show x b - x a - (b-a)*d = -(x a - x b - (a-b)*d) by ring,
      abs_neg,abs_sub_comm b a]
    exact arc' h hb.1 ha.2 der sp


private theorem clockError (safe : Safe (tilt i q))
    (vel : ∀ s ∈ Icc (T i - eta) (T i + eta), ∀ k,
      |pack (field J0 (traj (tilt i q) s)) k - p.vel (s - time n) k| ≤ vtol k)
    (ok : arrivalOK i j n p w d = true)
    {t : ℝ} (near : |t - T i| < eta) (k : Fin 4) :
    |pack (traj (tilt i q) t) k - pack (traj (tilt i q) (T i)) k - (t-T i)*speed d k| ≤
    2 * vtol k * (5/10^9) := by
  have pos := (abs_nonneg _).trans near.le
  have start : T i ∈ Icc (T i - eta) (T i + eta) :=
    ⟨sub_le_self _ pos,le_add_of_nonneg_right pos⟩
  have stop : t ∈ Icc (T i - eta) (T i + eta) := by
    obtain ⟨a,b⟩ := abs_lt.mp near
    constructor <;> linarith only [a,b]
  have c := arc (d:=speed d k) (e:=2 * vtol k) start stop
    (fun _ hs => HHTransit.deriv safe ((time_pos _).trans (band ok hs).1) k)
    (fun s hs => by
      rw [two_mul]
      exact (abs_sub_le _ (p.vel (s-time n) k) _).trans
        (add_le_add (vel _ hs k) (speedTrial ok k hs)))
  exact c.trans (mul_le_mul_of_nonneg_left
    (near.le.trans (by norm_num [eta,val,B,HH26.S]))
    (by fin_cases k <;> norm_num [vtol]))


theorem arrive (hq : q ∈ cube) (h : HHTransit.Prior (tilt i q) n)
    (c : HHTransit.Close (tilt i q) n p)
    (f : w.holds (params q) (pack (traj (tilt i q) (T i)) - p.ref (T i - time n)))
    (vel : ∀ s ∈ Icc (T i - eta) (T i + eta), ∀ k,
      |pack (field J0 (traj (tilt i q) s)) k - p.vel (s - time n) k| ≤ vtol k)
    (ok : arrivalOK i j n p w d = true) :
    ∃ t, First (tilt i q) t ∧ |t-T i| < eta ∧
      ∀ k, |(pack (flow J0 (tilt i q,t)) - pack (center j) - (t-T i) • speed d -
          (pack (traj (tilt i q) (T i)) - p.ref (T i - time n))) k| ≤
        1/10^16 + 2*vtol k*(5/10^9) := by
  obtain ⟨t,hit,near⟩ := firstFlight h c ok (smallVoltage hq f ok)
  refine ⟨t,hit,near,?_⟩
  intro k
  have e := position ok k
  have g := clockError h.safe vel ok near k
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,abs_le,traj] at e g ⊢
  constructor <;> linarith only [e.1,e.2,g.1,g.2]

end HH9
#print axioms HH9.arrive

````

### `formal/ArrivalBounds9.lean`

````lean
<!-- R9 formal/ArrivalBounds9.lean 3844 4146ac362a568ea020293b873400b90ad247b276a3fd989f7ce8eb8b90f89ecc -->
import ArrivalTests9

/-! # Soundness of the position, time and velocity checks -/
noncomputable section
namespace HH9
open HH8 HHTrial HHHit HHLink HHSection HH26 Set HHPacked
variable {i j : ℤ} {n : ℕ} {p : Packet} {w : Frame} {d : IV}

theorem arrival_parts (ok : arrivalOK i j n p w d = true) :
    0 ≤ phase i n - 8000*HH26.B ∧ phase i n + 8000*HH26.B ≤ HH26.S ∧
    rising p ∧ w.width 0 + 10^14 ≤ 49*10^20 ∧
    ∀ k, atCenter p j (phase i n) k = true ∧ speedOK p (phase i n) d k = true :=
  of_decide_eq_true ok

private theorem hs26 : 0 < (HH26.S:ℝ) := by norm_num [HH26.S]

private theorem rad :
    eta * 16 * (HH26.S:ℝ) = 8000*HH26.B := by norm_num [eta,HH26.val,B,HH26.S]

theorem band (ok : arrivalOK i j n p w d = true) :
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

theorem position (ok : arrivalOK i j n p w d = true) (k : Fin 4) :
    |p.ref (T i-time n) k - pack (center j) k| ≤ 1/10^16 := by
  obtain ⟨l,_,_,_,checks⟩ := arrival_parts ok
  have b : 0 ≤ HH26.B := by norm_num [B,HH26.S]
  have a : 0 ≤ phase i n := by linarith only [l,b]
  let p1 : Packet := {p with b := ⟨1,1,1,1⟩}
  have g : HHTrial.near p1 j (phase i n) (phase i n) HH26.S k 100000 = true := (checks k).1
  have e := near_sound g a (by norm_num [HH26.S]) (phase_clock i n).ge (phase_clock i n).le
    (x := p.ref (T i-time n) k) (by
      change |atP (p.y.get k) _ - atP (p.y.get k) _| < _
      rw [sub_self,abs_zero]
      have h : p1.b.get k = 1 := by fin_cases k <;> rfl
      rw [h,Int.cast_one]
      exact one_div_pos.mpr HHTrial.pos)
  exact e.le.trans (by norm_num)

theorem speedTrial (ok : arrivalOK i j n p w d = true)
    (k : Fin 4) {s : ℝ} (hs : s ∈ Icc (T i - eta) (T i + eta)) :
    |p.vel (s-time n) k - speed d k| ≤ vtol k := by
  obtain ⟨l0,_,_,_,checks⟩ := arrival_parts ok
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

end HH9
#print axioms HH9.band
#print axioms HH9.position
#print axioms HH9.speedTrial

````

### `formal/ArrivalChecks9.lean`

````lean
<!-- R9 formal/ArrivalChecks9.lean 669 b49e63b7a56d810419d4834cf3668656af223cd7e7621e547e5cceade81b3aec -->
import Speed9
import Clock9
import SetX7S
import SetX8Q
import RawX7S
import RawX8Q

/-! The last windows of the two adjoining strips. -/
namespace HH9
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace S7
theorem arrival_checked : arrivalOK 7 8 293 p293 fr294 speedN = true := by decide +kernel
theorem clock_checked : clockOK fr294 speedN 2908 = true := by decide +kernel
end S7

namespace S8
theorem arrival_checked : arrivalOK 8 9 261 p261 fr262 speedN = true := by decide +kernel
theorem clock_checked : clockOK fr262 speedN 3410 = true := by decide +kernel
end S8

end HH9
#print axioms HH9.S7.arrival_checked
#print axioms HH9.S8.arrival_checked

````

### `formal/ArrivalTests9.lean`

````lean
<!-- R9 formal/ArrivalTests9.lean 1157 ade254ca70ff342ceb1c04bd44e4b804d80ba4848d29122f5b0023ea4bb3065c -->
import Phase9
import HitInput8
import Transit8
import Wrap8

/-!
# Generic terminal tests

Use the exact dyadic phase in the last trial packet. A singleton
Horner test compares the reference polynomial to the target center.
A second test bounds reference velocity throughout the allowed time
bracket. The last frame supplies the voltage error at the nominal time.
-/
namespace HH9
open HH8 HHTrial HHPacked

def radiusN : IV := ![500000,5000,1000,1000]

def speedOK (p : Packet) (a : ℤ) (d : IV) (k : Fin 4) : Bool :=
  let b := horner (a - 8000 * HH26.B) (a + 8000 * HH26.B) HH26.S (prime (p.y.get k))
  decide ((d k - radiusN k)*HHTrial.S*b.scale ≤ 16*10^10*b.lo ∧
          16*10^10*b.hi ≤ (d k + radiusN k)*HHTrial.S*b.scale)

def atCenter (p : Packet) (j a : ℤ) (k : Fin 4) : Bool :=
  HHTrial.near {p with b := ⟨1,1,1,1⟩} j a a HH26.S k 100000

def arrivalOK (i j : ℤ) (n : ℕ) (p : Packet) (w : Frame) (d : IV) : Bool :=
  let a := phase i n
  decide (0 ≤ a - 8000*HH26.B ∧ a + 8000*HH26.B ≤ HH26.S ∧
    rising p ∧ w.width 0 + 10^14 ≤ 49*10^20 ∧
    ∀ k, atCenter p j a k = true ∧ speedOK p a d k = true)

end HH9

````

### `formal/Audit9.lean`

````lean
<!-- R9 formal/Audit9.lean 605 a9b7b6959ffa07b208ee12b6297b173a63f00ab51bdf657fb8b887fce5a97aa8 -->
import Audit

/-!
# Reference curve tests for signed propagation

The moving scalar envelope of the old center-only computation is unnecessary.
Local deviation bounds are checked by the matrix tube proof instead. The new
voltage bound admits the excursions in both additional flights.
-/
namespace HH9
open HHTrial HHPacked

def audit (p : Packet) : Bool :=
  decide (1 ≤ p.D ∧ mass (prime p.y.u)*16 ≤ 75*S ∧ mass p.y.u ≤ 16*S ∧
    mass p.y.m ≤ S ∧ mass p.y.n ≤ S ∧ mass p.y.h ≤ S ∧ mass p.r.am ≤ S ∧ mass p.r.bh ≤ S) &&
  expTests p && rateTests p && fieldTests p

end HH9

````

### `formal/BinaryFactor9.lean`

````lean
<!-- R9 formal/BinaryFactor9.lean 5493 7cc1693a17b7ab0801c1620e291d37c2cc21bbeaf10b93b66ba22ddd68ea02fa -->
import RobustGraph9

/-!
# A two-sided binary shift factor for the 26th return

The hypothesis of the final theorem is the full list of strip estimates
at J0. At every current in one common neighborhood the return restricted
to the compact invariant set is invertible. Test membership in the marked
patch at times 26k + 7, in both directions. The marker is continuous
relative to the invariant set because the marked patch is separated.
This produces a factor map. It need not be one-to-one.
-/
noncomputable section
namespace HH9
open HHHit HH26 HH8 Set Filter Topology Function

def marked7 (x : State) : Bool := by
  classical
  exact decide (x ∈ patch 7)

def read26 {J : ℝ} (f : coreAt J ≃ₜ coreAt J) (x : coreAt J) (k : ℤ) : Bool :=
  marked7 ((f ^ (26*k+7)) x).val

def BinaryFactor (J : ℝ) : Prop :=
  ∃ f : coreAt J ≃ₜ coreAt J,
    (∀ x, (f x).val = nextAt J x.val) ∧
    Continuous (read26 f) ∧ Surjective (read26 f) ∧
    Semiconj (read26 f) ((fun x => f x)^[26]) (HH.shift 1)

namespace Coding
variable {J : ℝ} {i : ℤ} {x y : State}

theorem on_patch (hi : Valid i) (hx : x ∈ patch i) : marked7 x = decide (i = 7) := by
  classical
  by_cases e : i = 7
  · subst i
    simp [marked7,hx]
  · have off : x ∉ patch 7 := by
      intro h
      have d := separation hi e (patch_sub hi hx) (patch_sub (by norm_num [Valid]) h)
      rw [dist_self] at d
      norm_num at d
    simp [marked7,off,e]

theorem separate (hx : x ∈ HH26.domain) (hy : y ∈ HH26.domain)
    (close : dist y x < 1/10^6) : marked7 x = marked7 y := by
  obtain ⟨i,hx⟩ := mem_iUnion.mp hx
  obtain ⟨j,hy⟩ := mem_iUnion.mp hy
  have hi : Valid (i.val : ℤ) := by unfold Valid; omega
  have hj : Valid (j.val : ℤ) := by unfold Valid; omega
  rw [on_patch hi hx,on_patch hj hy]
  have a := patch_sub hi hx
  have b := patch_sub hj hy
  by_cases e : (i.val : ℤ) = 7
  · rw [e] at a
    by_cases f : (j.val : ℤ) = 7
    · simp [e,f]
    · exact (close.not_ge (separation hj f b a).le).elim
  · by_cases f : (j.val : ℤ) = 7
    · rw [f] at b
      rw [dist_comm] at close
      exact (close.not_ge (separation hi e a b).le).elim
    · simp [e,f]

theorem marked_cont : ContinuousOn marked7 HH26.domain := by
  intro x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by norm_num : (0:ℝ) < 1/10^6))]
    with y hy near
  exact separate hx hy near

theorem read_cont (f : coreAt J ≃ₜ coreAt J) : Continuous (read26 f) := by
  have m : Continuous (fun x : coreAt J => marked7 x.val) :=
    marked_cont.comp_continuous continuous_subtype_val (fun x => HH.coreSub HH26.domain x.property)
  exact continuous_pi fun k => m.comp (f ^ (26*k+7 : ℤ)).continuous

theorem shift (f : coreAt J ≃ₜ coreAt J) :
    Semiconj (read26 f) ((fun x => f x)^[26]) (HH.shift 1) := by
  have natural (x : coreAt J) (m : ℕ) :
      (fun y => f y)^[m] x = (f ^ (m : ℤ)) x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iterate_succ_apply',ih,Nat.cast_succ,add_comm,zpow_add,zpow_one,Homeomorph.mul_apply]
  intro x
  funext k
  change marked7 (((f ^ (26*k+7)) ((fun y => f y)^[26] x))).val =
    marked7 ((f ^ (26*(k+1)+7)) x).val
  rw [natural x 26,← Homeomorph.mul_apply,← zpow_add,
    show 26*k+7+((26:ℕ):ℤ) = 26*(k+1)+7 by omega]

theorem fromOrbit (f : coreAt J ≃ₜ coreAt J) (step : ∀ x, (f x).val = nextAt J x.val)
    (v : ℤ → coreAt J) (hv : ∀ k, nextAt J (v k).val = (v (k+1)).val) (k : ℤ) :
    (f ^ k) (v 0) = v k := by
  have recurs (k : ℤ) : f (v k) = v (k+1) := Subtype.ext ((step _).trans (hv k))
  have move (k : ℤ) : (f ^ (k+1)) (v 0) = f ((f ^ k) (v 0)) := by
    rw [add_comm,zpow_add,zpow_one,Homeomorph.mul_apply]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [move,ih,recurs]
  | pred n ih =>
    apply f.injective
    rw [← move,recurs,sub_add_cancel,ih]

theorem onto (h : orbitAt J) (f : coreAt J ≃ₜ coreAt J)
    (step : ∀ x, (f x).val = nextAt J x.val) : Surjective (read26 f) := by
  intro w
  obtain ⟨x,hx⟩ := h (HH.binary w) (HH.binary_path w)
  have dyn (k) : nextAt J (x k) = x (k+1) :=
    (Joint.returned (hx k).2.1).trans (hx k).2.2
  have inside : x ∈ HH.full (nextAt J) HH26.domain :=
    mem_iInter.mpr fun k =>
      ⟨subset_domain ((HH.binary_path w).bounds k) (hx k).1,dyn k⟩
  let v : ℤ → coreAt J := fun k => ⟨x k,HH.coreShift inside k⟩
  refine ⟨v 0,Eq.trans ?_ (HH.read_binary w)⟩
  funext k
  rw [read26,fromOrbit f step v dyn]
  exact on_patch ((HH.binary_path w).bounds _) (hx _).1

theorem factor (h : ChaosAt J) : BinaryFactor J := by
  obtain ⟨orbits,compact,onto',inj,cont,_⟩ := h
  let : CompactSpace (coreAt J) := isCompact_iff_compactSpace.mp compact
  have bij : BijOn (nextAt J) (coreAt J) (coreAt J) :=
    ⟨mapsTo_iff_image_subset.mpr onto'.subset,inj,onto'.symm.subset⟩
  have c := cont.mapsToRestrict bij.1
  let f := (Equiv.ofBijective _ bij.bijective).toHomeomorphOfContinuousClosed c c.isClosedMap
  exact ⟨f,fun _ => rfl,read_cont f,onto orbits f (fun _ => rfl),shift f⟩

end Coding

theorem robust_factor (h : Tilted) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
    ∀ J, |J-J0| ≤ δ → ChaosAt J ∧ BinaryFactor J := by
  obtain ⟨d,hd,cap,all⟩ := robust_chaos h
  exact ⟨d,hd,cap,fun J hj => ⟨all J hj,Coding.factor (all J hj)⟩⟩

end HH9

#print axioms HH9.robust_factor


````

### `formal/Box9.lean`

````lean
<!-- R9 formal/Box9.lean 3654 ffc624b45539f7d27d6121eeefa552a25c9a4c274da205830200a8aa2be8bb5b -->
import Box8
import FieldDefs9

/-! # A larger test domain for the field expansion -/
namespace HH9
open HH8
open Set HHPacked

private def encloses (a : HHTrial.P) (l r : ℤ) : Prop :=
  l*HHTrial.S ≤ 100*(a.headD 0 - mass a.tail) ∧
    100*(a.headD 0 + mass a.tail) ≤ r*HHTrial.S

private instance (a : HHTrial.P) (l r : ℤ) : Decidable (encloses a l r) := by
  unfold encloses; infer_instance

def boxOK (p : HHTrial.Packet) : Bool :=
  decide (encloses p.y.u (-400) 1600 ∧ encloses p.y.m 0 26 ∧
    encloses p.y.n 0 51 ∧ encloses p.y.h 0 49 ∧
    10^36 ≤ p.D ∧ (nearN p = true →
      2*(|10*HHTrial.S - p.y.u.headD 0| + mass p.y.u.tail) ≤ 5*HHTrial.S))

variable {p : HHTrial.Packet} {s : ℝ}

private theorem enclosed {a : HHTrial.P} {l r : ℤ}
    (ok : encloses a l r) (hs : s ∈ Icc (0:ℝ) (1/16)) :
    (l:ℝ)/100 ≤ HHTrial.atP a s ∧ HHTrial.atP a s ≤ (r:ℝ)/100 := by
  have lo : (l:ℝ)*HHTrial.S ≤ 100*((a.headD 0:ℝ) - mass a.tail) := by
    exact_mod_cast ok.1
  have hi : 100*((a.headD 0:ℝ) + mass a.tail) ≤ (r:ℝ)*HHTrial.S := by
    exact_mod_cast ok.2
  obtain ⟨u,v⟩ := abs_le.mp (HHTrial.approx a hs)
  have h : (0:ℝ) < 100 := by norm_num
  rw [HHTrial.atP,div_le_div_iff₀ h HHTrial.pos,div_le_div_iff₀ HHTrial.pos h]
  constructor <;> linarith only [lo,hi,u,v]

private theorem slope_region
    (ok : nearN p = true →
      2*(|10*HHTrial.S - p.y.u.headD 0| + mass p.y.u.tail) ≤ 5*HHTrial.S)
    (hs : s ∈ Icc (0:ℝ) (1/16)) :
    if nearN p then |(10 - p.ref s 0)/10| ≤ 1/4 else 1/10 ≤ |(10 - p.ref s 0)/10| := by
  let a := p.y.u
  have h : |(10 - p.ref s 0)/10| =
      |10*(HHTrial.S:ℝ) - curve (s*16) a| / HHTrial.S / 10 := by
    change |(10 - HHTrial.atP a s)/10| = _
    have eq : 10 - HHTrial.atP a s = (10*(HHTrial.S:ℝ) - curve (s*16) a) / HHTrial.S := by
      rw [sub_div,mul_div_cancel_right₀ _ HHTrial.pos.ne',HHTrial.atP]
    rw [eq,abs_div,abs_div,abs_of_pos HHTrial.pos,abs_of_pos (show (0:ℝ) < 10 by norm_num)]
  have h10 : (0:ℝ) < 10 := by norm_num
  have b := HHTrial.approx a hs
  rw [h]
  split
  · rename_i near
    have t : 2*(|10*(HHTrial.S:ℝ) - (a.headD 0:ℝ)| + mass a.tail) ≤ 5*HHTrial.S := by
      exact_mod_cast ok near
    rw [div_le_iff₀ h10,div_le_iff₀ HHTrial.pos]
    rw [abs_sub_comm] at b
    have e := (abs_sub_le (10*(HHTrial.S:ℝ)) (a.headD 0) (curve (s*16) a)).trans (add_le_add le_rfl b)
    linarith only [e,t]
  · rename_i far
    simp only [nearN,decide_eq_true_eq,not_lt] at far
    have t : (mass a.tail:ℝ) + HHTrial.S ≤ |10*(HHTrial.S:ℝ) - (a.headD 0:ℝ)| := by
      exact_mod_cast far
    rw [le_div_iff₀ h10,le_div_iff₀ HHTrial.pos]
    have e := (abs_sub_le (10*(HHTrial.S:ℝ)) (curve (s*16) a) (a.headD 0)).trans (add_le_add le_rfl b)
    linarith only [e,t]

theorem box_sound (ok : boxOK p = true) (hs : s ∈ Icc (0:ℝ) (1/16)) :
    FieldBox (p.ref s) ∧
    (if nearN p then |(10 - p.ref s 0)/10| ≤ 1/4 else 1/10 ≤ |(10 - p.ref s 0)/10|) ∧
    10^36 ≤ p.D := by
  unfold boxOK at ok
  obtain ⟨u,m,n,h,d,r⟩ := of_decide_eq_true ok
  refine ⟨?_,slope_region r hs,d⟩
  have a := enclosed u hs
  have b := enclosed m hs
  have c := enclosed n hs
  have e := enclosed h hs
  norm_num at a b c e
  change -4 ≤ HHTrial.atP p.y.u s ∧ HHTrial.atP p.y.u s ≤ 16 ∧
    0 ≤ HHTrial.atP p.y.m s ∧ HHTrial.atP p.y.m s ≤ 26/100 ∧
    0 ≤ HHTrial.atP p.y.n s ∧ HHTrial.atP p.y.n s ≤ 51/100 ∧
    0 ≤ HHTrial.atP p.y.h s ∧ HHTrial.atP p.y.h s ≤ 49/100
  norm_num
  exact ⟨a.1,a.2,b.1,b.2,c.1,c.2,e.1,e.2⟩

end HH9
#print axioms HH9.box_sound

````

### `formal/Budget9.lean`

````lean
<!-- R9 formal/Budget9.lean 4191 2cfac277086f3c1926f29734f236d37b34ccdfd98abef5b43fcef74ca37a5855 -->
import Tol8
import FieldDefs9
import HitInput8

/-! # Integer checks on each comparison tube
All rows are checked in units of 10⁻⁶³. The common scale allows exact
comparison without integer division or directed-rounding hypotheses.
-/
namespace HH9
open HH8
namespace Budget
def unit : ℤ := 10^63
def sc (x : ℤ) : ℤ := 10^33*x
def line (M : IM) (v : IV) (i : Fin 4) : ℤ :=
  10^15*(M i 0*v 0 + (M i 1*v 1 + (M i 2*v 2 + M i 3*v 3)))
def j : IM := fun i _ => if i=0 then 10^11 else 10^8
def f : IM := fun _ _ => 5*10^9
def nonlin (w : IV) : IV :=
  let u:=w 0
  let m:=w 1
  let n:=w 2
  let h:=w 3
  ![1000*(6000*m*m + 3500*m*h + 14*m*u + 3*h*u + 1700*n*n + 21*n*u),
    80*u*u + 500*u*m, 6*u*u + 20*u*n + 10^21*u, 10*u*u + 100*u*h]
def rem (w0 W : IV) (i : Fin 4) : ℤ :=
  10^34 + nonlin W i + line j W i + line f w0 i
def vlimit : IV := ![5*10^58,5*10^56,10^56,10^56]

theorem pos : (0:ℝ) < unit := by norm_num [unit]
noncomputable def val (x : ℤ) : ℝ := (x:ℝ)/unit
theorem mono {x y : ℤ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) pos.le
theorem strict {x y : ℤ} (h : x < y) : val x < val y :=
  (div_lt_div_iff_of_pos_right pos).mpr (by exact_mod_cast h)
theorem plus (x y : ℤ) : val (x+y) = val x + val y := by simp [val,add_div]
theorem scaled (v : IV) (i : Fin 4) : val (sc (v i)) = vec v i := by
  simp only [val,sc,vec,unit,A]
  push_cast
  ring
theorem rows (M : IM) (v : IV) (i : Fin 4) :
    val (line M v i) = ∑ k, mat M i k * vec v k := by
  simp [val,line,mat,vec,S,A,unit,Fin.sum_univ_succ]
  ring
theorem jac : mat j = jtol := by
  ext i k
  simp only [mat,j,jtol,Matrix.of_apply,S]
  split <;> norm_num
theorem deferr : mat f = ftol := by
  ext i k
  norm_num [mat,f,ftol,S]
theorem nonlin_val (W : IV) (i : Fin 4) : val (nonlin W i) = nonlinear (vec W) i := by
  fin_cases i <;> simp [nonlin,nonlinear,vec,val,A,unit] <;> ring
theorem rem_val (w0 W : IV) (i : Fin 4) :
    val (rem w0 W i) = 1/10^29 + nonlinear (vec W) i +
      (∑ k, jtol i k * vec W k) + (∑ k, ftol i k * vec w0 k) := by
  simp only [rem,plus,nonlin_val,rows,jac,deferr]
  norm_num [val,unit]
theorem limited (i : Fin 4) : val (vlimit i) = vtol i := by
  fin_cases i <;> norm_num [val,vlimit,vtol,unit]
end Budget
open Budget

def budgetOK (last : Bool) (J F : PM) (w0 W E : IV) : Bool :=
  decide (sc (W 0) ≤ 10^58 ∧ line (mag J) W 0 + rem w0 W 0 ≤ 125*10^60 ∧
    ∀ i, 0 ≤ w0 i ∧ 0 ≤ W i ∧ sc (W i) ≤ 10^61 ∧ 0 < E i ∧
    line (mag F) w0 i + sc (E i) < sc (W i) ∧
    line (mag J) E i + rem w0 W i < 16 * sc (E i) ∧
    (last = true → line (mag J) W i + rem w0 W i ≤ vlimit i))

theorem budget_sound {last J F w0 W E} (h : budgetOK last J F w0 W E = true) :
    ∃ R : RV, (∀ i, 0 < vec E i) ∧
      (∀ i, (∑ j, mat (mag F) i j * vec w0 j) + vec E i < vec W i) ∧
      (∀ i, (∑ j, mat (mag J) i j * vec E j) + R i < 16 * vec E i) ∧
      (∀ i, vec W i ≤ 1/100) ∧
      (∀ i, 1/10^29 + nonlinear (vec W) i + (∑ j, jtol i j * vec W j) +
         (∑ j, ftol i j * vec w0 j) ≤ R i) ∧ vec W 0 ≤ 1/10^5 ∧
      (∑ j, mat (mag J) 0 j * vec W j) + R 0 ≤ 1/8 ∧
      (last = true → ∀ i, (∑ j, mat (mag J) i j * vec W j) + R i ≤ vtol i) := by
  unfold budgetOK at h
  obtain ⟨vol,rate,b⟩ := of_decide_eq_true h
  refine ⟨fun i => val (rem w0 W i),fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_,
    fun i => (rem_val w0 W i).symm.le,?_,?_,fun endpt i => ?_⟩
  · exact div_pos (by exact_mod_cast (b i).2.2.2.1) hA
  · simpa only [plus,rows,scaled] using strict (b i).2.2.2.2.1
  · have e : val (16*sc (E i)) = 16*vec E i := by
      rw [← scaled]
      simp only [val,Int.cast_mul,Int.cast_ofNat,mul_div_assoc]
    simpa only [plus,rows,e] using strict (b i).2.2.2.2.2.1
  · rw [← scaled]
    exact (mono (b i).2.2.1).trans_eq (by norm_num [val,unit])
  · rw [← scaled]
    exact (mono vol).trans_eq (by norm_num [val,unit])
  · rw [← rows,← plus]
    exact (mono rate).trans_eq (by norm_num [val,unit])
  · rw [← rows,← plus,← limited]
    exact mono ((b i).2.2.2.2.2.2 endpt)
end HH9
#print axioms HH9.budget_sound

````

### `formal/Certified9.lean`

````lean
<!-- R9 formal/Certified9.lean 4730 b086528f06a90ea716448edff64ef64a3a747e8c8f7f92ddfa055a1f4d32054c -->
import Audit9
import RateSound
import Residual

/-!
# All six rate errors and the physical residual, for the larger voltage box

At the new maximum reference voltage of 16 the sodium activation
argument can drop below one. Applying the exponential tangent
bound at the half argument still gives a denominator greater than one.
-/
namespace HH9
open Set Real HHPacked HHTrial

set_option maxHeartbeats 1500000 in
theorem rate_sound {p : Packet} (ok : audit p = true)
    (an : anOK p.y.u p.e.an p.r.an p.D = true)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/16)) :
    let u := atP p.y.u t
    let E := 100000/(p.D:ℝ)
    |atP p.r.am t - HHField.am u| ≤ E ∧
    |atP p.r.bm t - HHField.bm u| ≤ E ∧
    |atP p.r.an t - HHField.an u| ≤ E ∧
    |atP p.r.bn t - HHField.bn u| ≤ E ∧
    |atP p.r.ah t - HHField.ah u| ≤ E ∧
    |atP p.r.bh t - HHField.bh u| ≤ E := by
  dsimp only
  simp only [audit,expTests,rateTests,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hd,slow,uv,_,_,_,pa,ph⟩,⟨⟨⟨⟨⟨ea,eb⟩,ec⟩,ed⟩,ee⟩,ef⟩⟩,
    ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩⟩,_⟩ := ok
  have dp : 0 < p.D := by linarith only [hd]
  have dr : (0:ℝ) < p.D := by exact_mod_cast dp
  have diff := Rate.slow slow
  have gap : (0:ℝ) ≤ 1/p.D := by positivity
  have ample : 2 * (1/(p.D:ℝ)) ≤ 100000/p.D := by
    rw [←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by norm_num) dr.le
  refine ⟨?_,?_,an_sound an ec diff ht,?_,?_,?_⟩
  · have up : atP p.y.u t ≤ 16 := (le_abs_self _).trans (by
      simpa only [Int.cast_ofNat] using mass_le uv ht)
    have dz : (9:ℝ)/10 ≤ (25-atP p.y.u t)/10 := by linarith only [up]
    have sep : 1 ≤ exp ((25-atP p.y.u t)/10)-1 := by
      let z := (25-atP p.y.u t)/10
      have half : 29/20 ≤ exp (z/2) :=
        le_trans (show (29:ℝ)/20 ≤ z/2+1 by unfold z; linarith only [dz]) (add_one_le_exp _)
      have prod := mul_le_mul half half (by norm_num) (exp_pos _).le
      rw [← exp_add, add_halves] at prod
      change 1 ≤ exp z - 1
      linarith only [prod]
    rw [HHField.am,HHRates.psi_ne (by linarith only [dz])]
    apply le_trans _ ample
    apply Rate.divide _ sep _ (Rate.sodium dp ht a)
    · simpa only [Int.cast_one] using
        (mass_le (n:=1) (a:=p.r.am) (by simpa using pa) ht)
    · rw [sub_sub_sub_cancel_right]
      simpa only [Int.cast_ofNat] using exp_sound ea diff ht
  · have v := Rate.linear dp ht b
    have expV := exp_sound eb diff ht
    simp only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,zero_sub,one_mul] at v expV
    rw [HHField.bm]
    rw [show (100000:ℝ)/p.D = 100000*(1/(p.D:ℝ)) by ring]
    apply abs_le.mpr
    constructor <;> linarith only [gap,(abs_le.mp v).1,(abs_le.mp v).2,
      (abs_le.mp expV).1,(abs_le.mp expV).2]
  · have v := Rate.linear dp ht c
    have expV := exp_sound ed diff ht
    simp only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,zero_sub,one_mul] at v expV
    rw [HHField.bn]
    rw [show (100000:ℝ)/p.D = 100000*(1/(p.D:ℝ)) by ring]
    apply abs_le.mpr
    constructor <;> linarith only [gap,(abs_le.mp v).1,(abs_le.mp v).2,
      (abs_le.mp expV).1,(abs_le.mp expV).2]
  · have v := Rate.linear dp ht d
    have expV := exp_sound ee diff ht
    simp only [Int.cast_ofNat,Int.cast_zero,zero_sub] at v expV
    rw [HHField.ah]
    rw [show (100000:ℝ)/p.D = 100000*(1/(p.D:ℝ)) by ring]
    apply abs_le.mpr
    constructor <;> linarith only [gap,(abs_le.mp v).1,(abs_le.mp v).2,
      (abs_le.mp expV).1,(abs_le.mp expV).2]
  · rw [HHField.bh,HHRates.logistic,←one_div]
    apply le_trans _ ample
    apply Rate.divide _ _ _ (Rate.inhibitor dp ht f)
    · simpa only [Int.cast_one] using
        (mass_le (n:=1) (a:=p.r.bh) (by simpa using ph) ht)
    · exact le_add_of_nonneg_right (exp_pos _).le
    · rw [add_sub_add_left_eq_sub]
      simpa only [Int.cast_ofNat] using exp_sound ef diff ht

open HHField

theorem audit_residual {p : Packet} (h : audit p = true)
    (ha : anOK p.y.u p.e.an p.r.an p.D = true) :
    ∀ t ∈ Icc (0:ℝ) (1/16), ∀ i, |field HH26.J0 (p.ref t) i - p.vel t i| ≤
      10^7/(p.D:ℝ) := by
  intro t ht i
  obtain ⟨am,bm,an,bn,ah,bh⟩ := rate_sound h ha ht
  simp only [audit,fieldTests,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨d,_,_,m,n,z,_⟩,_⟩,_⟩,⟨⟨u,mg⟩,ng⟩,hg⟩ := h
  have dp : 0 < p.D := by omega
  fin_cases i
  · apply (voltage_residual dp u ht).trans
    exact div_le_div_of_nonneg_right (by norm_num) (by exact_mod_cast dp.le)
  · exact gate_transfer dp mg m ht am bm
  · exact gate_transfer dp ng n ht an bn
  · exact gate_transfer dp hg z ht ah bh

end HH9
#print axioms HH9.rate_sound
#print axioms HH9.audit_residual

````

### `formal/Clock9.lean`

````lean
<!-- R9 formal/Clock9.lean 1552 5d15c8b70c3d61ee6efc0377e47ea313b44e7083516068c24512beae88bcaaf6 -->
import ArrivalTests9

/-! # A sharper time estimate from the physical voltage residual -/
namespace HH9
open HH8 HHHit HHSection HHLink HH26 HH26.Gram

/-- Test the clock radius in units of one femtosecond. -/
def clockOK (w : Frame) (d : IV) (u : ℤ) : Bool :=
  decide (0 < d 0 ∧ w.width 0 + 5001 * 10^14 < u * d 0 * 10^8)

theorem clock_margin {w : Frame} {q : Y} {j : ℤ} {x : State} {t : ℝ}
    {z : RV} {d : IV} {u : ℤ}
    (hq : q ∈ cube) (hx : x.1 = 9/2) (fz : w.holds (params q) z)
    (corrected : ∀ k, |(pack x - pack (center j) - t • speed d - z) k| ≤
      1/10^16 + 2*vtol k*(5/10^9)) (cap : clockOK w d u = true) :
    |t| < (u:ℝ)/10^12 := by
  obtain ⟨pos,ineq⟩ : 0 < d 0 ∧ w.width 0 + 5001 * 10^14 < u * d 0 * 10^8 :=
    of_decide_eq_true cap
  have r : (w.width 0:ℝ) + 5001*10^14 < (u:ℝ)*d 0*10^8 := by exact_mod_cast ineq
  have pos' : (0:ℝ) < d 0 := by exact_mod_cast pos
  have sp : 0 < speed d 0 := div_pos pos' (by norm_num)
  have e := corrected 0
  change |x.1 - 9/2 - t*speed d 0 - z 0| ≤ 1/10^16 + 2*(5/10^5)*(5/10^9) at e
  rw [hx,sub_self,zero_sub] at e
  have m : |-(t*speed d 0)| ≤ 1/10^16 + 2*(5/10^5)*(5/10^9) + vec w.width 0 := by
    rw [←sub_add_cancel (-(t*speed d 0)) (z 0)]
    exact (abs_add_le _ _).trans (add_le_add e (fz.bound (unit hq) 0))
  rw [abs_neg,abs_mul,abs_of_pos sp] at m
  apply (mul_lt_mul_iff_left₀ sp).mp
  apply m.trans_lt
  unfold vec speed
  rw [show (HH8.A:ℝ) = 10^30 by norm_num [HH8.A]]
  linarith only [r]

end HH9
#print axioms HH9.clock_margin

````

### `formal/End9.lean`

````lean
<!-- R9 formal/End9.lean 3375 cd06523df824d7ae5e1b564c6ce56e01e7a8694f7eb0087ac31799815ef1a3e8 -->
import Phase9
import FCheck8
import Budget9
import Wrap8

/-! # Matrix checks at exact dyadic phases for arbitrary flights -/
namespace HH9
open HH8 Matrix HHPacked

namespace FinalEval
variable {i : ℤ} {n : ℕ}

def entryOK (tick : ℤ) (f : List ℤ) (u : ℤ) : Bool :=
  let b := HHTrial.horner tick tick HH26.S f
  decide ((u - 10^6) * b.scale ≤ b.lo ∧ b.hi ≤ (u + 10^6) * b.scale)

theorem entry {f : List ℤ} {u : ℤ} (nonneg : 0 ≤ phase i n) (ok : entryOK (phase i n) f u = true) :
    |curve ((HH26.T i - HHTrial.time n)*16) f / (S:ℝ) - (u:ℝ)/S| ≤ 1/10^12 := by
  let tick := phase i n
  have h := HHTrial.horner_sound f (a := tick) (b := tick) (d := HH26.S)
     nonneg (by decide +kernel) (phase_clock i n).ge (phase_clock i n).le
  let b := HHTrial.horner tick tick HH26.S f
  unfold entryOK at ok
  have a : ((u - 10^6) * b.scale ≤ b.lo ∧ b.hi ≤ (u + 10^6) * b.scale) :=
    of_decide_eq_true ok
  have l : ((u:ℝ)-10^6) * b.scale ≤ (b.lo:ℝ) := by exact_mod_cast a.1
  have r : (b.hi:ℝ) ≤ ((u:ℝ)+10^6) * b.scale := by exact_mod_cast a.2
  have l' := le_of_mul_le_mul_right (l.trans h.2.1) h.1
  have r' := le_of_mul_le_mul_right (h.2.2.trans r) h.1
  rw [← sub_div,abs_div,abs_of_pos hS,div_le_iff₀ hS]
  rw [show (1:ℝ)/10^12 * S = 10^6 by norm_num [S]]
  exact abs_le.mpr ⟨by linarith only [l'],by linarith only [r']⟩

end FinalEval

def endOK (src : ℤ) (n : ℕ) (last : Bool) (F : PM) (M : IM) (w0 E e : IV) : Bool :=
  if last then
    decide (0 ≤ phase src n) && decide (∀ i, Eval.total w0 ≤ 10^12 * (e i - E i) ∧
      ∀ j, FinalEval.entryOK (phase src n) (F i j) (M i j) = true)
  else
    decide (∀ i, E i ≤ e i ∧ ∀ j, (F i j).sum = M i j)

theorem endpoint {src : ℤ} {n : ℕ} {last : Bool} {F : PM} {M : IM} {w0 E e : IV} {z z' : RV}
    (ok : endOK src n last F M w0 E e = true)
    (h : ∀ i, |z i| ≤ vec w0 i)
    (h' : ∀ i, |z' i - (pm F (if last then HH26.T src - HHTrial.time n else 1/16) *ᵥ z) i|
      ≤ vec E i) :
    ∀ i, |(z' - mat M *ᵥ z) i| ≤ vec e i := by
  cases last
  · simp only [endOK,Bool.false_eq_true,ite_false,decide_eq_true_eq] at ok
    have eq : pm F (1/16) = mat M := by
      ext i j
      simp only [pm,mat,of_apply,show (1:ℝ)/16*16 = 1 by norm_num,HHTrial.curve_one,(ok i).2 j]
    simp only [Bool.false_eq_true,ite_false,eq] at h'
    exact fun i => (h' i).trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (ok i).1) hA.le)
  · simp only [endOK,ite_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨nonneg,ok⟩ := ok
    intro i
    let G := pm F (HH26.T src - HHTrial.time n)
    have g (j : Fin 4) : |(G - mat M) i j| ≤ 1/10^12 := FinalEval.entry nonneg ((ok i).2 j)
    have eq : z' - mat M *ᵥ z = z' - G *ᵥ z + (G - mat M) *ᵥ z := by
      rw [sub_mulVec]
      abel
    rw [eq,Pi.add_apply]
    apply (abs_add_le _ _).trans
    refine (add_le_add (h' i) ?_).trans (Eval.price (ok i).1)
    apply (HHGram.row_bound h ((G - mat M) i)).trans
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (g j) ((abs_nonneg _).trans (h j))


def control (src : ℤ) (n : ℕ) (last : Bool) (w v : Frame) (J F : PM)
    (M C Cp : IM) (W E e : IV) : Bool :=
  fOK J F && HH9.budgetOK last J F w.width W E &&
    endOK src n last F M w.width E e && wrapOK w v M C Cp e

end HH9
#print axioms HH9.endpoint

````

### `formal/Field9.lean`

````lean
<!-- R9 formal/Field9.lean 1235 e53f8a7a4617ba8b4700291edee976e418cfa8cb1ee0aa1454401b10eb536765 -->
import Gate9
import Voltage9

/-!
# Componentwise nonlinear field defect

The reference state y satisfies the stated physical bounds throughout
one time interval. The displacement z is arbitrary in the given box.
-/
noncomputable section
namespace HH9
open HH8
open HHField
open scoped Matrix

theorem field_remainder {y z w : RV} {sn : ℝ}
    (box : FieldBox y) (small : ∀ i, w i ≤ 1/100) (hz : ∀ i, |z i| ≤ w i)
    (hs : NSlope ((10-y 0)/10) sn) (J : ℝ) (i : Fin 4) :
    |field J (y+z) i - field J y i - (jac y (farSlope ((25-y 0)/10)) sn *ᵥ z) i| ≤
      nonlinear w i := by
  have b := box
  obtain ⟨ul,uu,ml,mu,nl,nu,hl,hu⟩ := box
  fin_cases i
  · exact voltage_remainder b small hz J _ _
  · simpa [field,Matrix.mulVec,dotProduct,Fin.sum_univ_four,jac,nonlinear] using
      gm_remainder ul uu ml (by linarith only [mu]) (hz 0) (small 0) (hz 1)
  · simpa [field,Matrix.mulVec,dotProduct,Fin.sum_univ_four,jac,nonlinear] using
      gn_remainder ul uu nl (by linarith only [nu]) (hz 0) (small 0) (hz 2) hs
  · simpa [field,Matrix.mulVec,dotProduct,Fin.sum_univ_four,jac,nonlinear] using
      gh_remainder ul hl (by linarith only [hu]) (hz 0) (small 0) (hz 3)

end HH9
#print axioms HH9.field_remainder

````

### `formal/FieldDefs9.lean`

````lean
<!-- R9 formal/FieldDefs9.lean 527 44e3680cf548797541924f65d6fde30f03715a0426d24e28dc3a9ee27b3931a8 -->
import FieldDefs8

/-! # Field domain and nonlinear error for the larger excursions -/
noncomputable section
namespace HH9
open HH8

def nonlinear (w : RV) : RV := ![
  6000*w 1^2 + 3500*w 1*w 3 + 14*w 1*w 0 + 3*w 3*w 0 + 1700*w 2^2 + 21*w 2*w 0,
  8/100*w 0^2 + 1/2*w 0*w 1,
  6/1000*w 0^2 + 2/100*w 0*w 2 + 1/10^12*w 0,
  1/100*w 0^2 + 1/10*w 0*w 3]

def FieldBox (y : RV) : Prop :=
  -4 ≤ y 0 ∧ y 0 ≤ 16 ∧
  0 ≤ y 1 ∧ y 1 ≤ 26/100 ∧
  0 ≤ y 2 ∧ y 2 ≤ 51/100 ∧
  0 ≤ y 3 ∧ y 3 ≤ 49/100

end HH9

````

### `formal/Finish9.lean`

````lean
<!-- R9 formal/Finish9.lean 2844 92a83ab4352180ab1c8739f772da0f4199527624d10f95bc96717751590b05ef -->
import Transport9
import Arrival9
import Clock9
import Margins9
import Sharp9

/-!
# A quantitative strip certificate at an arbitrary terminal window

The source and destination are indices of the existing physical charts.
The numerical premises only concern the last signed frame and local
polynomials. The induction entering this window is the same for all flights.
-/
noncomputable section
namespace HH9
open HH8 HHTrial HHHit HHSection HHLink HH26 HH26.Gram Set

structure Result (i j : ℤ) (b : V3) (u : ℤ) : Prop where
  edge : TiltedEdge i j
  sharp : Sharp i j b
  timing : ∀ x ∈ patch i, |HH26.clock x - T i| < (u:ℝ)/10^12

variable {i j : ℤ} {n : ℕ} {p : Packet} {a w : Frame} {J F : PM}
  {M C Cp : IM} {W E e d : IV} {b : V3} {u : ℤ}

theorem finish (hi : Valid i) (h : Active i n p a)
    (base : HH9.audit p = true) (an : anOK p.y.u p.e.an p.r.an p.D = true)
    (bx : HH9.boxOK p = true) (good : jOK p J (nearN p) = true)
    (con : HH9.control i n true a w J F M C Cp W E e = true)
    (ok : HH9.arrivalOK i j n p w d = true)
    (tm : clockOK w d u = true) (out : TerminalOK w (HH9.speed d))
    (caps : ∀ k, Signed.cost w (Signed.Hrow (HH9.speed d) k) k < b k) :
    Result i j b u := by
  have whenNear {s : ℝ} (hs : s ∈ Icc (T i - eta) (T i + eta)) :
      s - time n ∈ Icc (0:ℝ) (1/16) := by
    obtain ⟨l,r⟩ := HH9.band ok hs
    rw [time_next] at r
    exact ⟨sub_nonneg.mpr l,by linarith only [r]⟩
  have pos : 0 ≤ eta := by norm_num [eta,HH26.val,HH26.B,HH26.S]
  have mem : stop i n true ∈ Icc (0:ℝ) (1/16) :=
    whenNear (s:=T i) ⟨sub_le_self _ pos,le_add_of_nonneg_right pos⟩
  have full (q : Y) (hq : q ∈ cube) :
      ∃ t, First (tilt i q) t ∧ |t-T i| < eta ∧ |t-T i| < (u:ℝ)/10^12 ∧
      let y := HH26.inv j (flow J0 (tilt i q,t))
      (|y.1 - 3/2*q.1| < 1/2 ∧ |y.2.1| < 1 ∧ |y.2.2| < 1) ∧
      (|y.1 - 3/2*q.1| < b 0 ∧ |y.2.1| < b 1 ∧ |y.2.2| < b 2) := by
    obtain ⟨close,f,vel⟩ := HH9.transport h base an bx good con mem q hq
    simp only [HH8.δ,stop,ite_true,add_sub_cancel] at f
    obtain ⟨t,hit,near,corrected⟩ := HH9.arrive hq (h q hq).1 close f (by
      intro s hs k
      have v := vel rfl _ (whenNear hs) k
      simp only [δv,add_sub_cancel,Pi.sub_apply] at v
      exact v) ok
    exact ⟨t,hit,near,clock_margin hq hit.hit f corrected tm,
      terminal hq hit.hit f corrected out,terminal_margin hq hit.hit f corrected out.1 caps⟩
  constructor
  · intro q hq
    obtain ⟨t,hit,near,_,old,_⟩ := full q hq
    exact ⟨t,hit,near,old⟩
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨t,hit,_,_,_,sharp⟩ := full q hq
    rw [hit.value,read_tilt hi]
    exact sharp
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨t,hit,_,tighter,_⟩ := full q hq
    rw [hit.time]
    exact tighter

end HH9
#print axioms HH9.finish

````

### `formal/Gate9.lean`

````lean
<!-- R9 formal/Gate9.lean 4465 d03d0efbc4ba56fa048397214876e82dcf2fa4ad4c872bfec5b5edd4ea599806 -->
import Gate8

/-!
# Remainders for the three gate equations

A single scalar argument separates rate remainders from products of
voltage and gate increments. All estimates hold at the actual reference
voltage, even if the forward potassium rate passes its removable point.
-/
noncomputable section
namespace HH9
open HH8
open HHRates HHField

theorem am_delta {u d : ℝ} (hu : -4 ≤ u) (hv : u ≤ 16)
    (hd : |d| ≤ 1/100) :
    |am (u+d)-am u-(-farSlope ((25-u)/10)/10)*d| ≤ 5/100*d^2 := by
  have a : |(25-u)/10| ≤ 3 := abs_le.mpr (by constructor <;> linarith)
  have b : 1/10 ≤ |(25-u)/10| := le_trans (by linarith) (le_abs_self _)
  have e : |(-d/10)| ≤ 1/10 := by rw [abs_div,abs_neg]; norm_num; linarith
  have h := psi_far a b e
  unfold am farSlope
  rw [show (25-(u+d))/10 = (25-u)/10 + -d/10 by ring]
  convert h using 1
  · congr 1; ring
  · ring

theorem an_delta {u d sn : ℝ} (hu : -4 ≤ u) (hv : u ≤ 16)
    (hd : |d| ≤ 1/100) (hs : NSlope ((10-u)/10) sn) :
    |an (u+d)-an u-(-sn/100)*d| ≤ 5/1000*d^2 + 1/10^12*|d| := by
  have a : |(10-u)/10| ≤ 3 := abs_le.mpr (by constructor <;> linarith)
  have e : |(-d/10)| ≤ 1/10 := by rw [abs_div,abs_neg]; norm_num; linarith
  have h : |ψ ((10-u)/10 + -d/10) - ψ ((10-u)/10) - sn*(-d/10)| ≤
      5*(-d/10)^2 + 1/10^10*|(-d/10)| := by
    rcases hs with ⟨b,rfl⟩|⟨b,rfl⟩
    · exact (psi_far a b e).trans (le_add_of_nonneg_right (by positivity))
    · exact psi_near b e
  unfold an
  rw [show ψ ((10-(u+d))/10)/10 - ψ ((10-u)/10)/10 - -sn/100*d =
      (ψ ((10-u)/10 + -d/10) - ψ ((10-u)/10) - sn*(-d/10))/10 by
        rw [show (10-(u+d))/10 = (10-u)/10 + -d/10 by ring]; ring,abs_div]
  apply (div_le_div_of_nonneg_right h (abs_nonneg _)).trans
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<10)]
  exact le_of_eq (by ring)

private theorem gate_residue {a b a' b' da db d g z A B L K : ℝ}
    (hg : 0 ≤ g) (hu : g ≤ 1)
    (ha : |a' - a - da*d| ≤ A) (hb : |b' - b - db*d| ≤ B)
    (la : |a' - a| ≤ L) (lb : |b' - b| ≤ K) :
    |gate a' b' (g+z) - gate a b g -
      ((da*(1-g) - db*g)*d + (-a-b)*z)| ≤ A+B+(L+K)*|z| := by
  rw [show gate a' b' (g+z) - gate a b g - ((da*(1-g) - db*g)*d + (-a-b)*z) =
      (a' - a - da*d)*(1-g) - (b' - b - db*d)*g - ((a'-a)+(b'-b))*z by unfold gate; ring]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hg,abs_of_nonneg (sub_nonneg.mpr hu)]
  exact add_le_add (add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (by linarith : 1-g ≤ 1)).trans ha)
    ((mul_le_of_le_one_right (abs_nonneg _) hu).trans hb))
    (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add la lb)) (abs_nonneg _))

theorem gm_remainder {u g d z U G : ℝ}
    (hu : -4 ≤ u) (hv : u ≤ 16) (hg : 0 ≤ g) (hl : g ≤ 1)
    (hd : |d| ≤ U) (hw : U ≤ 1/100) (hz : |z| ≤ G) :
    |gate (am (u+d)) (bm (u+d)) (g+z) - gate (am u) (bm u) g -
      ((-farSlope ((25-u)/10)*(1-g)/10 + bm u*g/18)*d + (-am u-bm u)*z)| ≤
      8/100*U^2 + 1/2*U*G := by
  obtain ⟨b,c⟩ := bm_delta hu (hd.trans hw)
  have l := am_lip (u+d) u
  rw [add_sub_cancel_left] at l
  have a := gate_residue (z:=z) hg hl (am_delta hu hv (hd.trans hw)) b l c
  rw [show -farSlope ((25-u)/10)*(1-g)/10 + bm u*g/18 =
            -farSlope ((25-u)/10)/10*(1-g) - -bm u/18*g by ring]
  apply a.trans
  have ub := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs] at ub
  have v := mul_le_mul hd hz (abs_nonneg _) ((abs_nonneg _).trans hd)
  linarith only [ub,v,sq_nonneg U]

theorem gn_remainder {u g d z U G sn : ℝ}
    (hu : -4 ≤ u) (hv : u ≤ 16) (hg : 0 ≤ g) (hl : g ≤ 1)
    (hd : |d| ≤ U) (hw : U ≤ 1/100) (hz : |z| ≤ G)
    (hs : NSlope ((10-u)/10) sn) :
    |gate (an (u+d)) (bn (u+d)) (g+z) - gate (an u) (bn u) g -
      ((-sn*(1-g)/100 + bn u*g/80)*d + (-an u-bn u)*z)| ≤
      6/1000*U^2 + 2/100*U*G + 1/10^12*U := by
  obtain ⟨b,c⟩ := bn_delta hu (hd.trans hw)
  have l := an_lip (u+d) u
  rw [add_sub_cancel_left] at l
  have a := gate_residue (z:=z) hg hl (an_delta hu hv (hd.trans hw) hs) b l c
  rw [show -sn*(1-g)/100 + bn u*g/80 = -sn/100*(1-g) - -bn u/80*g by ring]
  apply a.trans
  have ub := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs] at ub
  have v := mul_le_mul hd hz (abs_nonneg _) ((abs_nonneg _).trans hd)
  linarith only [ub,v,hd]

end HH9
#print axioms HH9.gm_remainder
#print axioms HH9.gn_remainder

````

### `formal/JBound9.lean`

````lean
<!-- R9 formal/JBound9.lean 5331 eebdfc4b5fa8bdc27780073ee210ac18af3e1cf4422b5cadcf70dd0be13ed003 -->
import JValue9
import JacApprox8
import Certified9
import Box9
import Tol8

/-!
# From integer residuals to local field and Jacobian bounds

The wider field region permits voltage up to 16 and keeps the
sodium activation argument at least 9/10 away from the removable
singularity. The potassium branch uses the same two tests as before.
-/
noncomputable section
namespace HH9
open HH8
open Set HHField HHRates HHTrial

theorem resid9 {p : Packet} (ok : HH9.audit p = true) (an : HHTrial.anOK p.y.u p.e.an p.r.an p.D = true)
    (h : 10^36 ≤ p.D) : ∀ s ∈ Icc (0:ℝ) (1/16), ∀ i,
    |HHField.field HH26.J0 (p.ref s) i - p.vel s i| ≤ 1/10^29 := by
  have big : (10:ℝ)^36 ≤ p.D := by exact_mod_cast h
  have d : (0:ℝ) < p.D := lt_of_lt_of_le (by norm_num) big
  intro t ht i
  exact (HH9.audit_residual ok an t ht i).trans
    ((div_le_iff₀ d).mpr (by linarith only [big]))

set_option maxHeartbeats 1400000 in
theorem jac_approx {p : Packet} {t : ℝ} {near : Bool} (ok : HH9.audit p = true)
    (an : anOK p.y.u p.e.an p.r.an p.D = true) (hd : 10^36 ≤ p.D)
    (ht : t ∈ Icc (0:ℝ) (1/16)) (box : FieldBox (p.ref t))
    (hz : if near then |(10 - p.ref t 0)/10| ≤ 1/4 else 1/10 ≤ |(10 - p.ref t 0)/10|) :
    ∃ sn, NSlope ((10 - p.ref t 0)/10) sn ∧ ∀ i j,
      |jac (p.ref t) (farSlope ((25-p.ref t 0)/10)) sn i j - jTrial p t near i j| ≤ 1/10^20 := by
  let u := p.ref t 0
  let x := (25-u)/10
  let z := (10-u)/10
  have d : (10:ℝ)^36 ≤ p.D := by exact_mod_cast hd
  have dr : 0 < (p.D:ℝ) := by linarith only [d]
  have err : (100000:ℝ)/p.D ≤ 1/10^31 :=
    (div_le_iff₀ dr).mpr (by linarith only [d])
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆⟩ := HH9.rate_sound ok an ht
  have a : |atP p.r.am t - HHField.am u| ≤ 1/10^31 := r₁.trans err
  have b : |atP p.r.bm t - HHField.bm u| ≤ 1/10^31 := r₂.trans err
  have c : |atP p.r.an t - HHField.an u| ≤ 1/10^31 := r₃.trans err
  have f : |atP p.r.bn t - HHField.bn u| ≤ 1/10^31 := r₄.trans err
  have g : |atP p.r.ah t - HHField.ah u| ≤ 1/10^31 := r₅.trans err
  have k : |atP p.r.bh t - HHField.bh u| ≤ 1/10^31 := r₆.trans err
  obtain ⟨l,h,m,M,n,N,o,O⟩ := box
  change -4 ≤ u at l
  change u ≤ 16 at h
  have hm : |x| ≤ 3 := by
    unfold x
    exact abs_le.mpr ⟨by linarith only [h],by linarith only [l]⟩
  have hn : |z| ≤ 3 := by
    unfold z
    exact abs_le.mpr ⟨by linarith only [h],by linarith only [l]⟩
  have hx : 1/10 ≤ |x| := le_trans (by unfold x; linarith only [h]) (le_abs_self _)
  have xm : |ψ x - atP p.r.am t| ≤ 1/10^30 := by
    rw [abs_sub_comm]
    exact a.trans (by norm_num)
  have zn : |ψ z - 10*atP p.r.an t| ≤ 1/10^30 := by
    rw [show ψ z - 10*atP p.r.an t = -10*(atP p.r.an t - HHField.an u) by
          unfold HHField.an z; ring,abs_mul,abs_of_nonpos (by norm_num : (-10:ℝ) ≤ 0)]
    exact (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ -(-10))).trans (by norm_num)
  have sm := LinearRate.estimate (near:=false) hm hx xm
  have sn := LinearRate.estimate (near:=near) hn hz zn
  refine ⟨polySlope z (ψ z) near,?_,?_⟩
  · cases near
    · exact Or.inl ⟨hz,rfl⟩
    · exact Or.inr ⟨hz,rfl⟩
  · have mt := LinearRate.gate_pos m (M.trans (by norm_num)) (by norm_num : (1:ℝ)≤10)
      (by norm_num : (1:ℝ)≤18) sm b
    have nt := LinearRate.gate_pos n (N.trans (by norm_num)) (by norm_num : (1:ℝ)≤100)
      (by norm_num : (1:ℝ)≤80) sn f
    have ot := LinearRate.gate_neg o (O.trans (by norm_num)) g (LinearRate.beta k)
    have nonneg : (0:ℝ) ≤ 1/10^20 := by norm_num
    simp only [jac,jTrial,Matrix.of_apply,Fin.forall_fin_succ,Fin.forall_fin_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,sub_self,abs_zero,nonneg,true_and,and_true]
    exact ⟨⟨mt,LinearRate.loss a b⟩,⟨nt,LinearRate.loss c f⟩,ot,LinearRate.loss g k⟩

private theorem combine {a b c w : ℝ} {i j : Fin 4}
    (approx : |a-b| ≤ 1/10^20)
    (lower : (if i = 0 then (1:ℝ) else 1/10) ≤ |w|)
    (weighted : |w*b - w*c| ≤ 1 / ((if i = 0 then 2*10^7 else 125*10^9 : ℕ) : ℝ)) :
    |a-c| ≤ jtol i j := by
  rw [← mul_sub,abs_mul] at weighted
  have vv := (mul_le_mul_of_nonneg_right lower (abs_nonneg (b-c))).trans weighted
  apply (abs_sub_le a b c).trans
  simp only [jtol,Matrix.of_apply]
  by_cases h : i=0
  · simp only [if_pos h] at vv ⊢
    norm_num at vv
    linarith only [approx,vv]
  · simp only [if_neg h] at vv ⊢
    norm_num at vv
    linarith only [approx,vv]

theorem j_bound {p : HHTrial.Packet} {J : PM} (ok : HH9.audit p = true)
    (an : HHTrial.anOK p.y.u p.e.an p.r.an p.D = true) (bx : boxOK p = true)
    (h : jOK p J (nearN p) = true) :
    ∀ s ∈ Icc (0:ℝ) (1/16), FieldBox (p.ref s) ∧
    ∃ sn, NSlope ((10 - p.ref s 0)/10) sn ∧ ∀ i j,
    |jac (p.ref s) (farSlope ((25 - p.ref s 0)/10)) sn i j - pm J s i j| ≤ jtol i j := by
  intro s hs
  obtain ⟨box,hz,hd⟩ := box_sound bx hs
  obtain ⟨sn,ns,est⟩ := jac_approx ok an hd hs box hz
  refine ⟨box,sn,ns,?_⟩
  intro i j
  unfold jOK at h
  have b := RP.bound ((of_decide_eq_true h) i j) (by split <;> norm_num) hs
  rw [RP.val_sub,RP.val_mul,RP.val_coef,target_val box hz] at b
  exact combine (est i j) (weight_bound box hz i j) b

end HH9
#print axioms HH9.j_bound
#print axioms HH9.resid9

````

### `formal/JValue9.lean`

````lean
<!-- R9 formal/JValue9.lean 2613 93ced8ee7a662f35ea3ce67a7fb6f34fa19a633799c6938e34c4002fe7a78e85 -->
import JValue8
import FieldDefs9

/-! # The cleared Jacobian stays well-defined in the wider field domain -/
noncomputable section
namespace HH9
open HH8
open HHTrial RP

theorem weight_bound {p : HHTrial.Packet} {s : ℝ} {near : Bool}
    (box : FieldBox (p.ref s))
    (hz : if near then |(10 - p.ref s 0)/10| ≤ 1/4 else 1/10 ≤ |(10 - p.ref s 0)/10|)
    (i j : Fin 4) :
    (if i=0 then (1:ℝ) else 1/10) ≤ |RP.val s (weight p near i j)| := by
  by_cases h : j = 0 ∧ i = 1
  · rw [weight,if_pos h,val_zz,h.2]
    norm_num
    exact le_trans (by linarith only [box.2.1]) (le_abs_self _)
  by_cases h' : j = 0 ∧ i = 2 ∧ near = false
  · rw [weight,if_neg h,if_pos h',val_zz,h'.2.1]
    rw [h'.2.2] at hz
    norm_num at hz ⊢
    exact hz
  rw [weight,if_neg h,if_neg h',val_con]
  split <;> norm_num

private theorem pm_row {z : ℝ} (hz : z ≠ 0) (a b m : ℝ) :
    -1/10*a*(1-a-z)*(1-m) + 1/18*b*m*z =
    z * (-polySlope z a false*(1-m)/10 + b*m/18) := by
  simp only [polySlope,Bool.false_eq_true,if_false]
  field_simp

private theorem pn_row {z : ℝ} (hz : z ≠ 0) (a b n : ℝ) :
    -1/100*(10*a*(1-10*a-z))*(1-n) + 1/80*b*n*z =
    z * (-polySlope z (10*a) false*(1-n)/100 + b*n/80) := by
  simp only [polySlope,Bool.false_eq_true,if_false]
  field_simp

set_option maxHeartbeats 2400000 in
theorem target_val {p : HHTrial.Packet} {s : ℝ} {near : Bool}
    (box : FieldBox (p.ref s))
    (hz : if near then |(10 - p.ref s 0)/10| ≤ 1/4 else 1/10 ≤ |(10 - p.ref s 0)/10|)
    (i j : Fin 4) :
    RP.val s (target p near i j) = RP.val s (weight p near i j) * jTrial p s near i j := by
  have m : (25 - atP p.y.u s)/10 ≠ 0 := by
    have v : atP p.y.u s ≤ 16 := box.2.1
    linarith only [v]
  have n : near = false → (10 - atP p.y.u s)/10 ≠ 0 := by
    intro h
    rw [h] at hz
    exact abs_pos.mp ((by norm_num : (0:ℝ) < 1/10).trans_le hz)
  fin_cases i <;> fin_cases j <;>
    simp [weight,target,jTrial,val_mul,val_sub,val_add,val_con,val_frac,val_zz,
      val_center,Packet.ref,Q.get] <;> try (ring_nf; done)
  · exact Or.inl (Or.inl (by ring))
  · exact Or.inl (by ring)
  · exact Or.inl (by ring)
  · simpa using pm_row m (atP p.r.am s) (atP p.r.bm s) (atP p.y.m s)
  · cases near with
    | false =>
      simp [val_mul,val_con,val_sub,val_frac,val_zz,val_center,Packet.ref,Q.get]
      simpa using pn_row (n rfl) (atP p.r.an s) (atP p.r.bn s) (atP p.y.n s)
    | true =>
      simp [polySlope,val_con,val_mul,val_frac,val_sub,val_series,val_zz,val_center,Packet.ref,Q.get]
      ring

end HH9
#print axioms HH9.target_val
#print axioms HH9.weight_bound

````

### `formal/Join9.lean`

````lean
<!-- R9 formal/Join9.lean 16991 0a2f0c79db09e2ccf2c1f9c1cc16f85896d36160d699bad4a6abd0d43fbaa5c5 -->
import StripMap8

/-!
# Concatenating tilted crossings at nearby currents

A finite sequence of verified edges gives a compact set of launches that
traverse the specified patches in order. The current is part of this set.
The whole history of return states and times is continuous on it. Every
path across the initial patch contains a closed subinterval that follows
the itinerary and reaches both marked faces of the terminal patch.
-/
noncomputable section
namespace HH9
open Set HHHit HH26 HHSection HH8

/-- Iterate at the same input current throughout. -/
def visit : ℕ → Aug → State
  | 0, z => z.2
  | k+1, z => nextAt z.1 (visit k z)

def recordAt (k : ℕ) (z : Aug) : Aug := (z.1,visit k z)
def intervalTime (k : ℕ) (z : Aug) := elapsed (recordAt k z)

def totalTime : ℕ → Aug → ℝ
  | 0, _ => 0
  | k+1, z => totalTime k z + intervalTime k z

def nominal (p : ℕ → ℤ) : ℕ → ℝ
  | 0 => 0
  | k+1 => nominal p k + T (p k)

def stays (p : ℕ → ℤ) (n : ℕ) (δ : ℝ) : Set Aug :=
  {z | |z.1 - J0| ≤ δ ∧ ∀ k ≤ n, visit k z ∈ patch (p k)}

def follows (p : ℕ → ℤ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ k < n, ∀ J, |J - J0| ≤ δ → StripAt J (p k) (p (k+1))

def throughPath (p : ℕ → ℤ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ J, |J-J0| ≤ δ → ∀ a b : ℝ, a ≤ b → ∀ g : ℝ → State,
    ContinuousOn g (Icc a b) → MapsTo g (Icc a b) (patch (p 0)) →
    HH.Ends (ν (p 0) (g a)) (ν (p 0) (g b)) →
    ∃ u w, a ≤ u ∧ u ≤ w ∧ w ≤ b ∧
      MapsTo (fun s => (J,g s)) (Icc u w) (stays p n δ) ∧
      ContinuousOn (fun s => visit n (J,g s)) (Icc u w) ∧
      HH.Ends (ν (p n) (visit n (J,g u))) (ν (p n) (visit n (J,g w)))

def throughLine (p : ℕ → ℤ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ J, |J-J0| ≤ δ → ∀ b ∈ U, ∀ c ∈ U, ∀ r ∈ U,
    ∃ s ∈ U, (J,tilt (p 0) (s,b,c)) ∈ stays p n δ ∧
      ν (p n) (visit n (J,tilt (p 0) (s,b,c))) = r

namespace Route
variable {p : ℕ → ℤ} {n k : ℕ} {δ : ℝ} {z : Aug}

theorem shrink (h : k ≤ n) : stays p n δ ⊆ stays p k δ :=
  fun _ hz => ⟨hz.1,fun i hi => hz.2 i (hi.trans h)⟩

theorem extend (h : z ∈ stays p n δ) (f : visit (n+1) z ∈ patch (p (n+1))) :
    z ∈ stays p (n+1) δ := by
  refine ⟨h.1,?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl|lt
  · exact f
  · exact h.2 i (Nat.le_of_lt_succ lt)

theorem interval (valid : ∀ k ≤ n, Valid (p k))
    (edges : ∀ k < n, TiltedEdge (p k) (p (k+1))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ follows p n δ := by
  induction n with
  | zero =>
    exact ⟨1/1000,by norm_num,le_rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨d,hd,small,all⟩ := ih
      (fun i hi => valid i (Nat.le_succ_of_le hi))
      (fun i hi => edges i (Nat.lt_succ_of_lt hi))
    obtain ⟨e,he,_,_,_,last⟩ := strip_map (valid n (Nat.le_succ n))
      (valid _ le_rfl) (edges n (Nat.lt_succ_self _))
    refine ⟨min d e,lt_min hd he,(min_le_left _ _).trans small,?_⟩
    intro i hi J hJ
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact (last J (le_min_iff.mp hJ).2).1
    · exact all i lt J (le_min_iff.mp hJ).1

theorem paths (valid : ∀ k ≤ n, Valid (p k)) (small : δ ≤ 1/1000)
    (all : follows p n δ) : throughPath p n δ := by
  intro J hJ a b hab g gc gm ends
  induction n with
  | zero =>
    refine ⟨a,b,le_rfl,hab,le_rfl,?_,gc,ends⟩
    intro t ht
    refine ⟨hJ,?_⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact gm ht
  | succ n ih =>
    obtain ⟨l,r,al,lr,rb,live,cc,ee⟩ := ih
      (fun k hk => valid k (Nat.le_succ_of_le hk))
      (fun k hk => all k (Nat.lt_succ_of_lt hk))
    have step := cross_at (valid n (Nat.le_succ n)) (valid _ le_rfl)
      (hJ.trans small) (all n (Nat.lt_succ_self _) J hJ)
    obtain ⟨u,w,lu,uw,wr,cp,mp,endp⟩ := step l r lr
      (fun s => visit n (J,g s)) cc (fun _ hx => (live hx).2 n le_rfl) ee
    exact ⟨u,w,al.trans lu,uw,wr.trans rb,
      fun _ hx => extend (live (Icc_subset_Icc lu wr hx)) (mp hx),cp,endp⟩

theorem lines (hi : Valid (p 0)) (cross : throughPath p n δ) : throughLine p n δ := by
  intro J hJ b hb c hc r hr
  let g : ℝ → State := fun u => tilt (p 0) (u,b,c)
  have gc : Continuous g :=
    (tilt_cont _).comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have gm : MapsTo g U (patch (p 0)) := fun t ht => ⟨(t,b,c),⟨ht,hb,hc⟩,rfl⟩
  have e : HH.Ends (ν (p 0) (g (-1))) (ν (p 0) (g 1)) :=
    Or.inl ⟨read_tilt hi _,read_tilt hi _⟩
  obtain ⟨u,w,lo,uw,hi',mp,cp,ends⟩ := cross J hJ (-1) 1 (by norm_num) g gc.continuousOn gm e
  let f : ℝ → ℝ := fun s => ν (p n) (visit n (J,g s))
  have fc : ContinuousOn f (Icc u w) := (nu_cont _).comp_continuousOn cp
  change HH.Ends (f u) (f w) at ends
  have rr : r ∈ f '' Icc u w := by
    rcases ends with ⟨l,h⟩|⟨h,l⟩
    · exact intermediate_value_Icc uw fc (show r ∈ Icc (f u) (f w) by rw [l,h]; exact hr)
    · exact intermediate_value_Icc' uw fc (show r ∈ Icc (f w) (f u) by rw [l,h]; exact hr)
  obtain ⟨s,hs,eq⟩ := rr
  exact ⟨s,Icc_subset_Icc lo hi' hs,mp hs,eq⟩


structure Inputs (p : ℕ → ℤ) (n : ℕ) (δ : ℝ) : Prop where
  valid : ∀ k ≤ n, Valid (p k)
  small : δ ≤ 1/1000
  all : follows p n δ

namespace Inputs
variable (h : Inputs p n δ)
include h

theorem cut (l : k ≤ n) : Inputs p k δ :=
  ⟨fun i hi => h.valid i (hi.trans l),h.small,fun i hi => h.all i (hi.trans_le l)⟩

theorem starts (l : k < n) (hz : z ∈ stays p k δ) :
    Joint.StartsAt (recordAt k z) :=
  Joint.starts (h.valid k l.le) (hz.1.trans h.small) (h.all k l _ hz.1) (hz.2 k le_rfl)

theorem continuous_visit (l : k ≤ n) : ContinuousOn (visit k) (stays p k δ) := by
  induction k with
  | zero => exact continuous_snd.continuousOn
  | succ k ih =>
    have c : ContinuousOn (recordAt k) (stays p k δ) :=
      continuous_fst.continuousOn.prodMk (ih (Nat.le_of_succ_le l))
    exact (Joint.continuous_arrival.comp c
      (fun _ hz => h.starts l hz)).mono (shrink (Nat.le_succ _))

theorem continuous_interval (l : k < n) :
    ContinuousOn (intervalTime k) (stays p n δ) := by
  have c : ContinuousOn (recordAt k) (stays p k δ) :=
    continuous_fst.continuousOn.prodMk (h.continuous_visit l.le)
  exact (Joint.continuous_elapsed.comp c (fun _ hz => h.starts l hz)).mono (shrink l.le)

theorem continuous_time (l : k ≤ n) :
    ContinuousOn (totalTime k) (stays p n δ) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih => exact (ih (Nat.le_of_succ_le l)).add (h.continuous_interval l)

theorem compact : IsCompact (stays p n δ) := by
  induction n with
  | zero =>
    have eq : stays p 0 δ = Icc (J0-δ) (J0+δ) ×ˢ patch (p 0) := by
      ext z
      constructor
      · intro hz
        obtain ⟨a,b⟩ := abs_le.mp hz.1
        exact ⟨⟨by linarith only [a],by linarith only [b]⟩,hz.2 0 le_rfl⟩
      · intro hz
        refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩
        · linarith only [hz.1.1]
        · linarith only [hz.1.2]
        · intro i hi
          rw [Nat.eq_zero_of_le_zero hi]
          exact hz.2
    rw [eq]
    exact isCompact_Icc.prod (patch_compact _)
  | succ n ih =>
    have prev := ih (h.cut (Nat.le_succ n))
    have c : ContinuousOn (recordAt n) (stays p n δ) :=
      continuous_fst.continuousOn.prodMk (h.continuous_visit (Nat.le_succ _))
    have c' : ContinuousOn (visit (n+1)) (stays p n δ) :=
      Joint.continuous_arrival.comp c (fun _ hz => h.starts (Nat.lt_succ_self _) hz)
    have eq : stays p (n+1) δ = stays p n δ ∩ visit (n+1) ⁻¹' patch (p (n+1)) := by
      ext z
      exact ⟨fun hz => ⟨shrink (Nat.le_succ _) hz,hz.2 _ le_rfl⟩,fun hz => extend hz.1 hz.2⟩
    rw [eq]
    exact prev.of_isClosed_subset
      (c'.preimage_isClosed_of_isClosed prev.isClosed (patch_compact _).isClosed) inter_subset_left

theorem injective (l : k ≤ n) : InjOn (recordAt k) (stays p n δ) := by
  induction k with
  | zero => exact fun _ _ _ _ eq => eq
  | succ k ih =>
    rintro ⟨J,x⟩ hx ⟨L,y⟩ hy eq
    obtain ⟨ej,ee⟩ := Prod.mk.inj eq
    change J = L at ej
    subst L
    have a := h.starts l (shrink (Nat.le_of_succ_le l) hx)
    have b := h.starts l (shrink (Nat.le_of_succ_le l) hy)
    exact ih (Nat.le_of_succ_le l) hx hy (Prod.ext rfl (Joint.injective a b ee))

theorem embed (l : k ≤ n) :
    ∃ f : stays p n δ ≃ₜ (recordAt k '' stays p n δ), ∀ x, (f x).val = recordAt k x.val := by
  let : CompactSpace (stays p n δ) := isCompact_iff_compactSpace.mp h.compact
  have bij : BijOn (recordAt k) (stays p n δ) (recordAt k '' stays p n δ) :=
    ⟨mapsTo_iff_image_subset.mpr (Subset.refl _),h.injective l,Subset.refl _⟩
  have ct : ContinuousOn (recordAt k) (stays p n δ) :=
    continuous_fst.continuousOn.prodMk ((h.continuous_visit l).mono (shrink l))
  have c := ct.mapsToRestrict bij.1
  exact ⟨(Equiv.ofBijective _ bij.bijective).toHomeomorphOfContinuousClosed c c.isClosedMap,
    fun _ => rfl⟩

theorem first (l : k < n) (hz : z ∈ stays p n δ) :
    FirstAt z.1 (visit k z) (intervalTime k z) ∧ |intervalTime k z - T (p k)| < eta := by
  obtain ⟨q,hq,eq⟩ := hz.2 k l.le
  obtain ⟨_,t,f,b,_⟩ := h.all k l _ hz.1 _ hq
  rw [eq] at f
  have d : intervalTime k z = t := Joint.duration f
  rw [d]
  exact ⟨f,b⟩

theorem physical (l : k ≤ n) (hz : z ∈ stays p n δ) :
    0 ≤ totalTime k z ∧ flow z.1 (z.2,totalTime k z) = visit k z := by
  have comp := flow_complete (show Wide z.1 from hz.1.trans h.small)
  have safe : Safe z.2 := (launch (h.valid 0 (Nat.zero_le n))
    (patch_sub (h.valid 0 (Nat.zero_le n)) (hz.2 0 (Nat.zero_le n)))).1
  induction k with
  | zero => exact ⟨le_rfl,comp.start z.2⟩
  | succ k ih =>
    obtain ⟨pos,eq⟩ := ih (Nat.le_of_succ_le l)
    have f := (h.first l hz).1
    refine ⟨add_nonneg pos f.pos.le,?_⟩
    rw [totalTime,comp.add safe pos f.pos.le,eq,visit,Joint.returned f]

theorem estimate (l : k ≤ n) (hk : 0 < k) (hz : z ∈ stays p n δ) :
    |totalTime k z - nominal p k| < k * eta := by
  suffices le : ∀ j ≤ n, |totalTime j z - nominal p j| ≤ j * eta by
    cases k with
    | zero => exact (Nat.not_lt_zero _ hk).elim
    | succ j =>
      rw [totalTime,nominal,add_sub_add_comm,Nat.cast_succ,add_mul,one_mul]
      exact (abs_add_le _ _).trans_lt
        (add_lt_add_of_le_of_lt (le j (Nat.le_of_succ_le l)) (h.first l hz).2)
  intro j lj
  induction j with
  | zero => simp [totalTime,nominal]
  | succ j ih =>
    rw [totalTime,nominal,add_sub_add_comm,Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le lj)) (h.first lj hz).2.le)

end Inputs
end Route


/-- A common positive lower bound for the length of a crossing
interval on every straight launch line, including the boundary lines. -/
def uniformSpan (p : ℕ → ℤ) (n : ℕ) (δ : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ J, |J-J0| ≤ δ → ∀ b ∈ U, ∀ c ∈ U,
    ∃ u w : ℝ, -1 ≤ u ∧ ε ≤ w-u ∧ w ≤ 1 ∧
      MapsTo (fun s => (J,tilt (p 0) (s,b,c))) (Icc u w) (stays p n δ) ∧
      HH.Ends (ν (p n) (visit n (J,tilt (p 0) (u,b,c))))
        (ν (p n) (visit n (J,tilt (p 0) (w,b,c))))

namespace Route
variable {p : ℕ → ℤ} {n k : ℕ} {δ : ℝ} {z : Aug}

theorem width (h : Inputs p n δ) (paths : throughPath p n δ) : uniformSpan p n δ := by
  let launchAt : ℝ × Y → Aug := fun v => (v.1,tilt (p 0) v.2)
  let last : ℝ × Y → ℝ := fun v => ν (p n) (visit n (launchAt v))
  let box := Icc (J0-δ) (J0+δ) ×ˢ cube
  let live := box ∩ launchAt ⁻¹' stays p n δ
  have uc : IsCompact U := isCompact_Icc
  have bc : IsCompact box := isCompact_Icc.prod (uc.prod (uc.prod uc))
  have lc : Continuous launchAt := continuous_fst.prodMk ((tilt_cont _).comp continuous_snd)
  have hc : IsCompact live := bc.inter_right (h.compact.isClosed.preimage lc)
  have fc : ContinuousOn last live :=
    (nu_cont _).comp_continuousOn ((h.continuous_visit le_rfl).comp
      lc.continuousOn (fun _ hv => hv.2))
  obtain ⟨ε,he,small⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous fc) 1 (by norm_num)
  refine ⟨ε,he,?_⟩
  intro J hJ b hb c hc
  let g : ℝ → State := fun u => tilt (p 0) (u,b,c)
  have gc : Continuous g :=
    (tilt_cont _).comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have gm : MapsTo g U (patch (p 0)) := fun t ht => ⟨(t,b,c),⟨ht,hb,hc⟩,rfl⟩
  have e : HH.Ends (ν (p 0) (g (-1))) (ν (p 0) (g 1)) :=
    Or.inl ⟨read_tilt (h.valid 0 (Nat.zero_le _)) _,read_tilt (h.valid 0 (Nat.zero_le _)) _⟩
  obtain ⟨u,w,lo,uw,hi',mp,_,ends⟩ := paths J hJ (-1) 1 (by norm_num) g gc.continuousOn gm e
  refine ⟨u,w,lo,?_,hi',mp,ends⟩
  have inside (s : ℝ) (hs : s ∈ Icc u w) : (J,s,b,c) ∈ live := by
    obtain ⟨l,r⟩ := abs_le.mp hJ
    exact ⟨⟨⟨by linarith only [l],by linarith only [r]⟩,Icc_subset_Icc lo hi' hs,hb,hc⟩,mp hs⟩
  by_contra! lt
  have d : dist (J,u,b,c) (J,w,b,c) < ε := by
    rw [Prod.dist_eq,Prod.dist_eq,dist_self,dist_self,dist_comm u w,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr uw)]
    exact max_lt he (max_lt lt he)
  have bad := small _ (inside u (left_mem_Icc.mpr uw)) _ (inside w (right_mem_Icc.mpr uw)) d
  change HH.Ends (last (J,u,b,c)) (last (J,w,b,c)) at ends
  rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> norm_num [Real.dist_eq,l,r] at bad

end Route


/-- States and elapsed times can be read at every intermediate step
on the joint compact set. Recording the current makes each visit
a homeomorphism onto the corresponding image in augmented space. -/
structure History (p : ℕ → ℤ) (n : ℕ) (δ : ℝ) : Prop where
  compact : IsCompact (stays p n δ)
  state : ∀ k ≤ n, ContinuousOn (visit k) (stays p n δ)
  clock : ∀ k ≤ n, ContinuousOn (totalTime k) (stays p n δ)
  elapsed : ∀ k < n, ContinuousOn (intervalTime k) (stays p n δ)
  first : ∀ k < n, ∀ z ∈ stays p n δ,
    FirstAt z.1 (visit k z) (intervalTime k z) ∧ |intervalTime k z - T (p k)| < eta
  physical : ∀ k ≤ n, ∀ z ∈ stays p n δ,
    0 ≤ totalTime k z ∧ flow z.1 (z.2,totalTime k z) = visit k z
  estimate : ∀ k ≤ n, 0 < k → ∀ z ∈ stays p n δ,
    |totalTime k z - nominal p k| < k * eta
  embed : ∀ k ≤ n, ∃ f : stays p n δ ≃ₜ (recordAt k '' stays p n δ),
    ∀ x, (f x).val = recordAt k x.val
  paths : throughPath p n δ
  lines : throughLine p n δ
  width : uniformSpan p n δ

def Joined (p : ℕ → ℤ) (n : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ follows p n δ ∧ History p n δ

theorem history {p : ℕ → ℤ} {n : ℕ} {δ : ℝ} (h : Route.Inputs p n δ) :
    History p n δ := by
  have paths := Route.paths h.valid h.small h.all
  exact ⟨h.compact,fun _ l => (h.continuous_visit l).mono (Route.shrink l),
    fun _ l => h.continuous_time l,fun _ l => h.continuous_interval l,
    fun _ l _ hz => h.first l hz,fun _ l _ hz => h.physical l hz,
    fun _ l pos _ hz => h.estimate l pos hz,fun _ l => h.embed l,
    paths,Route.lines (h.valid 0 (Nat.zero_le n)) paths,Route.width h paths⟩

theorem join (p : ℕ → ℤ) (n : ℕ) (valid : ∀ k ≤ n, Valid (p k))
    (edges : ∀ k < n, TiltedEdge (p k) (p (k+1))) : Joined p n := by
  obtain ⟨δ,pos,small,all⟩ := Route.interval valid edges
  exact ⟨δ,pos,small,all,history ⟨valid,small,all⟩⟩

abbrev itinerary : ℕ → ℤ := fun k => 7 + (k:ℤ)

theorem join_three (h7 : TiltedEdge 7 8) (h8 : TiltedEdge 8 9)
    (h9 : TiltedEdge 9 10) : Joined itinerary 3 := by
  apply join
  · intro k hk
    unfold Valid itinerary
    omega
  · intro k hk
    have c : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases c with rfl|rfl|rfl
    · exact h7
    · exact h8
    · exact h9

/-- Elapsed time in ms to the third upward return. -/
theorem elapsed_three {δ : ℝ} (h : History itinerary 3 δ) {z : Aug}
    (hz : z ∈ stays itinerary 3 δ) :
    50667958014/10^9 < totalTime 3 z ∧ totalTime 3 z < 50667958045/10^9 := by
  obtain ⟨a,b⟩ := abs_lt.mp (h.estimate 3 le_rfl (by decide) z hz)
  have lower : 50667958014/10^9 < nominal itinerary 3 - (3:ℕ) * eta ∧
      nominal itinerary 3 + (3:ℕ) * eta < 50667958045/10^9 := by
    rw [show nominal itinerary 3 = 0 + val (grid 18345191915479643520839039) +
        val (grid 16342832979398501281422795) + val (grid 15979933134836772223501442) by rfl]
    norm_num [val,grid,eta,B,HH26.S]
  have bound : |totalTime 3 z - nominal itinerary 3| < ((3:ℕ):ℝ) * eta := abs_lt.mpr ⟨a,b⟩
  obtain ⟨l,r⟩ := abs_lt.mp bound
  refine ⟨lower.1.trans ?_,lt_trans ?_ lower.2⟩
  · rw [sub_eq_add_neg,add_comm]
    exact lt_sub_iff_add_lt.mp l
  · rw [add_comm]
    exact sub_lt_iff_lt_add.mp r

end HH9

#print axioms HH9.join
#print axioms HH9.join_three
#print axioms HH9.elapsed_three


````

### `formal/Launch9.lean`

````lean
<!-- R9 formal/Launch9.lean 3008 c0e8ae86802961f2e0b8e022590b81c95e3deafccafcecf11da0e9bdaba69e60 -->
import LocalCore8
import WrapEnds8

/-!
# Launching an arbitrary signed strip

Only the seed equality, the three column rounding bounds and the two
residual budgets refer to the specific numerical data.
-/
noncomputable section
namespace HH9
open HH8 Matrix HHLink HHSection HH26 HHTrial

namespace Launch

def raw (i : ℤ) (r : Y) : Fin 3 → ℝ :=
  ![r.1*α i,r.1*β i+r.2.1,r.1*γ i+r.2.2]

def exactMap (i : ℤ) : T3 := Matrix.of ![(fun _ => 0),raw i M,raw i N,raw i H]

variable {i : ℤ} {p : Packet} {a : Frame}

theorem reference (ok : seed i p = true) : p.ref 0 = pack (center i) := by
  unfold seed at ok
  funext k
  rw [Packet.ref,HHTrial.zero,launchCoord_eq]
  apply (div_eq_div_iff HHTrial.pos.ne' (by norm_num [HH26.S])).mpr
  exact_mod_cast ((of_decide_eq_true ok) k).1.symm

theorem initial_map (q : Y) (ok : seed i p = true) :
    HH8.δ (tilt i q) 0 p 0 = exactMap i *ᵥ Gram.params q := by
  have z : HHTrial.time 0 = 0 := by norm_num [HHTrial.time]
  rw [HH8.δ,z,zero_add,traj,HH26.complete.start,reference ok]
  funext k
  fin_cases k <;>
    simp [pack,tilt,point,expand,dot,center,exactMap,raw,Gram.params,mulVec,dotProduct,
      Fin.sum_univ_succ] <;> ring

def Rounded (i : ℤ) (a : Frame) : Prop :=
  ∀ k, (∑ j, |(exactMap i-liftV a.V) k j|) ≤ vec HH8.Ends.three k

def startOK (i : ℤ) (p : Packet) (w : Frame) : Bool :=
  seed i p && decide (∀ k, 3 ≤ w.R k ∧ Wrap.wt (w.D k) HH8.Ends.three ≤ HH8.S * w.r k)

theorem holds {q : Y} (unit : q ∈ cube) (ok : startOK i p a = true) (rd : Rounded i a) :
    a.holds (Gram.params q) (HH8.δ (tilt i q) 0 p 0) := by
  simp only [startOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨seeded,budget⟩ := ok
  rw [initial_map q seeded,Frame.holds,←Matrix.sub_mulVec]
  let x := (exactMap i - liftV a.V) *ᵥ Gram.params q
  have b (k : Fin 4) : |x k| ≤ vec HH8.Ends.three k :=
    (HHGram.cube_row (Gram.unit unit) _).trans (rd k)
  constructor
  · intro k
    exact (b k).trans (div_le_div_of_nonneg_right
      (Int.cast_le.mpr (budget k).1) hA.le)
  · intro k
    apply (HHGram.row_bound b (mat a.D k)).trans
    change (∑ j, |(a.D k j:ℝ)/HH8.S| * vec HH8.Ends.three j) ≤ vec a.r k
    rw [← Wrap.weight_scaled _ _ hS]
    have hp : (Wrap.wt (a.D k) HH8.Ends.three:ℝ) ≤ (HH8.S:ℝ)*a.r k := by
      exact_mod_cast (budget k).2
    exact (div_le_div_of_nonneg_right hp (mul_pos hS hA).le).trans_eq
      (mul_div_mul_left _ _ hS.ne')
end Launch

def Active (i : ℤ) (n : ℕ) (p : Packet) (a : Frame) : Prop :=
  ∀ q ∈ cube, HHTransit.Prior (tilt i q) n ∧ a.holds (Gram.params q) (HH8.δ (tilt i q) n p 0)

theorem start {i : ℤ} {p : Packet} {a : Frame} (hi : Valid i)
    (ok : Launch.startOK i p a = true) (rd : Launch.Rounded i a) : Active i 0 p a := by
  intro q hq
  have h := HH26.launch hi (HH26.patch_sub hi ⟨q,hq,rfl⟩)
  refine ⟨⟨h.1,h.2.1,?_⟩,Launch.holds hq ok rd⟩
  rw [show time 0 = 0 by norm_num [time]]
  exact .start
end HH9
#print axioms HH9.start

````

### `formal/Local9.lean`

````lean
<!-- R9 formal/Local9.lean 5039 d24297f4e64d9ca17fddce9c6a823715988b8659b46cfe4b35d43612c33c8c8a -->
import LocalCore8
import Field9

/-! # A first-exit enclosure for the larger voltage and gate domain -/
noncomputable section
namespace HH9
open HH8
open Set Matrix HHTrial HHHit HHLink

variable {x : State} {n : ℕ} {p : Packet}

/-- The local error budget separates the center residual, nonlinear remainder
and error in the coefficients of the approximate Jacobian. -/
theorem defect9 {w : RV} {s : ℝ} {J L jtol : RM}
    (resid : ∀ i, |HHField.field HH26.J0 (p.ref s) i - p.vel s i| ≤ 1/10^29)
    (small : ∀ i, |δ x n p s i| ≤ w i)
    (linear : ∀ i, |HHField.field HH26.J0 (p.ref s + δ x n p s) i -
      HHField.field HH26.J0 (p.ref s) i - (L *ᵥ δ x n p s) i| ≤ nonlinear w i)
    (approx : ∀ i j, |L i j - J i j| ≤ jtol i j) (i : Fin 4) :
    |δv x n p s i - (J *ᵥ δ x n p s) i| ≤
      1/10^29 + nonlinear w i + (∑ j, jtol i j * w j) := by
  have eq : δv x n p s i - (J *ᵥ δ x n p s) i =
      HHField.field HH26.J0 (p.ref s) i - p.vel s i +
      (HHField.field HH26.J0 (p.ref s + δ x n p s) i -
        HHField.field HH26.J0 (p.ref s) i - (L *ᵥ δ x n p s) i) +
      ((L-J) *ᵥ δ x n p s) i := by
    rw [sub_mulVec]
    simp only [δv,δ,field_eq,Pi.sub_apply,add_sub_cancel]
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (mvBound8 (M:=L-J) i (approx i) small))
  exact (abs_add_le _ _).trans (add_le_add (resid i) (linear i))

theorem lift9 {w0 w R z dz z0 : RV} {J Jabs jtol ftol F dF : RM}
    (initial : ∀ i, |z0 i| ≤ w0 i)
    (box : ∀ i, |z i| ≤ w i)
    (jmag : ∀ i j, |J i j| ≤ Jabs i j)
    (fdev : ∀ i j, |dF i j - (J * F) i j| ≤ ftol i j)
    (charge : ∀ i, 1/10^29 + nonlinear w i + (∑ j, jtol i j * w j) +
      (∑ j, ftol i j * w0 j) ≤ R i)
    (cost : ∀ i, |dz i - (J *ᵥ z) i| ≤ 1/10^29 + nonlinear w i + (∑ j, jtol i j * w j))
    (i : Fin 4) :
    |dz i - (dF *ᵥ z0) i| ≤ (∑ j, Jabs i j * |z j - (F *ᵥ z0) j|) + R i ∧
      |dz i| ≤ (∑ j, Jabs i j * w j) + R i := by
  have rem := mvBound8 (M:=dF-J*F) i (fdev i) initial
  constructor
  · have main : |(J *ᵥ (z - F *ᵥ z0)) i| ≤ ∑ j, Jabs i j * |z j - (F *ᵥ z0) j| :=
      mvBound8 (M:=J) (w:=fun j => |z j - (F *ᵥ z0) j|) i (jmag i) (fun _ => le_rfl)
    have eq : dz i - (dF *ᵥ z0) i = (J *ᵥ (z - F *ᵥ z0)) i +
        ((dz i - (J *ᵥ z) i) - ((dF - J*F) *ᵥ z0) i) := by
      rw [sub_mulVec,mulVec_sub,mulVec_mulVec]
      simp only [Pi.sub_apply]
      ring
    rw [eq]
    refine (abs_add_le _ _).trans (add_le_add main ?_)
    exact (abs_sub _ _).trans ((add_le_add (cost i) rem).trans (charge i))
  · calc
      _ = |(J *ᵥ z) i + (dz i - (J *ᵥ z) i)| := by rw [add_sub_cancel]
      _ ≤ _ := by
        refine (abs_add_le _ _).trans (add_le_add (mvBound8 (M:=J) i (jmag i) box) ?_)
        exact (cost i).trans ((le_add_of_nonneg_right ((abs_nonneg _).trans rem)).trans (charge i))

theorem localTube {x : State} {n : ℕ} {p : Packet}
    {F dF J : ℝ → RM} {w0 w e R : RV} {Fabs Jabs jtol ftol : RM}
    (safe : Safe x)
    (initial : ∀ i, |δ x n p 0 i| ≤ w0 i)
    (id0 : F 0 = 1)
    (df_ok : ∀ s ∈ Icc (0:ℝ) (1/16), ∀ i j, HasDerivAt (fun t => F t i j) (dF s i j) s)
    (fmag : ∀ s ∈ Icc (0:ℝ) (1/16), ∀ i j, |F s i j| ≤ Fabs i j)
    (posJ : ∀ i j, 0 ≤ Jabs i j)
    (posE : ∀ i, 0 < e i)
    (width : ∀ i, (∑ j, Fabs i j * w0 j) + e i < w i)
    (exit : ∀ i, (∑ j, Jabs i j * e j) + R i < 16 * e i)
    (resid : ∀ s ∈ Icc (0:ℝ) (1/16), ∀ i,
      |HHField.field HH26.J0 (p.ref s) i - p.vel s i| ≤ 1/10^29)
    (small : ∀ i, w i ≤ 1/100)
    (box : ∀ s ∈ Icc (0:ℝ) (1/16), FieldBox (p.ref s) ∧
      ∃ sn, NSlope ((10 - p.ref s 0)/10) sn ∧ ∀ i j,
        |jac (p.ref s) (farSlope ((25 - p.ref s 0)/10)) sn i j - J s i j| ≤ jtol i j)
    (jmag : ∀ s ∈ Icc (0:ℝ) (1/16), ∀ i j, |J s i j| ≤ Jabs i j)
    (fdev : ∀ s ∈ Icc (0:ℝ) (1/16), ∀ i j, |dF s i j - (J s * F s) i j| ≤ ftol i j)
    (charge : ∀ i, 1/10^29 + nonlinear w i + (∑ j, jtol i j * w j) +
      (∑ j, ftol i j * w0 j) ≤ R i) :
    ∀ s ∈ Icc (0:ℝ) (1/16), ∀ i, |δ x n p s i - (F s *ᵥ δ x n p 0) i| ≤ e i ∧
      |δ x n p s i| ≤ w i ∧ |δv x n p s i| ≤ (∑ j, Jabs i j * w j) + R i := by
  have both (s : ℝ) (hs : s ∈ Icc (0:ℝ) (1/16)) (small_z : ∀ i, |δ x n p s i| ≤ w i) :
      ∀ i, |δv x n p s i - (dF s *ᵥ δ x n p 0) i| ≤
        (∑ j, Jabs i j * |δ x n p s j - (F s *ᵥ δ x n p 0) j|) + R i ∧
        |δv x n p s i| ≤ (∑ j, Jabs i j * w j) + R i := by
    obtain ⟨b,sn,ns,approx⟩ := box s hs
    have linear := field_remainder b small small_z ns HH26.J0
    have cost := defect9 (resid s hs) small_z linear approx
    exact lift9 initial small_z (jmag s hs) (fdev s hs) charge cost
  exact tube initial id0 (fun s hs => δ_deriv safe s hs.1) df_ok fmag posJ posE width exit
    (fun s hs k i => (both s hs k i).1) (fun s hs k i => (both s hs k i).2)

end HH9
#print axioms HH9.localTube

````

### `formal/Localization9.lean`

````lean
<!-- R9 formal/Localization9.lean 1925 0378962474bf9158279913e848403a24326e33ffa191a6502ed077b4642fd205 -->
import Sharp9
import Rows7X
import Rows8X

/-! # Explicit restrictions on the two new transitions -/
noncomputable section
namespace HH9
open HH8 HHHit HH26 HHSection HH26.Gram

private theorem localCons2 {α : Type} {m : ℕ} (x : α) (v : Fin (m+2) → α) :
    Matrix.vecCons x v 2 = v 1 := rfl

namespace S7
theorem localize (h : Sharp 7 8 cap) {x : State} (hx : x ∈ patch 7) (hy : P x ∈ patch 8) :
    |ν 7 x| < 188282/10^6 := by
  have ea : α 8 = 37020919177/10^12 := by
    change ((37020919177:ℤ):ℝ)/10^12 = _
    norm_num
  have eb : β 8 = -138241316759/10^12 := by
    change ((-138241316759:ℤ):ℝ)/10^12 = _
    norm_num
  have ec : γ 8 = 7216807333/10^12 := by
    change ((7216807333:ℤ):ℝ)/10^12 = _
    norm_num
  refine h.localize hx hy ?_
  norm_num [ea,eb,ec,cap,localCons2]

theorem inside (h : Sharp 7 8 cap) (edge : TiltedEdge 7 8) {x : State}
    (hx : x ∈ patch 7) (small : |ν 7 x| ≤ 543424/10^6) : P x ∈ region 8 := by
  refine h.inside edge hx small ?_ ?_ ?_ <;>
    norm_num [cap,localCons2]
end S7

namespace S8
theorem localize (h : Sharp 8 9 cap) {x : State} (hx : x ∈ patch 8) (hy : P x ∈ patch 9) :
    |ν 8 x| < 72923/10^6 := by
  have ea : α 9 = 41987095352/10^12 := by
    change ((41987095352:ℤ):ℝ)/10^12 = _
    norm_num
  have eb : β 9 = -43825190561/10^12 := by
    change ((-43825190561:ℤ):ℝ)/10^12 = _
    norm_num
  have ec : γ 9 = 2330558251/10^12 := by
    change ((2330558251:ℤ):ℝ)/10^12 = _
    norm_num
  refine h.localize hx hy ?_
  norm_num [ea,eb,ec,cap,localCons2]

theorem inside (h : Sharp 8 9 cap) (edge : TiltedEdge 8 9) {x : State}
    (hx : x ∈ patch 8) (small : |ν 8 x| ≤ 637183/10^6) : P x ∈ region 9 := by
  refine h.inside edge hx small ?_ ?_ ?_ <;>
    norm_num [cap,localCons2]
end S8

end HH9
#print axioms HH9.S7.localize
#print axioms HH9.S8.localize
#print axioms HH9.S7.inside
#print axioms HH9.S8.inside

````

### `formal/Margins9.lean`

````lean
<!-- R9 formal/Margins9.lean 1150 de264a63b642e8cd66374bcad5163ad620e2dc53d633bd6c3c9d45c5b73730d5 -->
import Terminal9

/-! # Quantitative output bounds for a signed last frame -/
noncomputable section
namespace HH9
open HH8 HHHit HHSection HHLink HH26 HH26.Gram
open scoped Matrix

theorem terminal_margin {w : Frame} {q : Y} {j : ℤ} {x : State} {t : ℝ} {z v : RV} {b : V3}
    (hq : q ∈ cube) (hx : x.1 = 9/2) (fz : w.holds (params q) z)
    (corrected : ∀ k, |(pack x - pack (center j) - t • v - z) k| ≤
      1/10^16 + 2*vtol k*(5/10^9)) (nz : v 0 ≠ 0)
    (caps : ∀ k, Signed.cost w (Signed.Hrow v k) k < b k) :
    let y := HH26.inv j x
    |y.1 - 3/2*q.1| < b 0 ∧ |y.2.1| < b 1 ∧ |y.2.2| < b 2 := by
  let y := HH26.inv j x
  have g (k : Fin 3) : |params y k - aim k ⬝ᵥ params q| < b k :=
    (Signed.chart hq hx fz corrected nz k).trans_lt (caps k)
  have x0 := g 0
  have x1 := g 1
  have x2 := g 2
  change |y.1 - (Pi.single 0 (3/2) : V3) ⬝ᵥ params q| < b 0 at x0
  change |y.2.1 - (0 : V3) ⬝ᵥ params q| < b 1 at x1
  change |y.2.2 - (0 : V3) ⬝ᵥ params q| < b 2 at x2
  rw [single_dotProduct] at x0
  rw [zero_dotProduct,sub_zero] at x1 x2
  exact ⟨x0,x1,x2⟩

end HH9
#print axioms HH9.terminal_margin

````

### `formal/Phase9.lean`

````lean
<!-- R9 formal/Phase9.lean 598 c9cadf086fc9f9be0ac51d59138a9452106cf2b56502014e1fa5e61b54db941f -->
import End8

/-! # Exact phase and terminal velocity for an arbitrary edge -/
namespace HH9
open HH8

def phase (i : ℤ) (n : ℕ) : ℤ :=
  16 * HH26.grid (HH26.trial i.toNat).t - n * HH26.S

noncomputable def speed (s : IV) : RV := fun i => (s i:ℝ) / 10^10

theorem phase_clock (i : ℤ) (n : ℕ) :
    (HH26.T i - HHTrial.time n) * 16 * HH26.S = (phase i n : ℝ) := by
  have den : (HH26.S:ℝ) ≠ 0 := by norm_num [HH26.S]
  simp only [HH26.T,HH26.val,phase,HHTrial.time,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_ofNat]
  field_simp

end HH9
#print axioms HH9.phase_clock

````

### `formal/Reduction9.lean`

````lean
<!-- R9 formal/Reduction9.lean 1739 1bbee253d3a78781e37f3e2e3e32e27ee47aecbe348474686c8940bd7d6ad036 -->
import Translate9
import RobustGraph9
import RoundEight

/-!
# Reduce 27 graph edges to 23 additional physical flights

Use the two new edges and the previous 9 to 10 proof. A sufficiently
accurate flight from 0 into chart 1 covers the loop as well. Thus the
hypotheses below require only one numerical computation per source.
-/
noncomputable section
namespace HH9
open HH26 HH8

def Remaining : Prop :=
  ∀ i j, HH.Edge i j → i ≠ 7 → i ≠ 8 → i ≠ 9 → TiltedEdge i j

def successor (i : ℤ) : ℤ := if i = 25 then 0 else i+1

def Flights : Prop :=
  ∀ i, Valid i → i ≠ 7 → i ≠ 8 → i ≠ 9 →
    TiltedEdge i (successor i) ∧
      (i = 0 → ∃ b, Sharp 0 1 b ∧ b 0 ≤ 47/100 ∧ b 1 ≤ 95/100 ∧ b 2 ≤ 999/1000)

theorem flights_suffice (f : Flights) : Remaining := by
  intro i j edge n7 n8 n9
  have hi : Valid i := by unfold Valid; unfold HH.Edge at edge; omega
  obtain ⟨e,add⟩ := f i hi n7 n8 n9
  by_cases eq : j = successor i
  · rwa [eq]
  · have both : i = 0 ∧ j = 0 := by
      unfold successor at eq
      unfold HH.Edge at edge
      split at eq <;> omega
    obtain ⟨rfl,rfl⟩ := both
    obtain ⟨b,h,a,c,d⟩ := add rfl
    exact self_from_margin e h a c d

theorem graph (e7 : TiltedEdge 7 8) (e8 : TiltedEdge 8 9) (rem : Remaining) : Tilted := by
  apply HH8.complete_graph
  intro i j ed ne
  by_cases h : i = 7
  · subst i
    have e : j = 8 := by unfold HH.Edge at ed; omega
    rwa [e]
  by_cases k : i = 8
  · subst i
    have e : j = 9 := by unfold HH.Edge at ed; omega
    rwa [e]
  apply rem i j ed h k
  intro f
  have g : j = 10 := by unfold HH.Edge at ed; omega
  exact ne (Prod.ext f g)

end HH9
#print axioms HH9.flights_suffice
#print axioms HH9.graph

````

### `formal/RobustGraph9.lean`

````lean
<!-- R9 formal/RobustGraph9.lean 12152 e72871778cd7b80b6fcbd83874ceceb18019ee65590f9ed1865a1044de48c834 -->
import Join9

/-!
# From covering estimates at one current to entropy on a current interval

This is a conditional implication. Its input is HH26.Tilted, at the
single fixed current J0. The same current interval works for arbitrarily
long words and for every bi-infinite path. Adapt the marker counting
argument from GraphEntropy to an arbitrary return map.
-/
noncomputable section
namespace HH9

open HHHit HH26 HH8 Set Filter Topology Function

def graphAt (J : ℝ) : Prop :=
  Wide J ∧ ∀ i j, HH.Edge i j → StripAt J i j

def coreAt (J : ℝ) := HH.core (nextAt J) HH26.domain
def waitAt (J : ℝ) (x : State) := elapsed (J,x)

def orbitAt (J : ℝ) : Prop :=
  ∀ p : ℤ → ℤ, HH.Path p → ∃ x : ℤ → State, ∀ k,
    x k ∈ patch (p k) ∧ FirstAt J (x k) (waitAt J (x k)) ∧
    flow J (x k,waitAt J (x k)) = x (k+1)

def ChaosAt (J : ℝ) : Prop :=
  orbitAt J ∧ IsCompact (coreAt J) ∧ nextAt J '' coreAt J = coreAt J ∧
  InjOn (nextAt J) (coreAt J) ∧ ContinuousOn (nextAt J) (coreAt J) ∧
  ContinuousOn (waitAt J) (coreAt J) ∧
  (∀ x ∈ coreAt J, Joint.StartsAt (J,x) ∧ FirstAt J x (waitAt J x) ∧
    15 < waitAt J x ∧ waitAt J x < 19) ∧
  0 < (Real.log HH26.rate : EReal) ∧
    (Real.log HH26.rate : EReal) ≤ Dynamics.coverEntropy (nextAt J) (coreAt J)

namespace Stable

private theorem bounds {i j : ℤ} (e : HH.Edge i j) : Valid i ∧ Valid j := by
  unfold Valid
  unfold HH.Edge at e
  omega

private theorem successor {i : ℤ} (hi : Valid i) : ∃ j, HH.Edge i j := by
  unfold Valid at hi
  by_cases eq : i = 25
  · exact ⟨0,Or.inr (Or.inl ⟨eq,rfl⟩)⟩
  · exact ⟨i+1,Or.inl ⟨hi.1,by omega,rfl⟩⟩

theorem interval (h : Tilted) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
    ∀ J, |J-J0| ≤ δ → graphAt J := by
  have all : ∀ᶠ J in 𝓝 J0, ∀ i j : Fin 26, HH.Edge i.val j.val → StripAt J i.val j.val := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : HH.Edge i.val j.val
    · obtain ⟨d,pos,_,good⟩ := robust (bounds e).1 (h _ _ e)
      apply Metric.eventually_nhds_iff.mpr
      refine ⟨d,pos,?_⟩
      intro J hJ _
      rw [Real.dist_eq] at hJ
      exact good J hJ
    · exact Eventually.of_forall fun _ f => (e f).elim
  obtain ⟨d,pos,good⟩ := Metric.eventually_nhds_iff.mp all
  refine ⟨min (d/2) (1/1000),lt_min (half_pos pos) (by norm_num),min_le_right _ _,?_⟩
  intro J hJ
  refine ⟨(le_min_iff.mp hJ).2,?_⟩
  intro i j e
  obtain ⟨hi,hj⟩ := bounds e
  unfold Valid at hi hj
  have sm : dist J J0 < d := by
    rw [Real.dist_eq]
    exact (le_min_iff.mp hJ).1.trans_lt (half_lt_self pos)
  have g := good sm ⟨i.toNat,by omega⟩ ⟨j.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg hi.1,Int.toNat_of_nonneg hj.1] at g
  exact g e

variable {J : ℝ} {i : ℤ} {x : State}

theorem starts (h : graphAt J) (hi : Valid i) (hx : x ∈ patch i) : Joint.StartsAt (J,x) := by
  obtain ⟨j,e⟩ := successor hi
  exact Joint.starts hi h.1 (h.2 _ _ e) hx

theorem timing (h : graphAt J) (hi : Valid i) (hx : x ∈ patch i) :
    FirstAt J x (waitAt J x) ∧ |waitAt J x - T i| < eta := by
  obtain ⟨j,e⟩ := successor hi
  obtain ⟨q,hq,rfl⟩ := hx
  obtain ⟨_,t,f,b,_⟩ := h.2 i j e q hq
  rw [waitAt,Joint.duration f]
  exact ⟨f,b⟩

theorem domainStarts (h : graphAt J) (hx : x ∈ HH26.domain) :
    Joint.StartsAt (J,x) := by
  obtain ⟨i,hx⟩ := mem_iUnion.mp hx
  exact starts h (by unfold Valid; omega) hx

theorem cont (h : graphAt J) : ContinuousOn (nextAt J) HH26.domain :=
  Joint.continuous_arrival.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => domainStarts h hx)


structure Family (δ : ℝ) : Prop where
  small : δ ≤ 1/1000
  all : ∀ J, |J-J0| ≤ δ → graphAt J

variable {δ : ℝ}

/-- Every finite segment can be realized in the same current slice. -/
theorem finite (all : Family δ) (current : |J-J0| ≤ δ)
    (p : ℕ → ℤ) (edges : ∀ k, HH.Edge (p k) (p (k+1)))
    (n : ℕ) : ∃ x, ∀ i ≤ n, (nextAt J)^[i] x ∈ patch (p i) := by
  have r : Route.Inputs p n δ :=
    ⟨fun k _ => (bounds (edges k)).1,all.small,
      fun k _ K hK => (all.all K hK).2 _ _ (edges k)⟩
  have z : (0:ℝ) ∈ HHSection.U := by exact ⟨by norm_num,by norm_num⟩
  obtain ⟨s,_,hs,_⟩ := (history r).lines J current 0 z 0 z 0 z
  let x := tilt (p 0) (s,0,0)
  refine ⟨x,?_⟩
  intro i hi
  have eq : (nextAt J)^[i] x = visit i (J,x) := by
    clear hi
    induction i with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',ih,visit]
  rw [eq]
  exact hs.2 i hi

theorem biInfinite (all : Family δ) (current : |J-J0| ≤ δ) (p : ℤ → ℤ) (hp : HH.Path p) :
    ∃ x : ℤ → State, ∀ k, x k ∈ patch (p k) ∧ nextAt J (x k) = x (k+1) := by
  let W : Set (ℤ → State) := {x | ∀ k, x k ∈ HH26.domain}
  have cw : IsCompact W :=
    isCompact_pi_infinite (s := fun _ : ℤ => HH26.domain) (fun _ => HH26.compact_domain)
  let C : ℤ → Set (ℤ → State) := fun k => HH.edgeSet (nextAt J) (patch (p k)) k
  have cc : ∀ k, IsClosed (C k) := fun k =>
    HH.edgeClosed (patch_compact _) ((cont (all.all J current)).mono (subset_domain (hp.bounds k))) k
  have localMatch : ∀ u : Finset ℤ, (W ∩ ⋂ k ∈ u, C k).Nonempty := by
    intro u
    let n := u.sup Int.natAbs
    let v : ℕ → ℤ := fun i => p ((i : ℤ) - n)
    have hv (i : ℕ) : HH.Edge (v i) (v (i+1)) := by
      unfold v
      rw [show ((i+1:ℕ) : ℤ) - n = i - (n:ℤ) + 1 by omega]
      exact hp _
    obtain ⟨z,hz⟩ := finite all current v hv (2*n+1)
    let idx := fun k : ℤ => min (k+(n : ℤ)).toNat (2*n+1)
    let x : ℤ → State := fun k => (nextAt J)^[idx k] z
    refine ⟨x, ?_, mem_iInter₂.mpr ?_⟩
    · intro k
      exact subset_domain (bounds (hv _)).1 (hz (idx k) (min_le_right _ _))
    · intro k hk
      have hkn : k.natAbs ≤ n := Finset.le_sup (f := Int.natAbs) hk
      have hi : (idx k : ℤ) - n = k := by dsimp [idx]; omega
      have hj : idx (k+1) = (idx k).succ := by dsimp [idx]; omega
      change x k ∈ patch (p k) ∧ nextAt J (x k) = x (k+1)
      constructor
      · have hzk := hz (idx k) (min_le_right _ _)
        simpa only [v,hi] using hzk
      · dsimp only [x]
        rw [hj,iterate_succ_apply']
  obtain ⟨x,_,hx⟩ := cw.inter_iInter_nonempty C cc localMatch
  exact ⟨x,mem_iInter.mp hx⟩


theorem orbits (all : Family δ) (current : |J-J0| ≤ δ) : orbitAt J := by
  intro p hp
  obtain ⟨x,hx⟩ := biInfinite all current p hp
  refine ⟨x,?_⟩
  intro k
  have f := (timing (all.all J current) (hp.bounds k) (hx k).1).1
  exact ⟨(hx k).1,f,(Joint.returned f).symm.trans (hx k).2⟩

def Coded (R : State → State) (K : Set State) : Prop :=
  ∀ p, HH.Path p → ∃ x ∈ K, ∀ k : ℕ, R^[k] x ∈ region (p k)

theorem covered (all : Family δ) (current : |J-J0| ≤ δ) :
    Coded (nextAt J) (coreAt J) := by
  intro p hp
  obtain ⟨x,hx⟩ := biInfinite all current p hp
  have hf : x ∈ HH.full (nextAt J) HH26.domain :=
    mem_iInter.mpr fun k => ⟨subset_domain (hp.bounds k) (hx k).1,(hx k).2⟩
  have it : ∀ n : ℕ, (nextAt J)^[n] (x 0) = x n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',ih,(hx _).2]; simp
  refine ⟨x 0,HH.coreShift hf 0,?_⟩
  intro n
  rw [it]
  exact patch_sub (hp.bounds n) (hx n).1

open HH Dynamics Uniformity UniformSpace ExpGrowth
open scoped ENNReal ENat
variable {y : State} {R : State → State}

private theorem detect {p q : ℤ → ℤ} (hp : HH.Path p) (hq : HH.Path q) {k : ℤ}
    (a : x ∈ region (p k)) (b : y ∈ region (q k)) (h : markers p k ≠ markers q k) :
    1/10^6 < dist x y := by
  by_cases j : p k = 7
  · have f : q k ≠ 7 := fun e => h (by simp [markers,j,e])
    rw [j] at a
    rw [dist_comm]
    exact separation (hq.bounds k) f b a
  · have f : q k = 7 := by
      by_contra e
      exact h (by simp [markers,j,e])
    rw [f] at b
    exact separation (hp.bounds k) j a b

theorem net {K : Set State} (h : Coded R K) {r : ℝ} (hr : 1 ≤ r)
    (eq : r^26 ≤ r^25 + 1) (n : ℕ) :
    ENNReal.ofReal r ^ n ≤
      (netMaxcard R K {p : State × State | dist p.1 p.2 < (1/10^6)/2} n : ℝ≥0∞) := by
  classical
  obtain ⟨F,good,bound⟩ := words hr eq n
  have coded (w : F) : ∃ x ∈ K, ∀ k : ℕ, R^[k] x ∈ region (HH.decode w.val k) :=
    h _ (good w.val w.property).1.path
  choose y hy hit using coded
  have diff (u v : F) (ne : u ≠ v) :
      ∃ k < n, 1/10^6 < dist (R^[k] (y u)) (R^[k] (y v)) := by
    have a := good u.val u.property
    have b := good v.val v.property
    obtain ⟨k,hk,d⟩ := a.distinguish b (fun eq => ne (Subtype.ext eq))
    refine ⟨k,hk,detect a.1.path b.1.path (hit u k) (hit v k) ?_⟩
    rw [a.1.marked,b.1.marked]
    exact d
  have inj : Function.Injective y := by
    intro u v uv
    by_contra ne
    obtain ⟨k,_,d⟩ := diff u v ne
    rw [uv,dist_self] at d
    norm_num at d
  have large : IsDynNetIn R K {p : State × State | dist p.1 p.2 < (1/10^6)/2} n
      (Finset.univ.image y) := by
    constructor
    · intro z hz
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
      exact hy u
    · intro z hz x hx ne
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k,hk,d⟩ := diff u v (fun e => ne (congrArg y e))
      apply disjoint_left.mpr
      intro t ht₁ ht₂
      have a : dist (R^[k] (y u)) (R^[k] t) < (1/10^6)/2 := mem_ball_dynEntourage.mp ht₁ k hk
      have b : dist (R^[k] (y v)) (R^[k] t) < (1/10^6)/2 := mem_ball_dynEntourage.mp ht₂ k hk
      linarith only [a,b,d,dist_triangle_right (R^[k] (y u)) (R^[k] (y v)) (R^[k] t)]
  have cnt := large.card_le_netMaxcard
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe] at cnt
  have hreal := ENNReal.ofReal_le_ofReal bound
  rw [ENNReal.ofReal_pow (by linarith : 0 ≤ r),ENNReal.ofReal_natCast] at hreal
  exact hreal.trans (by simpa using ENat.toENNReal_mono cnt)

theorem entropy {K : Set State} (h : Coded R K) {r : ℝ} (hr : 1 ≤ r)
    (eq : r^26 ≤ r^25 + 1) : (Real.log r : EReal) ≤ coverEntropy R K := by
  have hu : {p : State × State | dist p.1 p.2 < (1/10^6)/2} ∈ 𝓤 State :=
    Metric.dist_mem_uniformity (by norm_num)
  apply le_trans _ (netEntropyEntourage_le_coverEntropy R K hu)
  rw [← ENNReal.log_ofReal_of_pos (by linarith : 0 < r),← expGrowthSup_pow,netEntropyEntourage]
  exact expGrowthSup_monotone (net h hr eq)


theorem entropy_rate {K : Set State} (h : Coded R K) :
    0 < (Real.log HH26.rate : EReal) ∧ (Real.log HH26.rate : EReal) ≤ coverEntropy R K := by
  have gt : 1 < HH26.rate := by norm_num [HH26.rate]
  exact ⟨by exact_mod_cast Real.log_pos gt,entropy h gt.le (by norm_num [HH26.rate])⟩


theorem chaos (all : Family δ) (current : |J-J0| ≤ δ) : ChaosAt J := by
  have h := all.all J current
  have sub : coreAt J ⊆ HH26.domain := HH.coreSub _
  have st (x) (hx : x ∈ coreAt J) := domainStarts h (sub hx)
  have inject : InjOn (nextAt J) (coreAt J) :=
    fun _ hx _ hy => Joint.injective (st _ hx) (st _ hy)
  have timeCont : ContinuousOn (waitAt J) (coreAt J) :=
    Joint.continuous_elapsed.comp (continuous_const.prodMk continuous_id).continuousOn st
  refine ⟨orbits all current,HH.coreCompact HH26.compact_domain (cont h),HH.coreInvariant _ _,
    inject,(cont h).mono sub,timeCont,?_,entropy_rate (covered all current)⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hx)
  have v : Valid (i.val:ℤ) := by unfold Valid; omega
  obtain ⟨first,err⟩ := timing h v hi
  obtain ⟨a,b⟩ := abs_lt.mp err
  obtain ⟨_,_,_,c,d⟩ := center_box v
  refine ⟨st x hx,first,?_⟩
  constructor <;> linarith only [a,b,c,d,eta_pos.2]

end Stable

theorem robust_chaos (h : Tilted) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ ∀ J, |J-J0| ≤ δ → ChaosAt J := by
  obtain ⟨δ,pos,small,all⟩ := Stable.interval h
  exact ⟨δ,pos,small,fun _ hj => Stable.chaos ⟨small,all⟩ hj⟩

end HH9

#print axioms HH9.robust_chaos

````

### `formal/Route9.lean`

````lean
<!-- R9 formal/Route9.lean 2604 25b5d29ddadfeb701873b6dbd214770bfe5308c865abc41f25d305a6aa14b9fe -->
import Join9
import Localization9
import Quantitative8
import Finish9

/-!
# Locating the launches for the full three-step passage
For each value of the two initial transverse coordinates and each
prescribed terminal level there is a single launch. All four patch
memberships and all three time estimates refer to its forward orbit.
-/
noncomputable section
namespace HH9
open HH26 HH8 HHHit HHSection Set

def Follows3 (x : State) : Prop :=
  x ∈ patch 7 ∧ P x ∈ patch 8 ∧ P (P x) ∈ patch 9 ∧ P (P (P x)) ∈ patch 10

def centerTime := T 7 + T 8 + T 9

def SharpPath (x : State) : Prop :=
  |ν 7 x| < 188282/10^6 ∧ |ν 8 (P x)| < 72923/10^6 ∧ |ν 9 (P (P x))| < 27/100 ∧
  |HH26.clock x + HH26.clock (P x) + HH26.clock (P (P x)) - centerTime| < 8340/10^12

variable (a : Result 7 8 S7.cap 2908) (b : Result 8 9 S8.cap 3410)

include a b in
theorem three_precision {x : State} (h : Follows3 x) : SharpPath x := by
  obtain ⟨u,v,w,d⟩ := h
  refine ⟨S7.localize a.sharp u v, S8.localize b.sharp v w, HH8.localization w d,?_⟩
  have ta := abs_lt.mp (a.timing x u)
  have tb := abs_lt.mp (b.timing (P x) v)
  have tc := abs_lt.mp (HH8.clock_margin w)
  unfold centerTime
  push_cast at ta tb
  apply abs_lt.mpr
  constructor <;> linarith only [ta,tb,tc]

private theorem next_eq {i j : ℤ} (e : TiltedEdge i j) {x : State} (hx : x ∈ patch i) :
    nextAt J0 x = P x := by
  have f := Single.timing e hx
  exact Joint.returned (s:=HH26.clock x) ⟨f.pos,f.hit,f.up,f.earlier⟩

include a b in
theorem realize_three (m n r : ℝ) (hm : m ∈ U) (hn : n ∈ U) (hr : r ∈ U) :
    ∃ s ∈ U, let x := tilt 7 (s,m,n)
             Follows3 x ∧ SharpPath x ∧ ν 10 (P (P (P x))) = r := by
  obtain ⟨δ,hd,_,_,hist⟩ := join_three a.edge b.edge HH8.strip9
  obtain ⟨s,hs,hv,eq⟩ := hist.lines J0 (by rw [sub_self,abs_zero]; exact hd.le) m hm n hn r hr
  let x := tilt 7 (s,m,n)
  have hx : x ∈ patch 7 := hv.2 0 (by decide)
  have u : visit 1 (J0,x) = P x := next_eq a.edge hx
  have hy : visit 1 (J0,x) ∈ patch 8 := hv.2 1 (by decide)
  have v : visit 2 (J0,x) = P (P x) := (next_eq b.edge hy).trans (congrArg P u)
  have hz : visit 2 (J0,x) ∈ patch 9 := hv.2 2 (by decide)
  have w : visit 3 (J0,x) = P (P (P x)) :=
    (next_eq HH8.strip9 hz).trans (congrArg P v)
  have ht : visit 3 (J0,x) ∈ patch 10 := hv.2 3 le_rfl
  have f : Follows3 x := ⟨hx,u ▸ hy,v ▸ hz,w ▸ ht⟩
  refine ⟨s,hs,f,three_precision a b f,?_⟩
  change ν 10 (P (P (P x))) = r
  rw [← w]
  exact eq

end HH9
#print axioms HH9.realize_three
#print axioms HH9.three_precision

````

### `formal/Rows7X.lean`

````lean
<!-- R9 formal/Rows7X.lean 1459 9f3393a4c2c3924a2984c75b55087dca41c5cbbc219a8a0964bc7e844f615030 -->
import Margins9
import Speed9
import RawX7S

/-! Signed projection and per-coordinate margins for the final frame. -/
noncomputable section
namespace HH9.S7
open HH8 HHHit HHSection HHLink HH26 HH26.Gram Signed
open scoped Matrix

def cap : V3 := ![184863/10^6,437284/10^6,12240/10^6]

private theorem cons2 {α : Type} {m : ℕ} (x : α) (v : Fin (m+2) → α) :
    Matrix.vecCons x v 2 = v 1 := rfl
private theorem cons3 {α : Type} {m : ℕ} (x : α) (v : Fin (m+3) → α) :
    Matrix.vecCons x v 3 = v 2 := rfl

set_option maxHeartbeats 12000000 in
theorem rows (k : Fin 3) :
    Signed.cost fr294 (Signed.Hrow (HH9.speed speedN) k) k < cap k := by
  have c0 : (0 : Fin 3).castSucc = 0 := rfl
  have c1 : (1 : Fin 3).castSucc = 1 := rfl
  have c2 : (2 : Fin 3).castSucc = 2 := rfl
  simp only [cost,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecMul,dotProduct,
    Fin.sum_univ_succ,liftV,mat,vec,Matrix.of_apply]
  fin_cases k <;>
    norm_num [Hrow,extended,toll,vtol,HH9.speed,speedN,fr294,c0,c1,c2,HH8.S,A,
      cons2,cons3,params,determinant,HH26.cross,HH26.dot,M,N,H,HH26.row,val,HH26.S,B,aim,cap,
      Pi.single_apply,show (2:Fin 3) ≠ 0 by decide,abs_of_pos,abs_of_neg]

theorem terminalOK : TerminalOK fr294 (HH9.speed speedN) := by
  refine ⟨by norm_num [HH9.speed,speedN],?_⟩
  intro k
  refine (rows k).trans_le ?_
  fin_cases k <;> norm_num [cap,limit,cons2]

end HH9.S7
#print axioms HH9.S7.rows
#print axioms HH9.S7.terminalOK

````

### `formal/Rows8X.lean`

````lean
<!-- R9 formal/Rows8X.lean 1458 23e547f19ba295ca3d5f76b288bf5061b58f6d9c32782230348bfafe17c25fe7 -->
import Margins9
import Speed9
import RawX8Q

/-! Signed projection and per-coordinate margins for the final frame. -/
noncomputable section
namespace HH9.S8
open HH8 HHHit HHSection HHLink HH26 HH26.Gram Signed
open scoped Matrix

def cap : V3 := ![44225/10^6,528083/10^6,12261/10^6]

private theorem cons2 {α : Type} {m : ℕ} (x : α) (v : Fin (m+2) → α) :
    Matrix.vecCons x v 2 = v 1 := rfl
private theorem cons3 {α : Type} {m : ℕ} (x : α) (v : Fin (m+3) → α) :
    Matrix.vecCons x v 3 = v 2 := rfl

set_option maxHeartbeats 12000000 in
theorem rows (k : Fin 3) :
    Signed.cost fr262 (Signed.Hrow (HH9.speed speedN) k) k < cap k := by
  have c0 : (0 : Fin 3).castSucc = 0 := rfl
  have c1 : (1 : Fin 3).castSucc = 1 := rfl
  have c2 : (2 : Fin 3).castSucc = 2 := rfl
  simp only [cost,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecMul,dotProduct,
    Fin.sum_univ_succ,liftV,mat,vec,Matrix.of_apply]
  fin_cases k <;>
    norm_num [Hrow,extended,toll,vtol,HH9.speed,speedN,fr262,c0,c1,c2,HH8.S,A,
      cons2,cons3,params,determinant,HH26.cross,HH26.dot,M,N,H,HH26.row,val,HH26.S,B,aim,cap,
      Pi.single_apply,show (2:Fin 3) ≠ 0 by decide,abs_of_pos,abs_of_neg]

theorem terminalOK : TerminalOK fr262 (HH9.speed speedN) := by
  refine ⟨by norm_num [HH9.speed,speedN],?_⟩
  intro k
  refine (rows k).trans_le ?_
  fin_cases k <;> norm_num [cap,limit,cons2]

end HH9.S8
#print axioms HH9.S8.rows
#print axioms HH9.S8.terminalOK

````

### `formal/SharedEnd9.lean`

````lean
<!-- R9 formal/SharedEnd9.lean 3120 7b4b1d8da5ce063fb422ed285e3443e0a4dba993413739a31617b05c3fb01dc8 -->
import SharedFlight9
import SharedHit9
import SharedRows9
import Finish9

/-!
# Recover a particular crossing after a common prefix

The prefix and the final tube can be shared. The terminal phase, offset,
velocity, projections and target are specific to this source. The same
input q parametrizes the initial strip and the final crossing assertion.
-/
noncomputable section
namespace HH9.Shared
open HH8 HHTrial HHHit HHLink HHSection HH26 Set HH26.Gram
open scoped Matrix

variable {i j : ℤ} {n : ℕ} {p : Packet} {a w : Frame} {J F : PM}
  {M C Cp : IM} {W E e : IV} {h b : V3} {L : Matrix (Fin 3) (Fin 3) ℝ} {v Δ : RV}

theorem finish (hi : Valid i) (live : InTube i h L n p a)
    (base : HH9.audit p = true) (an : anOK p.y.u p.e.an p.r.an p.D = true)
    (bx : HH9.boxOK p = true) (good : jOK p J (nearN p) = true)
    (con : HH9.control i n true a w J F M C Cp W E e = true)
    (band : Icc (T i - eta) (T i + eta) ⊆ Icc (time n) (time (n+1)))
    (riseP : rising p)
    (pos : ∀ k, |p.ref (T i - time n) k - pack (center j) k - Δ k| ≤ 1/10^16)
    (speed : ∀ s ∈ Icc (T i - eta) (T i + eta), ∀ k, |p.vel (s-time n) k - v k| ≤ vtol k)
    (small : nominal w h L Δ ≤ 49/10^10) (up : 0 < v 0)
    (tight : nominal w h L Δ + 2*vtol 0*(5/10^9) < (2/10^9)*v 0)
    (caps : ∀ k, cost w h L Δ (Signed.Hrow v k) k < b k)
    (ok : ∀ k, b k ≤ limit k) : Result i j b 2000 := by
  have whenNear {s : ℝ} (hs : s ∈ Icc (T i - eta) (T i + eta)) :
      s - time n ∈ Icc (0:ℝ) (1/16) := by
    obtain ⟨l,r⟩ := band hs
    rw [time_next] at r
    exact ⟨sub_nonneg.mpr l,by linarith only [r]⟩
  have η : 0 ≤ eta := by norm_num [eta,HH26.val,HH26.B,HH26.S]
  have mem : stop i n true ∈ Icc (0:ℝ) (1/16) :=
    whenNear (s:=T i) ⟨sub_le_self _ η,le_add_of_nonneg_right η⟩
  have full (q : Y) (hq : q ∈ cube) :
      ∃ t, First (tilt i q) t ∧ |t-T i| < eta ∧ |t-T i| < 2/10^9 ∧
      let y := HH26.inv j (flow J0 (tilt i q,t))
      |y.1 - 3/2*q.1| < b 0 ∧ |y.2.1| < b 1 ∧ |y.2.2| < b 2 := by
    obtain ⟨close,f,vel⟩ := transport live base an bx good con mem q hq
    simp only [HH8.δ,stop,ite_true,add_sub_cancel] at f
    obtain ⟨t,hit,near,clock,corrected⟩ :=
      arrive hq (live q hq).2.1 close band riseP rfl f pos (by
        intro s hs k
        have hv := vel rfl _ (whenNear hs) k
        simp only [δv,add_sub_cancel,Pi.sub_apply] at hv
        rw [two_mul]
        exact (abs_sub_le _ (p.vel (s-time n) k) _).trans (add_le_add hv (speed s hs k)))
        small up tight
    exact ⟨t,hit,near,clock,terminal hq hit.hit f corrected up.ne' caps⟩
  constructor
  · intro q hq
    obtain ⟨t,hit,near,_,a₀,a₁,a₂⟩ := full q hq
    exact ⟨t,hit,near,a₀.trans_le (ok 0),a₁.trans_le (ok 1),a₂.trans_le (ok 2)⟩
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨t,hit,_,_,sharp⟩ := full q hq
    rw [hit.value,read_tilt hi]
    exact sharp
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨t,hit,_,tighter,_⟩ := full q hq
    rw [hit.time]
    exact tighter.trans_eq (by norm_num)

end HH9.Shared
#print axioms HH9.Shared.finish

````

### `formal/SharedFlight9.lean`

````lean
<!-- R9 formal/SharedFlight9.lean 5714 6d317ff7ac86bc63a7399675fce6fcfcf01df10716fc000152b89759380490a0 -->
import Transport9

/-!
# Sharing one trajectory estimate across source regions

An affine change of parameters can embed each of several separate
launch strips in a single larger initial enclosure. Keep the original
launch q for the return statement, and carry the same h + Lq through
every signed frame. The Prefix result of a block is universal in all
three of the source index, translation and parameter matrix.
-/
noncomputable section
namespace HH9.Shared
open HH8 HHTrial HHSection HH26 HHTransit HHLink Set Matrix
open HH26.Gram (params V3)
open Launch (exactMap raw)

variable {i base : ℤ} {n : ℕ} {p : Packet} {a b : Frame} {J F : PM}
    {M C Cp : IM} {W E e : IV} {h : V3} {L : Matrix (Fin 3) (Fin 3) ℝ}

def InTube (i : ℤ) (h : V3) (L : Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ)
    (p : Packet) (a : Frame) : Prop :=
  ∀ q ∈ cube, (∀ j, |(h + L *ᵥ params q) j| ≤ 1) ∧ HHTransit.Prior (tilt i q) n ∧
    a.holds (h + L *ᵥ params q) (HH8.δ (tilt i q) n p 0)

private theorem launch_vector (i : ℤ) (q : Y) :
    pack (tilt i q) - pack (center i) = exactMap i *ᵥ params q := by
  funext k
  fin_cases k <;>
    simp [pack,tilt,point,expand,HH26.dot,HH26.center,exactMap,raw,params,mulVec,dotProduct,
      Fin.sum_univ_succ] <;> ring

theorem seed_strip {X : T3} (hi : Valid i) (ok : Launch.startOK base p a = true)
    (rd : ∀ k, (∑ j, |(X-liftV a.V) k j|) ≤ vec HH8.Ends.three k)
    (shift : pack (center i) - pack (center base) = X *ᵥ h)
    (linear : exactMap i = X * L)
    (domain : ∀ j, |h j| + ∑ k, |L j k| ≤ 1) : InTube i h L 0 p a := by
  simp only [Launch.startOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨seeded,budget⟩ := ok
  intro q hq
  have unit (j : Fin 3) : |(h + L *ᵥ params q) j| ≤ 1 :=
    (abs_add_le _ _).trans ((add_le_add le_rfl (HHGram.cube_row (Gram.unit hq) (L j))).trans (domain j))
  have hx := HH26.launch hi (HH26.patch_sub hi ⟨q,hq,rfl⟩)
  refine ⟨unit,⟨hx.1,hx.2.1,?_⟩,?_⟩
  · rw [show time 0 = 0 by norm_num [time]]
    exact .start
  have id0 : HH8.δ (tilt i q) 0 p 0 = X *ᵥ (h + L *ᵥ params q) := by
    rw [HH8.δ,show time 0 = 0 by norm_num [time],zero_add,traj,HH26.complete.start,
      Launch.reference seeded,Matrix.mulVec_add,Matrix.mulVec_mulVec,←linear,
      ←shift,←launch_vector]
    abel
  rw [id0,Frame.holds,←Matrix.sub_mulVec]
  let x := (X - liftV a.V) *ᵥ (h + L *ᵥ params q)
  have b (k : Fin 4) : |x k| ≤ vec HH8.Ends.three k :=
    (HHGram.cube_row unit _).trans (rd k)
  constructor
  · intro k
    exact (b k).trans (div_le_div_of_nonneg_right
      (Int.cast_le.mpr (budget k).1) hA.le)
  · intro k
    apply (HHGram.row_bound b (mat a.D k)).trans
    change (∑ j, |(a.D k j:ℝ)/HH8.S| * vec HH8.Ends.three j) ≤ vec a.r k
    rw [← Wrap.weight_scaled _ _ hS]
    have hp : (Wrap.wt (a.D k) HH8.Ends.three:ℝ) ≤ (HH8.S:ℝ)*a.r k := by
      exact_mod_cast (budget k).2
    exact (div_le_div_of_nonneg_right hp (mul_pos hS hA).le).trans_eq
      (mul_div_mul_left _ _ hS.ne')

theorem transport {last : Bool} (live : InTube i h L n p a)
    (base : HH9.audit p = true) (an : anOK p.y.u p.e.an p.r.an p.D = true)
    (bx : HH9.boxOK p = true) (good : jOK p J (nearN p) = true)
    (con : HH9.control i n last a b J F M C Cp W E e = true)
    (st : stop i n last ∈ Icc (0:ℝ) (1/16)) :
    ∀ q ∈ cube, Close (tilt i q) n p ∧ b.holds (h + L *ᵥ params q) (HH8.δ (tilt i q) n p (stop i n last)) ∧
    (last = true → ∀ s ∈ Icc (0:ℝ) (1/16), ∀ k, |δv (tilt i q) n p s k| ≤ vtol k) := by
  simp only [HH9.control,Bool.and_eq_true] at con
  obtain ⟨⟨⟨fo,bud⟩,endOk⟩,wr⟩ := con
  obtain ⟨id0,fdev⟩ := f_sound fo
  obtain ⟨R,pe,width,exit,small,charge,sl,slow,terminalRate⟩ := HH9.budget_sound bud
  have nn (j k : Fin 4) : 0 ≤ mat (mag J) j k :=
    div_nonneg (by exact_mod_cast HHPacked.mass_nonneg (J j k)) hS.le
  have d := (HH9.box_sound bx (s:=0) ⟨le_rfl,by norm_num⟩).2.2
  intro q hq
  obtain ⟨unit,prior,h0⟩ := live q hq
  have init := h0.bound unit
  have u := HH9.localTube (n:=n) (p:=p) (F:=pm F) (dF:=dpm F) (J:=pm J) prior.safe init id0
    (fun s _ => pm_deriv F s) (pm_mag F) nn pe width exit (resid9 base an d) small
    (HH9.j_bound base an bx good) (pm_mag J) fdev charge
  refine ⟨close8 (fun s hs => (u s hs 0).2) sl slow,?_,?_⟩
  · exact wrap h0 unit (HH9.endpoint endOk init (fun k => (u _ st k).1)) wr
  · exact fun yes s hs k => (u s hs k).2.2.trans (terminalRate yes k)

set_option maxRecDepth 4000 in
theorem carry {p' : Packet} (live : InTube i h L n p a)
    (base : HH9.audit p = true) (an : anOK p.y.u p.e.an p.r.an p.D = true)
    (bx : HH9.boxOK p = true) (good : jOK p J (nearN p) = true)
    (con : HH9.control 0 n false a b J F M C Cp W E e = true)
    (ln : linkOK p p' = true) (ok : HHTransit.valid n p = true) :
    InTube i h L (n+1) p' b := by
  intro q hq
  have same : HH9.control i n false a b J F M C Cp W E e = true := by
    simpa only [HH9.control,HH9.endOK,Bool.false_eq_true,if_false] using con
  obtain ⟨c,t,_⟩ := transport live base an bx good same ⟨by norm_num [stop],le_rfl⟩ q hq
  refine ⟨(live q hq).1,HHTransit.advance (live q hq).2.1 c ok,?_⟩
  rw [link8 ln]
  exact t


def Prefix (m : ℕ) (p : Packet) (a : Frame) (n : ℕ) (r : Packet) (b : Frame) : Prop :=
  ∀ {i h L}, InTube i h L m p a → InTube i h L n r b

theorem Prefix.trans {m k : ℕ} {r t : Packet} {c : Frame}
    (left : Prefix m p a n r b) (right : Prefix n r b k t c) : Prefix m p a k t c :=
  fun start => right (left start)

end HH9.Shared
#print axioms HH9.Shared.seed_strip
#print axioms HH9.Shared.carry
#print axioms HH9.Shared.Prefix.trans

````

### `formal/SharedHit9.lean`

````lean
<!-- R9 formal/SharedHit9.lean 5740 0572efde71c88141a84b0790b0a8b7be4d1523d8b00f5f0d29e7bdd12b321300 -->
import ArrivalTests9

/-!
# Reusing one frame for several terminal hits

The nominal voltage test combines the signed reference offset with
the shift in launch parameters before taking absolute values. After
a first hit is found, its voltage row tightens the arc length used
for all four output estimates. No particular flight is assumed.
-/
noncomputable section
namespace HH9.Shared
open HH8 HHTrial HHHit HHLink HHSection HH26 Set HH26.Gram
open scoped Matrix

variable {i j : ℤ} {n : ℕ} {p : Packet} {w : Frame} {q : Y}
    {h : V3} {L : Matrix (Fin 3) (Fin 3) ℝ} {z v Δ : RV}

def nominal (w : Frame) (h : V3) (L : Matrix (Fin 3) (Fin 3) ℝ) (Δ : RV) : ℝ :=
  (∑ l, |(liftV w.V * L) 0 l|) + |Δ 0 + (liftV w.V *ᵥ h) 0| +
    vec w.R 0 + 1/10^16

theorem voltage (hq : q ∈ cube) (fz : w.holds (h + L *ᵥ params q) z)
    {y : ℝ} (ep : |y - 9/2 - Δ 0| ≤ 1/10^16) :
    |z 0 + y - 9/2| ≤ nominal w h L Δ := by
  let c := liftV w.V *ᵥ (h + L *ᵥ params q)
  have e : |z 0 - c 0| ≤ vec w.R 0 := fz.1 0
  have split : z 0 + y - 9/2 =
      ((liftV w.V * L) 0 ⬝ᵥ params q + (Δ 0 + (liftV w.V *ᵥ h) 0)) +
      (z 0 - c 0) + (y - 9/2 - Δ 0) := by
    simp only [c,Matrix.mulVec_add,Matrix.mulVec_mulVec,Pi.add_apply]
    change _ = (((liftV w.V * L) *ᵥ params q) 0 + _) + _ + _
    ring
  rw [split]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ e)) ep
  exact (abs_add_le _ _).trans (add_le_add (HHGram.cube_row (unit hq) _) le_rfl)

open HHTransit in
private theorem firstFlight {x : State} (prior : Prior x n) (c : Close x n p)
    (band : Icc (T i - eta) (T i + eta) ⊆ Icc (time n) (time (n+1)))
    (riseP : rising p) (small : |HHTrial.v x (T i)| ≤ 49/10^10) :
    ∃ t, First x t ∧ |t-T i| < eta := by
  have dh : ∀ t ∈ Icc (time n) (time (n+1)), HasDerivAt (HHTrial.v x) (HHTrial.w x t) t :=
    fun _ ht => dv prior.safe ((time_pos _).trans ht.1)
  have endpoints : T i - eta ≤ T i + eta := by linarith only [margin]
  have l := (band (left_mem_Icc.mpr endpoints)).1
  have u := (band (right_mem_Icc.mpr endpoints)).2
  obtain ⟨t,ht,b,zero,d,unique⟩ := root dh (by norm_num : (0:ℝ) < 1) (rise c riseP)
    (by norm_num : (0:ℝ) ≤ 49/10^10) (s:=T i)
    (by linarith only [margin,l]) (by linarith only [margin,u]) (by rwa [one_mul])
  refine ⟨t,⟨(time_pos _).trans_lt ht.1,sub_eq_zero.mp zero,d,?_⟩,b.trans_lt margin⟩
  intro s hs st hit
  have vz : HHTrial.v x s = 0 := sub_eq_zero.mpr hit
  rcases le_or_gt s (time n) with earlier|later
  · exact prior.prior.down (fun _ hu => dv prior.safe hu.1) ⟨hs,earlier⟩ vz
  · exact (st.ne (unique s ⟨later.le,(st.trans ht.2).le⟩ vz)).elim

theorem arrive (hq : q ∈ cube) (prior : HHTransit.Prior (tilt i q) n)
    (c : HHTransit.Close (tilt i q) n p)
    (band : Icc (T i - eta) (T i + eta) ⊆ Icc (time n) (time (n+1)))
    (riseP : rising p)
    (refEq : z = pack (traj (tilt i q) (T i)) - p.ref (T i - time n))
    (fz : w.holds (h + L *ᵥ params q) z)
    (pos : ∀ k, |p.ref (T i - time n) k - pack (center j) k - Δ k| ≤ 1/10^16)
    (vel : ∀ s ∈ Icc (T i - eta) (T i + eta), ∀ k,
      |pack (field J0 (traj (tilt i q) s)) k - v k| ≤ 2*vtol k)
    (small : nominal w h L Δ ≤ 49/10^10) (up : 0 < v 0)
    (tight : nominal w h L Δ + 2*vtol 0*(5/10^9) < (2/10^9)*v 0) :
    ∃ t, First (tilt i q) t ∧ |t-T i| < eta ∧ |t-T i| < 2/10^9 ∧
      ∀ k, |(pack (flow J0 (tilt i q,t)) - pack (center j) - (t-T i) • v - z - Δ) k| ≤
        1/10^16 + 2*vtol k*(2/10^9) := by
  have smallV := voltage hq fz (y:=p.ref (T i-time n) 0) (Δ:=Δ) (pos 0)
  rw [refEq,Pi.sub_apply,sub_add_cancel] at smallV
  change |(traj (tilt i q) (T i)).1 - 9/2| ≤ _ at smallV
  obtain ⟨t,hit,near⟩ := firstFlight prior c band riseP (smallV.trans small)
  have posE := (abs_nonneg _).trans near.le
  have start : T i ∈ Icc (T i - eta) (T i + eta) :=
    ⟨sub_le_self _ posE,le_add_of_nonneg_right posE⟩
  have stop : t ∈ Icc (T i - eta) (T i + eta) := by
    obtain ⟨a,b⟩ := abs_lt.mp near
    constructor <;> linarith only [a,b]
  have arc (k : Fin 4) :
      |pack (traj (tilt i q) t) k - pack (traj (tilt i q) (T i)) k - (t-T i)*v k| ≤
        2*vtol k*|t-T i| := by
    have der : ∀ s ∈ Icc (T i - eta) (T i + eta),
        HasDerivAt (fun u => pack (traj (tilt i q) u) k - u*v k)
          (pack (field J0 (traj (tilt i q) s)) k - v k) s := by
      intro s hs
      have m := HHTransit.deriv prior.safe ((time_pos _).trans (band hs).1) k
      have a := m.sub ((hasDerivAt_id' s).mul_const (v k))
      rw [one_mul] at a
      exact a
    have a := two_sided der (fun s hs => vel s hs k) start stop
    convert a using 2
    ring
  have dt : |t-T i| < 2/10^9 := by
    have e := arc 0
    change |(traj (tilt i q) t).1 - (traj (tilt i q) (T i)).1 - (t-T i)*v 0| ≤ _ at e
    rw [show (traj (tilt i q) t).1 = 9/2 from hit.hit] at e
    have a := (abs_add_le _ _).trans (add_le_add smallV e)
    rw [show (traj (tilt i q) (T i)).1 - 9/2 +
      (9/2 - (traj (tilt i q) (T i)).1 - (t-T i)*v 0) = -((t-T i)*v 0) by ring,
      abs_neg,abs_mul,abs_of_pos up] at a
    apply (mul_lt_mul_iff_left₀ up).mp
    exact a.trans_lt ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (near.le.trans (by norm_num [eta,val,B,HH26.S] : eta ≤ 5/10^9))
      (by norm_num [vtol]))).trans_lt tight)
  refine ⟨t,hit,near,dt,?_⟩
  intro k
  have g := (arc k).trans (mul_le_mul_of_nonneg_left dt.le (by fin_cases k <;> norm_num [vtol]))
  have e := pos k
  rw [refEq]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,abs_le,traj] at e g ⊢
  constructor <;> linarith only [e.1,e.2,g.1,g.2]

end HH9.Shared
#print axioms HH9.Shared.arrive

````

### `formal/SharedRows9.lean`

````lean
<!-- R9 formal/SharedRows9.lean 3421 634ca8baf0b055175fbe68a2c1a3c72c16109bb67cd775593565e0d4e60d41af -->
import Terminal9

/-!
# Projecting a shared terminal frame into a particular target

The frame was propagated in coordinates p = h + L q of a common
launch domain. The output must be compared with the original q.
The reference displacement Δ and the propagated center correction
V h are added before the signed projection and absolute value.
The error allowance uses a clock radius of 2 / 10^9 ms.
-/
noncomputable section
namespace HH9.Shared
open HH8 HHHit HHSection HHLink HH26 HH26.Gram
open scoped Matrix

def allowance (i : Fin 4) : ℝ := 1/10^16 + 2*vtol i*(2/10^9)

def cost (w : Frame) (h : V3) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (Δ row : RV) (k : Fin 3) : ℝ :=
  10^12 * vec w.r k.castSucc +
  (∑ i, |(row - (10^12:ℝ) • mat w.D k.castSucc) i| * vec w.R i) +
  (∑ i, |row i| * allowance i) +
  |row ⬝ᵥ (Δ + liftV w.V *ᵥ h)| +
  (∑ l, |(row ᵥ* (liftV w.V * L) - aim k) l|)

variable {w : Frame} {q : Y} {j : ℤ} {x : State} {t : ℝ} {z v Δ : RV}
  {h : V3} {L : Matrix (Fin 3) (Fin 3) ℝ}

theorem row_bound {y : RV} (hq : q ∈ cube) (fz : w.holds (h + L *ᵥ params q) z)
    (e : ∀ i, |(y-z-Δ) i| ≤ allowance i) (row : RV) (k : Fin 3) :
    |row ⬝ᵥ y - aim k ⬝ᵥ params q| ≤ cost w h L Δ row k := by
  let ξ := z - liftV w.V *ᵥ (h + L *ᵥ params q)
  let d := mat w.D k.castSucc
  have eq : row ⬝ᵥ y - aim k ⬝ᵥ params q =
      10^12 * (d ⬝ᵥ ξ) + (row - (10^12:ℝ) • d) ⬝ᵥ ξ +
      row ⬝ᵥ (y-z-Δ) + row ⬝ᵥ (Δ + liftV w.V *ᵥ h) +
      (row ᵥ* (liftV w.V * L) - aim k) ⬝ᵥ params q := by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_dotProduct]
    simp only [ξ,Matrix.mulVec_add,Matrix.mulVec_mulVec,dotProduct_sub,dotProduct_add,
      Matrix.dotProduct_mulVec]
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (HHGram.cube_row (unit hq) _))
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_add_le _ _).trans (add_le_add ?_ (HHGram.row_bound e _))
  refine (abs_add_le _ _).trans (add_le_add ?_ (HHGram.row_bound fz.1 _))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10^12)]
  exact mul_le_mul_of_nonneg_left (fz.2 k.castSucc) (by norm_num)

/-- The velocity correction vanishes in each inverse row.
The residual and all three coordinate bounds refer to the same hit. -/
theorem terminal {b : V3} (hq : q ∈ cube) (hx : x.1 = 9/2)
    (fz : w.holds (h + L *ᵥ params q) z)
    (corrected : ∀ k, |(pack x - pack (center j) - t • v - z - Δ) k| ≤
      1/10^16 + 2*vtol k*(2/10^9)) (nz : v 0 ≠ 0)
    (caps : ∀ k, cost w h L Δ (Signed.Hrow v k) k < b k) :
    let y := HH26.inv j x
    |y.1 - 3/2*q.1| < b 0 ∧ |y.2.1| < b 1 ∧ |y.2.2| < b 2 := by
  let y := HH26.inv j x
  have g (k : Fin 3) : |params y k - aim k ⬝ᵥ params q| < b k := by
    have u := row_bound hq fz corrected (Signed.Hrow v k) k
    rw [dotProduct_sub,dotProduct_smul,Signed.kill nz,smul_zero,sub_zero,
      Signed.read _ _ _ hx] at u
    exact u.trans_lt (caps k)
  have x0 := g 0
  have x1 := g 1
  have x2 := g 2
  change |y.1 - (Pi.single 0 (3/2) : V3) ⬝ᵥ params q| < b 0 at x0
  change |y.2.1 - (0 : V3) ⬝ᵥ params q| < b 1 at x1
  change |y.2.2 - (0 : V3) ⬝ᵥ params q| < b 2 at x2
  rw [single_dotProduct] at x0
  rw [zero_dotProduct,sub_zero] at x1 x2
  exact ⟨x0,x1,x2⟩

end HH9.Shared

#print axioms HH9.Shared.row_bound
#print axioms HH9.Shared.terminal

````

### `formal/Sharp9.lean`

````lean
<!-- R9 formal/Sharp9.lean 2438 8ace8438739fcc4424668202aaee26972329e1bd1d1d683e17e82704b83d5d48 -->
import GramTilt
import Robust8

/-!
# Restricting the input for a quantitatively controlled crossing

The central region criterion certifies membership in the whole target
box. The second restriction is necessary for membership in its tilted
subpatch. It bounds the input using all three target estimates.
-/
noncomputable section
namespace HH9
open HH8 HHHit HH26 HHSection HH26.Gram

def Sharp (i j : ℤ) (b : V3) : Prop :=
  ∀ x ∈ patch i,
    let y := HH26.inv j (P x)
    |y.1 - 3/2*ν i x| < b 0 ∧ |y.2.1| < b 1 ∧ |y.2.2| < b 2

namespace Sharp
variable {i j : ℤ} {b : V3} {x : State} {r : ℝ}

theorem inside (h : Sharp i j b) (edge : TiltedEdge i j)
    (hx : x ∈ patch i) (small : |ν i x| ≤ r)
    (width : b 0 + 3/2*r ≤ 1) (second : b 1 ≤ 1) (third : b 2 ≤ 1) :
    P x ∈ region j := by
  obtain ⟨h₀,h₁,h₂⟩ := h x hx
  refine ⟨HH26.inv j (P x),⟨?_,abs_le.mp (h₁.le.trans second),abs_le.mp (h₂.le.trans third)⟩,
    point_inv j (Single.timing edge hx).hit⟩
  obtain ⟨l,u⟩ := abs_lt.mp h₀
  obtain ⟨a,c⟩ := abs_le.mp small
  constructor <;> linarith only [a,c,l,u,width]

theorem localize (h : Sharp i j b) (hx : x ∈ patch i) (hy : P x ∈ patch j)
    (width : b 0 + (|α j| + |β j| * b 1 + |γ j| * b 2) ≤ 3/2*r) :
    |ν i x| < r := by
  obtain ⟨h₀,h₁,h₂⟩ := h x hx
  obtain ⟨q,hq,eq⟩ := hy
  rw [←eq,tilt,inv_point,expand] at h₀ h₁ h₂
  have first : |q.1| ≤ 1 := abs_le.mpr hq.1
  have l : |α j*q.1| ≤ |α j| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) first
  have m : |β j*q.2.1| ≤ |β j| * b 1 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₁.le (abs_nonneg _)
  have n : |γ j*q.2.2| ≤ |γ j| * b 2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₂.le (abs_nonneg _)
  let a := α j*q.1 + β j*q.2.1 + γ j*q.2.2
  have bound : |a| ≤ |α j| + |β j| * b 1 + |γ j| * b 2 :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add l m)) n)
  have diff : |3/2*ν i x - a| < b 0 := by rw [abs_sub_comm]; exact h₀
  have v := (abs_sub_le (3/2*ν i x) a 0)
  rw [sub_zero,sub_zero] at v
  have w := (v.trans_lt (add_lt_add_of_lt_of_le diff bound)).trans_le width
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/2)] at w
  exact lt_of_mul_lt_mul_left w (by norm_num)

end Sharp
end HH9
#print axioms HH9.Sharp.localize
#print axioms HH9.Sharp.inside

````

### `formal/Speed9.lean`

````lean
<!-- R9 formal/Speed9.lean 259 1f7031ca841d741d94f2dbb390d7ffcd37f54f0a2c12605497c99cb6ec1b6728 -->
import Phase9

/-! Integer trial velocities at the two nominal returns, in units of 10⁻¹⁰. -/
namespace HH9

def S7.speedN : HH8.IV := ![12874916402,123046297,22789347,2727431]
def S8.speedN : HH8.IV := ![12728003923,121509228,22162393,-560631]

end HH9

````

### `formal/Stress9.lean`

````lean
<!-- R9 formal/Stress9.lean 1697 a075e0b10f143f44eb9601d526089938f6b370fd110d31b67ac32f6609136045 -->
import Rows7X

/-!
# Cost of discarding signed information on the last frame of 7 to 8

This tests the componentwise triangle bound on the very same input
data. Even the residual term alone would exceed the allowed total in
all three rows. The values below concern that upper bound, not a lower
bound on the error of the physical solution.
-/
noncomputable section
namespace HH9
open HH8 HHHit HHSection HHLink HH26 HH26.Gram Signed
open scoped Matrix

def boxCost (w : Frame) (v : RV) (k : Fin 3) : ℝ :=
  ∑ i, |Hrow v k i| * vec w.R i

theorem box_estimate {w : Frame} {q : V3} {z : RV} (f : w.holds q z)
    (v : RV) (k : Fin 3) :
    |Hrow v k ⬝ᵥ (z - liftV w.V *ᵥ q)| ≤ boxCost w v k :=
  HHGram.row_bound f.1 _

namespace S7

private theorem cons2 {α : Type} {m : ℕ} (x : α) (v : Fin (m+2) → α) :
    Matrix.vecCons x v 2 = v 1 := rfl
private theorem cons3 {α : Type} {m : ℕ} (x : α) (v : Fin (m+3) → α) :
    Matrix.vecCons x v 3 = v 2 := rfl

set_option maxHeartbeats 8000000 in
theorem box_costs (k : Fin 3) :
    ![(12:ℝ),1,4] k < boxCost fr294 (HH9.speed speedN) k := by
  fin_cases k <;>
    norm_num [boxCost,Fin.sum_univ_succ,vec,Hrow,extended,HH9.speed,speedN,fr294,A,
      cons2,cons3,params,determinant,HH26.cross,HH26.dot,M,N,H,HH26.row,val,HH26.S,B,
      abs_of_pos,abs_of_neg]

theorem signed_gain (k : Fin 3) :
    Signed.cost fr294 (Hrow (HH9.speed speedN) k) k < limit k ∧
    limit k < boxCost fr294 (HH9.speed speedN) k := by
  refine ⟨terminalOK.2 k,lt_of_le_of_lt ?_ (box_costs k)⟩
  fin_cases k <;> norm_num [limit,cons2]

end S7
end HH9
#print axioms HH9.box_estimate
#print axioms HH9.S7.box_costs
#print axioms HH9.S7.signed_gain

````

### `formal/Terminal9.lean`

````lean
<!-- R9 formal/Terminal9.lean 4053 06d39fd5e8ab8039e9c6888c98e7b11faf2efaf2013952bb5a0be53d37599830 -->
import Wrap8
import HitInput8

/-!
# A signed terminal projection for an arbitrary target chart

The fourth column of the augmented chart is the reference velocity.
The first three inverse rows annihilate that velocity. At the last
frame we may therefore align three signed projections with those
rows. Their rounding error is charged against the physical box.
No inverse or orthogonality assumption on the frame is required.
-/
noncomputable section
namespace HH9
open HH8 HHHit HHSection HHLink HH26 HH26.Gram
open scoped Matrix

namespace Signed

def extended (v : RV) (a b c : ℝ) : RV :=
  ![-(a*v 1 + b*v 2 + c*v 3)/v 0,a,b,c]

def Hrow (v : RV) (k : Fin 3) : RV :=
  extended v (params (cross N H) k / determinant) (params (cross H M) k / determinant)
    (params (cross M N) k / determinant)

theorem kill {v : RV} (nz : v 0 ≠ 0) (k : Fin 3) : Hrow v k ⬝ᵥ v = 0 := by
  simp [Hrow,extended,dotProduct,Fin.sum_univ_succ]
  field_simp
  ring

theorem read (v : RV) (k : Fin 3) (j : ℤ) {x : State} (hx : x.1 = 9/2) :
    Hrow v k ⬝ᵥ (pack x - pack (center j)) = params (HH26.inv j x) k := by
  have z : x.1 - (center j).1 = 0 := by change x.1 - 9/2 = 0; rw [hx,sub_self]
  fin_cases k <;> simp [Hrow,extended,dotProduct,Fin.sum_univ_succ,pack,
    params,HH26.inv,z] <;> ring

def toll (i : Fin 4) : ℝ := 1/10^16 + 2*vtol i*(5/10^9)

def cost (w : Frame) (h : RV) (k : Fin 3) : ℝ :=
  10^12 * vec w.r k.castSucc +
  (∑ i, |(h - (10^12:ℝ) • mat w.D k.castSucc) i| * vec w.R i) +
  (∑ i, |h i| * toll i) +
  (∑ l, |(h ᵥ* liftV w.V - aim k) l|)

theorem bound {w : Frame} {q : Y} {z y : RV} (hq : q ∈ cube)
    (fz : w.holds (params q) z) (e : ∀ i, |(y-z) i| ≤ toll i) (h : RV) (k : Fin 3) :
    |h ⬝ᵥ y - aim k ⬝ᵥ params q| ≤ cost w h k := by
  let x := z - liftV w.V *ᵥ params q
  let d := mat w.D k.castSucc
  have eq : h ⬝ᵥ y - aim k ⬝ᵥ params q =
      10^12 * (d ⬝ᵥ x) + (h - (10^12:ℝ) • d) ⬝ᵥ x +
      h ⬝ᵥ (y-z) + (h ᵥ* liftV w.V - aim k) ⬝ᵥ params q := by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_sub,sub_dotProduct]
    simp only [x,dotProduct_sub,Matrix.dotProduct_mulVec]
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (HHGram.cube_row (unit hq) _))
  refine (abs_add_le _ _).trans (add_le_add ?_ (HHGram.row_bound e _))
  refine (abs_add_le _ _).trans (add_le_add ?_ (HHGram.row_bound fz.1 _))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10^12)]
  exact mul_le_mul_of_nonneg_left (fz.2 k.castSucc) (by norm_num)

theorem chart {w : Frame} {q : Y} {j : ℤ} {x : State} {t : ℝ} {z v : RV}
    (hq : q ∈ cube) (hx : x.1 = 9/2) (fz : w.holds (params q) z)
    (corrected : ∀ k, |(pack x - pack (center j) - t • v - z) k| ≤ toll k)
    (nz : v 0 ≠ 0) (k : Fin 3) :
    |params (HH26.inv j x) k - aim k ⬝ᵥ params q| ≤ cost w (Hrow v k) k := by
  have b := bound hq fz corrected (Hrow v k) k
  rw [dotProduct_sub,dotProduct_smul,kill nz,smul_zero,sub_zero,read _ _ _ hx] at b
  exact b

end Signed

def TerminalOK (w : Frame) (v : RV) : Prop :=
  v 0 ≠ 0 ∧ ∀ k, Signed.cost w (Signed.Hrow v k) k < limit k

theorem terminal {w : Frame} {q : Y} {j : ℤ} {x : State} {t : ℝ} {z v : RV}
    (hq : q ∈ cube) (hx : x.1 = 9/2) (fz : w.holds (params q) z)
    (corrected : ∀ k, |(pack x - pack (center j) - t • v - z) k| ≤
      1/10^16 + 2*vtol k*(5/10^9)) (ok : TerminalOK w v) :
    let y := HH26.inv j x
    |y.1 - 3/2*q.1| < 1/2 ∧ |y.2.1| < 1 ∧ |y.2.2| < 1 := by
  let y := HH26.inv j x
  have g (k : Fin 3) : |params y k - aim k ⬝ᵥ params q| < limit k :=
    (Signed.chart hq hx fz corrected ok.1 k).trans_lt (ok.2 k)
  have x0 := g 0
  have x1 := g 1
  have x2 := g 2
  change |y.1 - (Pi.single 0 (3/2) : V3) ⬝ᵥ params q| < 1/2 at x0
  change |y.2.1 - (0 : V3) ⬝ᵥ params q| < 1 at x1
  change |y.2.2 - (0 : V3) ⬝ᵥ params q| < 1 at x2
  rw [single_dotProduct] at x0
  rw [zero_dotProduct,sub_zero] at x1 x2
  exact ⟨x0,x1,x2⟩

end HH9
#print axioms HH9.terminal

````

### `formal/Translate9.lean`

````lean
<!-- R9 formal/Translate9.lean 2928 767b49fcac42fa69d9e24784f71087a51cea8a64210e093b7872b4653bde01db -->
import Sharp9

/-!
# Reusing a single flight for different target boxes

All boxes use the same linear gate coordinates, so changing the target
adds a constant vector. This works even when the image extends outside
both boxes. Every first-return time and the input tilt remain unchanged.
-/
noncomputable section
namespace HH9
open HH26 HH26.Gram HHHit HHSection

def chartShift (j k : ℤ) := HH26.inv k (center j)

theorem chart_translation (j k : ℤ) (x : State) :
    HH26.inv k x = HH26.inv j x + chartShift j k := by
  ext <;> simp only [chartShift,HH26.inv,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub] <;> ring

/-- Transfer a sharp estimate under an arbitrary change of target. -/
theorem sharp_translate {i j k : ℤ} {b c : V3}
    (h : Sharp i j b)
    (a : b 0 + |(chartShift j k).1| ≤ c 0)
    (m : b 1 + |(chartShift j k).2.1| ≤ c 1)
    (n : b 2 + |(chartShift j k).2.2| ≤ c 2) : Sharp i k c := by
  intro x hx
  obtain ⟨u,v,w⟩ := h x hx
  simp only [chart_translation j k (P x),Prod.fst_add,Prod.snd_add]
  rw [add_sub_right_comm]
  exact ⟨(abs_add_le _ _).trans_lt ((add_lt_add_left u _).trans_le a),
    (abs_add_le _ _).trans_lt ((add_lt_add_left v _).trans_le m),
    (abs_add_le _ _).trans_lt ((add_lt_add_left w _).trans_le n)⟩

/-- The timing information is inherited from the original edge.
Only the three target-coordinate budgets change. -/
theorem translate {i j k : ℤ} {b : V3} (hi : Valid i)
    (edge : TiltedEdge i j) (h : Sharp i j b)
    (a : b 0 + |(chartShift j k).1| ≤ 1/2)
    (m : b 1 + |(chartShift j k).2.1| ≤ 1)
    (n : b 2 + |(chartShift j k).2.2| ≤ 1) : TiltedEdge i k := by
  intro q hq
  obtain ⟨t,hf,ht,_⟩ := edge q hq
  have s : Sharp i k limit := sharp_translate h a m n
  have out := s (tilt i q) ⟨q,hq,rfl⟩
  rw [hf.value,read_tilt hi] at out
  exact ⟨t,hf,ht,out⟩

/- The center displacement is computed directly from the dyadic
representatives, including the downward rounding of each gate. -/
set_option maxHeartbeats 3000000 in
theorem shift10 :
    |(chartShift 1 0).1| < 23694/10^6 ∧
    |(chartShift 1 0).2.1| < 47304/10^6 ∧
    |(chartShift 1 0).2.2| < 1/10^6 := by
  norm_num [chartShift,HH26.inv,center,show (1:ℤ).toNat = 1 from rfl,
    show (0:ℤ).toNat = 0 from rfl,trial,grid,HH26.S,B,val,HH26.row,
    determinant,cross,dot,M,N,H,abs_of_pos,abs_of_neg]

/-- Conditional self-loop. A sufficiently strong 0 to 1 flight
also supplies the other outgoing edge from source 0. -/
theorem self_from_margin {b : V3} (edge : TiltedEdge 0 1) (h : Sharp 0 1 b)
    (c0 : b 0 ≤ 47/100) (c1 : b 1 ≤ 95/100) (c2 : b 2 ≤ 999/1000) :
    TiltedEdge 0 0 := by
  obtain ⟨a,m,n⟩ := shift10
  exact translate (by norm_num [Valid]) edge h
    (by linarith only [c0,a]) (by linarith only [c1,m]) (by linarith only [c2,n])

end HH9
#print axioms HH9.translate
#print axioms HH9.shift10
#print axioms HH9.self_from_margin

````

### `formal/Transport9.lean`

````lean
<!-- R9 formal/Transport9.lean 2755 663c221070305076ea011c6ed49b7c44063a55fc771c06ab8b22819c5b5b5577 -->
import End9
import Launch9
import Local9
import JBound9

/-!
# One generic flight step

The invariant uses the original three real launch parameters on every
window. The source, the number of windows and the terminal phase are
free. Each ordinary step hands the next step the actual state, its signed
error bounds, and a proof that there is no earlier upward or tangent hit.
-/
noncomputable section
namespace HH9
open HH8 HHTrial HHSection HH26 HHTransit Set
open HH26.Gram (params)

variable {i : ℤ} {n : ℕ} {p : Packet} {a b : Frame} {J F : PM}
    {M C Cp : IM} {W E e : IV}

def stop (i : ℤ) (n : ℕ) (last : Bool) :=
  if last then HH26.T i - time n else (1:ℝ)/16

theorem transport {last : Bool} (h : Active i n p a)
    (base : HH9.audit p = true) (an : anOK p.y.u p.e.an p.r.an p.D = true)
    (bx : HH9.boxOK p = true) (good : jOK p J (nearN p) = true)
    (con : HH9.control i n last a b J F M C Cp W E e = true)
    (st : stop i n last ∈ Icc (0:ℝ) (1/16)) :
    ∀ q ∈ cube, Close (tilt i q) n p ∧ b.holds (params q) (HH8.δ (tilt i q) n p (stop i n last)) ∧
    (last = true → ∀ s ∈ Icc (0:ℝ) (1/16), ∀ k, |δv (tilt i q) n p s k| ≤ vtol k) := by
  simp only [HH9.control,Bool.and_eq_true] at con
  obtain ⟨⟨⟨fo,bud⟩,endOk⟩,wr⟩ := con
  obtain ⟨id0,fdev⟩ := f_sound fo
  obtain ⟨R,pe,width,exit,small,charge,sl,slow,terminalRate⟩ := HH9.budget_sound bud
  have nn (j k : Fin 4) : 0 ≤ mat (mag J) j k :=
    div_nonneg (by exact_mod_cast HHPacked.mass_nonneg (J j k)) hS.le
  have d := (HH9.box_sound bx (s:=0) ⟨le_rfl,by norm_num⟩).2.2
  intro q hq
  obtain ⟨prior,h0⟩ := h q hq
  have unit := HH26.Gram.unit hq
  have init := h0.bound unit
  have u := HH9.localTube (n:=n) (p:=p) (F:=pm F) (dF:=dpm F) (J:=pm J) prior.safe init id0
    (fun s _ => pm_deriv F s) (pm_mag F) nn pe width exit (resid9 base an d) small
    (HH9.j_bound base an bx good) (pm_mag J) fdev charge
  refine ⟨close8 (fun s hs => (u s hs 0).2) sl slow,?_,?_⟩
  · exact wrap h0 unit (HH9.endpoint endOk init (fun k => (u _ st k).1)) wr
  · exact fun yes s hs k => (u s hs k).2.2.trans (terminalRate yes k)

theorem carry {p' : Packet} (h : Active i n p a)
    (base : HH9.audit p = true) (an : anOK p.y.u p.e.an p.r.an p.D = true)
    (bx : HH9.boxOK p = true) (good : jOK p J (nearN p) = true)
    (con : HH9.control i n false a b J F M C Cp W E e = true)
    (ln : linkOK p p' = true) (ok : HHTransit.valid n p = true) :
    Active i (n+1) p' b := by
  intro q hq
  obtain ⟨c,t,_⟩ := HH9.transport h base an bx good con ⟨by norm_num [stop],le_rfl⟩ q hq
  refine ⟨HHTransit.advance (h q hq).1 c ok,?_⟩
  rw [link8 ln]
  exact t

end HH9
#print axioms HH9.transport
#print axioms HH9.carry

````

### `formal/Voltage9.lean`

````lean
<!-- R9 formal/Voltage9.lean 6292 5108543776393d4c1c31d01ef1e1762cdbe0226b3c4e69e7dabad2749602ba28 -->
import FieldDefs9

/-!
# Ionic voltage remainder on a physical neighborhood

The voltage equation is polynomial. The proof uses factored remainders
at the initial and final gate values, keeping all coefficients explicit.
-/
noncomputable section
namespace HH9
open HH8
open HHField
open scoped Matrix

namespace Voltage

private theorem cube {m t : ℝ} (hm : |m| ≤ 27/100) (hx : |m+t| ≤ 27/100) :
    |(m+t)^3 - m^3 - 3*m^2*t| ≤ 81/100*t^2 ∧
    |(m+t)^3 - m^3| ≤ 22/100*|t| := by
  have a : peak (m+t) m ≤ 27/100 := max_le hx hm
  constructor
  · rw [show (m+t)^3 - m^3 - 3*m^2*t = ((m+t)+2*m)*t^2 by ring,
      abs_mul,abs_of_nonneg (sq_nonneg t)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith only [hm,hx]
  · have b := power (m+t) m 2
    rw [add_sub_cancel_left] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have c := pow_le_pow_left₀ (peak_nn (m+t) m) a 2
    norm_num
    linarith only [c]

private theorem fourth {n t : ℝ} (hn : |n| ≤ 52/100) (hx : |n+t| ≤ 52/100) :
    |(n+t)^4 - n^4 - 4*n^3*t| ≤ 165/100*t^2 ∧
    |(n+t)^4 - n^4| ≤ 57/100*|t| := by
  have a : peak (n+t) n ≤ 52/100 := max_le hx hn
  constructor
  · rw [show (n+t)^4 - n^4 - 4*n^3*t = ((n+t)^2 + 2*n*(n+t) + 3*n^2)*t^2 by ring,
      abs_mul,abs_of_nonneg (sq_nonneg t)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_pow,abs_mul,abs_mul,abs_mul,abs_pow]
    have b := pow_le_pow_left₀ (abs_nonneg n) hn 2
    have c := pow_le_pow_left₀ (abs_nonneg (n+t)) hx 2
    have d := mul_le_mul hn hx (abs_nonneg (n+t)) (by norm_num)
    norm_num
    simp only [sq_abs] at b c
    linarith only [b,c,d]
  · have b := power (n+t) n 3
    rw [add_sub_cancel_left] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have c := pow_le_pow_left₀ (peak_nn (n+t) n) a 3
    norm_num
    linarith only [c]

set_option maxHeartbeats 1000000 in
theorem sodium {m h u a b d : ℝ} (hm : |m| ≤ 27/100) (hx : |m+a| ≤ 27/100)
    (hh : |h| ≤ 1/2) (hu : |115-u| ≤ 120) :
    |120 * ((m+a)^3*(h+b)*(115-(u+d)) - m^3*h*(115-u) -
        ((3*m^2*h*a + m^3*b)*(115-u) - m^3*h*d))| ≤
    6000*a^2 + 3500*|a| *|b| + 14*|a| *|d| + 3*|b| *|d| := by
  obtain ⟨p,q⟩ := cube hm hx
  have c : |(m+a)^3*(h+b) - m^3*h| ≤ 2/100*|b| + 1/2*(22/100*|a|) := by
    have hhx : |(m+a)^3| ≤ 2/100 := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hx 3).trans (by norm_num)
    exact product hhx hh q (by rw [add_sub_cancel_left])
  have l : |(m+a)^3*(h+b) - m^3*h - (3*m^2*h*a + m^3*b)| ≤
      (81/100*a^2)*(1/2) + (22/100*|a|)*|b| := by
    rw [show (m+a)^3*(h+b) - m^3*h - (3*m^2*h*a + m^3*b) =
            ((m+a)^3 - m^3 - 3*m^2*a)*h + ((m+a)^3 - m^3)*b by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul p hh (abs_nonneg h) (by positivity))
      (mul_le_mul_of_nonneg_right q (abs_nonneg _))
  rw [show (m+a)^3*(h+b)*(115-(u+d)) - m^3*h*(115-u) -
           ((3*m^2*h*a + m^3*b)*(115-u) - m^3*h*d) =
           ((m+a)^3*(h+b) - m^3*h - (3*m^2*h*a + m^3*b))*(115-u) -
           ((m+a)^3*(h+b) - m^3*h)*d by ring,
      abs_mul,abs_of_pos (show (0:ℝ)<120 by norm_num)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num : (0:ℝ) ≤ 120)).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul l hu (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right c (abs_nonneg _))) (by norm_num : (0:ℝ) ≤ 120)).trans ?_
  linarith only [sq_nonneg a, mul_nonneg (abs_nonneg a) (abs_nonneg b),
    mul_nonneg (abs_nonneg a) (abs_nonneg d),mul_nonneg (abs_nonneg b) (abs_nonneg d)]

theorem potassium {n u a d : ℝ} (hn : |n| ≤ 52/100) (hx : |n+a| ≤ 52/100)
    (hu : |u+12| ≤ 28) :
    |36 * ((n+a)^4*(u+d+12) - n^4*(u+12) - (4*n^3*a*(u+12) + n^4*d))| ≤
    1700*a^2 + 21*|a| *|d| := by
  obtain ⟨p,q⟩ := fourth hn hx
  rw [show (n+a)^4*(u+d+12) - n^4*(u+12) - (4*n^3*a*(u+12) + n^4*d) =
           ((n+a)^4 - n^4 - 4*n^3*a)*(u+12) + ((n+a)^4 - n^4)*d by ring,
      abs_mul,abs_of_pos (show (0:ℝ)<36 by norm_num)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 36)).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul p hu (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right q (abs_nonneg _))) (by norm_num : (0:ℝ) ≤ 36)).trans ?_
  linarith only [sq_nonneg a, mul_nonneg (abs_nonneg a) (abs_nonneg d)]

end Voltage

set_option maxHeartbeats 1500000 in
theorem voltage_remainder {y z w : RV} (box : FieldBox y) (small : ∀ i, w i ≤ 1/100)
    (hz : ∀ i, |z i| ≤ w i) (J sm sn : ℝ) :
    |field J (y+z) 0 - field J y 0 - (jac y sm sn *ᵥ z) 0| ≤ nonlinear w 0 := by
  obtain ⟨ul,uu,ml,mu,nl,nu,hl,hu⟩ := box
  have m : |y 1| ≤ 27/100 := by rw [abs_of_nonneg ml]; linarith
  have h : |y 3| ≤ 1/2 := by rw [abs_of_nonneg hl]; linarith
  have n : |y 2| ≤ 52/100 := by rw [abs_of_nonneg nl]; linarith
  have m' : |y 1 + z 1| ≤ 27/100 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg ml]
    linarith only [mu,hz 1,small 1]
  have n' : |y 2 + z 2| ≤ 52/100 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg nl]
    linarith only [nu,hz 2,small 2]
  have vu : |115-y 0| ≤ 120 := abs_le.mpr (by constructor <;> linarith)
  have vv : |y 0+12| ≤ 28 := abs_le.mpr (by constructor <;> linarith)
  have a := Voltage.sodium (b := z 3) (d := z 0) m m' h vu
  have b := Voltage.potassium (d := z 0) n n' vv
  have c := (abs_sub _ _).trans (add_le_add a b)
  rw [← sq_abs (z 1),← sq_abs (z 2)] at c
  refine le_trans (le_trans (le_of_eq (congrArg abs ?_)) c) ?_
  · simp [field,voltage,Matrix.mulVec,dotProduct,Fin.sum_univ_four,jac]
    ring
  · simp only [nonlinear, Matrix.cons_val_zero]
    have p (i : Fin 4) : 0 ≤ w i := (abs_nonneg _).trans (hz i)
    rw [← add_assoc]
    have p0 := p 0
    have p1 := p 1
    have p2 := p 2
    have p3 := p 3
    gcongr <;> apply hz

end HH9
#print axioms HH9.voltage_remainder

````

### `imports.txt`

````text
<!-- R9 imports.txt 1014 ffe9e225d0f66fb6d032636981df76c75d5d59c13f93695ad3d30536e158050f -->
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

````

### `num/bundle9.log`

````text
<!-- R9 num/bundle9.log 2193 1eccbd14213b7f654ebd522a409d07fd9ef273e45034dbeb8e3bd5af7ce1de7a -->
base 21 column scales in hundredths [1882, 9150, 101] shared complete steps 253
20 to 21 nominal_time_change_fs 86901 offset_x1e18 109989798323 corrected_x1e18 23917 error_ppm [469628, 304581, 6570] clock_fs 1845
21 to 22 nominal_time_change_fs 0 offset_x1e18 1 corrected_x1e18 1 error_ppm [469289, 304554, 6568] clock_fs 1845
22 to 23 nominal_time_change_fs 24665 offset_x1e18 31217336920 corrected_x1e18 1933 error_ppm [469316, 304556, 6568] clock_fs 1845
23 to 24 nominal_time_change_fs 31665 offset_x1e18 40077450385 corrected_x1e18 3183 error_ppm [469335, 304557, 6568] clock_fs 1845
24 to 25 nominal_time_change_fs 33652 offset_x1e18 42592116774 corrected_x1e18 3595 error_ppm [469340, 304558, 6568] clock_fs 1845
25 to 0 nominal_time_change_fs 34215 offset_x1e18 43305378026 corrected_x1e18 3716 error_ppm [469342, 304558, 6568] clock_fs 1845
0 to 1 nominal_time_change_fs 34363 offset_x1e18 43492862341 corrected_x1e18 3752 error_ppm [469342, 304558, 6568] clock_fs 1845
0 to 0 nominal_time_change_fs 34363 offset_x1e18 43492862341 corrected_x1e18 449878 error_ppm [493036, 351861, 6568] clock_fs 1845
1 to 2 nominal_time_change_fs 34015 offset_x1e18 43051481050 corrected_x1e18 3795 error_ppm [469342, 304558, 6568] clock_fs 1845
2 to 3 nominal_time_change_fs 20991 offset_x1e18 26567563747 corrected_x1e18 4671 error_ppm [469314, 304555, 6568] clock_fs 1845
maximum error ppm [493036, 351861, 6570] negative control 0 to 2 rejected
extension [19, 20, 21, 22, 23, 24, 25, 0, 1, 2] best base for first-row radius 20 radius ppm rounded DOWN 2755962 threshold 500000
extension [20, 21, 22, 23, 24, 25, 0, 1, 2, 3] best base for first-row radius 21 radius ppm rounded DOWN 5337170 threshold 500000
translation caps ppm [0, 0, 0] extra [(0, 0), (0, 24), (0, 25), (23, 0), (23, 1), (23, 25), (24, 0), (24, 1), (24, 24), (25, 1), (25, 24), (25, 25)]
shortest through 7 23 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 1, 2, 3, 4, 5, 6]
translation caps ppm [50000, 300000, 20000] extra [(0, 0), (0, 25), (23, 25), (24, 0), (24, 1), (24, 24), (25, 1), (25, 25)]
shortest through 7 24 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 1, 2, 3, 4, 5, 6]

````

### `num/bundle9.py`

````python
<!-- R9 num/bundle9.py 10369 f1af245a6e6c9df384d89b044b8b674dcfbf805b748b56262ce9462a5b77e6f2 -->
"""Planning experiment for sharing one flight across several source patches.

After the plan9.py run, from the review-kit directory:
    python3 -I num/bundle9.py numeric/centers.py num/scalar9.py scratchpilot

Only the standard library is used. Reuses the proposal, scalar and matrix
audits. No results here are Lean proofs. The central candidate uses the
same 253 full time steps and the same final tube for all inputs. Each
source has its own endpoint in that last step. Units are the units of the
ODE (one time unit is one millisecond). Error caps round up. Lower bounds are labeled separately.
"""
from collections import deque
from fractions import Fraction as Q
import json
from math import ceil
from pathlib import Path
import runpy
import sys

plan = runpy.run_path(str(Path(__file__).resolve().with_name('plan9.py')))
g, d = plan['gen'], plan['ctrl']
need, norm, dot, cost, mm = (d[k] for k in ('require','norm','dot','cost','mm'))
S, B, A = 2**118, 2**118//10**11, 10**30
I, U = range(4), range(3)
targets = [Q(1,2), Q(1), Q(1)]
eta = Q(500*B,S)
chart = d['scale'](g['chart'], S)
H = d['inverse']([row+[Q(i==0)] for i,row in enumerate(chart)])[:3]
tilts = d['scale'](g['tilts'], 10**12)


def center(i):
    return [Q(9,2)]+[Q(x*S//10**24, S) for x in tr[i][:3]]


def shift(i,j):
    delta = [x-y for x,y in zip(center(i),center(j),strict=True)]
    s = [dot(row, delta) for row in H]
    need([dot(row,s) for row in chart] == delta, 'chart shift')
    return s


def launch(i):
    return mm(chart,[tilts[i],[0,1,0],[0,0,1]])


def affine(i,base):
    # In the base's tilted chart the original input q lies at h+Lq.
    # This includes both the change of center and the change of tilt.
    a,b,c = shift(i,base)
    alpha,beta,gamma = tilts[base]
    h = [(a-b*beta-c*gamma)/alpha,b,c]
    L = [[tilts[i][0]/alpha,(tilts[i][1]-beta)/alpha,(tilts[i][2]-gamma)/alpha],
         [0,1,0],[0,0,1]]
    return h,L


def bundle(base,indices):
    maps = {i: affine(i,base) for i in indices}
    radii = [max(ceil(100*(abs(h[k])+norm(L[k]))) for h,L in maps.values()) for k in U]
    scale = [Q(r,100) for r in radii]
    X = [[x*y for x,y in zip(row,scale,strict=True)] for row in launch(base)]
    for i,(h,L) in maps.items():
        # Use p = h' + L' q everywhere, with |p_k| <= 1. In the projection
        # below, compare against the original q, never the enlarged p.
        a = [h[k]/scale[k] for k in U]
        M = [[x/scale[k] for x in L[k]] for k in U]
        need(all(abs(a[k])+norm(M[k])<=1 for k in U), 'input domain')
        need([y+dot(row,a) for y,row in zip(center(base),X)]==center(i), 'source shift')
        need(mm(X,M)==launch(i), 'same q')
        maps[i] = a,M
    start = dict(V=[[round(x*A) for x in row] for row in X],
                 D=g['frame0']([[0]*3]*3)['D'], R=[3]*4,r=[20]*4)
    V,D,R,r = d['frame']({'fr0':[start[k] for k in ('V','D','R','r')]},0)
    for i,row in enumerate(d['sub'](X,V)):
        need(norm(row)<=R[i] and norm(D[i])*R[i]<=r[i], 'launch rounding')
    return start,maps,radii


def tick(i):
    return 16*(tr[i][3]*S//10**24)-253*S


def packed(base):
    rows = json.loads((folder/f'{base}.json').read_text())
    need(len(rows)==254, 'window count')
    return rows


def certify_trial(base,rows,packet):
    # The central polynomials, J and F do not depend on the source scales.
    jac = plan['jac']
    prior = [x*2**220 for x in center(base)]
    for k,(t,z) in enumerate(zip(source['trajectory'](base),rows,strict=True)):
        need([t[key][0] for key in 'umnh']==prior, 'trial link')
        prior = [sum(t[key]) for key in 'umnh']
        packet(t,10**38,k,k==253)
        near = jac['check_box'](t,k)
        list(jac['probe'](t,z,k,near))
    return t


def advance(w,O,z,phase=None,D=None,verify=True):
    last = phase is not None
    M = ([[g['final'](f,phase) for f in row] for row in z['F']] if last else z['M'])
    W,E,e = g['tube'](w,z['J'],z['F'],last)
    nxt,O,C,Cp = g['propagate'](w,O,M,e,D)
    if verify:
        row = dict(frame=w,J=z['J'],F=z['F'],M=M,C=C,Cp=Cp,W=W,E=E,e=e,next=nxt)
        plan['transfer'](row,last,phase)
    return nxt,O


def reference(t,i):
    # Exact nominal offset. Round to a decimal grid with 20 places, then
    # charge 10^-16 per component. Enclose the full permitted clock band.
    r = tick(i)
    lo,hi = r-16*500*B,r+16*500*B
    need(0<lo<r<hi<S, 'phase')
    pos,v = [],[]
    for k,key in enumerate('umnh'):
        p = t[key]
        vel = [16*n*x for n,x in enumerate(p) if n]
        def point(poly):
            return g['horner'](poly,r,r,S)[0]/2**220
        y = point(p)
        x = Q(round(y*10**20),10**20)
        need(abs(y-x)+Q(1,2**220)<=Q(1,10**16), 'nominal error')
        pos.append(x)
        speed = Q(round(point(vel)*10**10),10**10)
        v.append(speed)
        interval = g['horner'](vel,lo,hi,S)
        need(all(abs(b/2**220-speed)<=d['v'][k] for b in interval), 'velocity')
        if k==0:
            need(vel[0]-norm(vel[1:])>=9*2**220//8 and speed>1, 'rising')
    P = [row+[s*eta] for row,s in zip(chart,v,strict=True)]
    inverse = d['inverse'](P)
    need(mm(inverse,P)==d['unit'], 'projection')
    return pos,v,inverse


def endpoint(i,j,frame,params,pos,v,inv):
    V,D,R,r = d['frame']({'fr0':[frame[k] for k in ('V','D','R','r')]},0)
    h,L = params
    VL = mm(V,L)
    # The reference is at the time for i, not at the time for the base.
    # Keep both the target displacement and Vh signed until after projection.
    offset = [a-b for a,b in zip(pos,center(j),strict=True)]
    shift = [dot(row,h)+x for row,x in zip(V,offset,strict=True)]
    nominal = norm(VL[0])+abs(shift[0])+R[0]+Q(1,10**16)
    need(nominal<Q(49,10**10)<eta<=Q(5,10**9), 'voltage at T_i')
    # First enclose the clock from the full admissible interval. Now use
    # this smaller radius when integrating the terminal velocity error.
    clock = (nominal+2*d['v'][0]*Q(5,10**9))/v[0]
    need(clock<Q(2,10**9), 'tight time')
    budget = [Q(1,10**16)+2*x*Q(2,10**9) for x in d['v']]
    proj = mm(inv[:3],VL)
    proj[0][0] -= Q(3,2)
    bounds = []
    for k,row in enumerate(proj):
        delta = [x-10**12*y for x,y in zip(inv[k],D[k],strict=True)]
        bounds.append(norm(row)+abs(dot(inv[k],shift))+cost(inv[k],budget)
                      + cost(delta,R)+10**12*r[k])
    return bounds,clock,max(abs(x) for x in offset),max(abs(x) for x in shift)


def candidate(packet):
    base = 21
    indices = [20,21,22,23,24,25,0,1,2]
    rows = packed(base)
    t = certify_trial(base,rows,packet)
    w,maps,radii = bundle(base,indices)
    print('base',base,'column scales in hundredths',radii,'shared complete steps 253')
    O = g['mat'](lambda i,k:int(i==k)*g['G'])
    for z in rows[:-1]:
        w,O = advance(w,O,z)
    largest = [0]*3
    for i in indices:
        pos,v,inv = reference(t,i)
        D = [[round(x*10**6) for x in row] for row in inv]
        last,_ = advance(w,O,rows[-1],tick(i),D)
        for j in ([1,0] if i==0 else [(i+1)%26]):
            loss,clock,raw,signed = endpoint(i,j,last,maps[i],pos,v,inv)
            need(all(a<b for a,b in zip(loss,targets,strict=True)), 'projection budget')
            if i==0 and j==1:
                caps = [Q(47,100),Q(95,100),Q(999,1000)]
                need(all(a<b for a,b in zip(loss,caps,strict=True)), 'self-loop margin')
            largest = [max(a,b) for a,b in zip(loss,largest)]
            dt = Q(abs(tick(i)-tick(base)),16*S)
            print(i,'to',j,'nominal_time_change_fs',ceil(dt*10**12),
                  'offset_x1e18',ceil(raw*10**18),'corrected_x1e18',ceil(signed*10**18),
                  'error_ppm',[ceil(x*10**6) for x in loss],'clock_fs',ceil(clock*10**12))
        if i==0:
            wrong,_,_,_ = endpoint(i,2,last,maps[i],pos,v,inv)
            need(wrong[0]>=targets[0], 'wrong target not detected')
    print('maximum error ppm',[ceil(x*10**6) for x in largest],
          'negative control 0 to 2 rejected',flush=True)


def expansion(indices):
    # A necessary condition for this particular recipe is 10^12*r[0]<1/2
    # even on the base itself. Try all choices of base within the cluster.
    # No claim about different trial centers, scalings or tube algorithms.
    lower = []
    for base in indices:
        rows = packed(base)
        w,_,_ = bundle(base,indices)
        O = g['mat'](lambda i,k:int(i==k)*g['G'])
        for z in rows[:-1]:
            w,O = advance(w,O,z,verify=False)
        D = rows[-1]['next']['D']
        w,_ = advance(w,O,rows[-1],tick(base),D,verify=False)
        lower.append((Q(w['r'][0]*10**12,A),base))
    r,base = min(lower)
    need(r>=targets[0], 'possible improvement')
    print('extension',indices,'best base for first-row radius',base,
          'radius ppm rounded DOWN',r*10**6//1,'threshold 500000',flush=True)


def shortcuts():
    # Necessary translation condition with zero error vs a hypothetical
    # uniform margin on the translated edges only. The normal cycle edges
    # are retained. This does not verify entropy for a different graph.
    for caps in ([0,0,0],[Q(5,100),Q(3,10),Q(2,100)]):
        edges = {i:[] for i in range(26)}
        extra = []
        for i in range(26):
            for k in range(26):
                vec = shift((i+1)%26,k)
                if all(abs(x)+b<y for x,b,y in zip(vec,caps,targets,strict=True)):
                    edges[i].append(k)
                    if k!=(i+1)%26:
                        extra.append((i,k))
        queue,seen = deque([[7]]),{7}
        while queue:
            path = queue.popleft()
            if 7 in edges[path[-1]]:
                break
            for j in edges[path[-1]]:
                if j not in seen:
                    queue.append(path+[j])
                    seen.add(j)
        print('translation caps ppm',[int(x*10**6) for x in caps],'extra',extra)
        print('shortest through 7',len(path),path)


if __name__=='__main__':
    if len(sys.argv)!=4:
        raise SystemExit(__doc__)
    source = runpy.run_path(sys.argv[1])
    tr = source['tr']
    deps = {k:source[k] for k in 'names S norm velocity prime residuals'.split()}
    packet = runpy.run_path(sys.argv[2],init_globals=deps)['packet']
    folder = Path(sys.argv[3])
    candidate(packet)
    expansion([19,20,21,22,23,24,25,0,1,2])
    expansion([20,21,22,23,24,25,0,1,2,3])
    shortcuts()

````

### `num/checkj9.log`

````text
<!-- R9 num/checkj9.log 1310 24b816f2f4bb34e13d6738babe07a5f386f1dabe5cd2182d4b85738b214b6167 -->
source 7 PASS 4704 Jacobian residuals on 294 steps, 36 near the removable point
Reference voltage crosses 10 mV on step(s) [78, 176]
row 0 max digit ratio <= 46140 /10^6 at step 146 max fraction of Jacobian tolerance <= 125 /10^6 at step 146
row 1 max digit ratio <= 684874 /10^6 at step 228 max fraction of Jacobian tolerance <= 125 /10^6 at step 78
row 2 max digit ratio <= 766069 /10^6 at step 176 max fraction of Jacobian tolerance <= 128 /10^6 at step 227
row 3 max digit ratio <= 377412 /10^6 at step 31 max fraction of Jacobian tolerance <= 126 /10^6 at step 163
PASS four signed coefficient mutations rejected
source 8 PASS 4192 Jacobian residuals on 262 steps, 38 near the removable point
Reference voltage crosses 10 mV on step(s) [77, 148]
row 0 max digit ratio <= 45819 /10^6 at step 251 max fraction of Jacobian tolerance <= 125 /10^6 at step 251
row 1 max digit ratio <= 594713 /10^6 at step 203 max fraction of Jacobian tolerance <= 124 /10^6 at step 38
row 2 max digit ratio <= 758422 /10^6 at step 78 max fraction of Jacobian tolerance <= 136 /10^6 at step 156
row 3 max digit ratio <= 372712 /10^6 at step 67 max fraction of Jacobian tolerance <= 124 /10^6 at step 67
PASS four signed coefficient mutations rejected
PASS 8896 entries in total. Analytic rate error allowance supplied by Lean.

````

### `num/checkj9.py`

````python
<!-- R9 num/checkj9.py 6940 cb8ad405579cd494e60d3bbb62b7ecf10f42d0dff03aeb72f920413edbe1caae -->
"""Independent Jacobian residual check by direct integer convolutions.

Run from a reconstructed archive with CPython 3.12 and the standard library.
Supply the Round 7 generator, the Round 9 witness directory and one
or more source indices. This code shares the trial input data with the Lean proof but does
not use the packed polynomial code or the QR witness generator.
"""
import runpy
from fractions import Fraction as Rat
import math, json, sys
from pathlib import Path
from itertools import zip_longest


class Error(ArithmeticError):
    pass


def check_box(t, step):
    """Direct coefficient-sum tests in units of the physical state."""
    for name, lo, hi in [('u', -400, 1600), ('m', 0, 26), ('n', 0, 51), ('h', 0, 49)]:
        x = t[name]
        d = sum(map(abs, x[1:]))
        if lo * 2**220 > 100 * (x[0] - d) or 100 * (x[0] + d) > hi * 2**220:
            raise Error(('box', step, name))
    u = t['u']
    radius = sum(map(abs, u[1:]))
    displacement = abs(u[0] - 10 * 2**220)
    near = displacement - radius < 2**220
    if near and displacement + radius > 5 * 2**219:
        raise Error(('near', step))
    return near


def check_shape(z, step):
    J = z['J']
    if len(J) != 4 or any(len(row) != 4 for row in J):
        raise Error(('matrix shape', step))
    for row in J:
        for coeffs in row:
            if not isinstance(coeffs, list) or any(type(a) is not int for a in coeffs):
                raise Error(('integer coefficients', step))



class P:
    """Unreduced polynomial numerator with a common positive denominator."""
    def __init__(self, v, d=1):
        self.v = v if isinstance(v, list) else [v]
        self.d = d

    def __add__(a, b):
        if isinstance(b, int):
            b = P(b)
        d = math.lcm(a.d, b.d)
        f, g = d // a.d, d // b.d
        return P([f*x + g*y for x, y in zip_longest(a.v, b.v, fillvalue=0)], d)

    __radd__ = __add__

    def __neg__(a):
        return P([-t for t in a.v], a.d)

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return b + (-a)

    def __mul__(a, b):
        if isinstance(b, int):
            b = P(b)
        if not a.v or not b.v:
            return P([], a.d*b.d)
        v = [0] * (len(a.v) + len(b.v) - 1)
        for i, x in enumerate(a.v):
            for j, y in enumerate(b.v):
                v[i+j] += x*y
        return P(v, a.d*b.d)

    __rmul__ = __mul__


def probe(t,z,index,near):
    u,m,n,h,am,bm,an,bn,ah,bh=[P(t[k],2**220)for k in 'u m n h am bm an bn ah bh'.split()]
    zm=(25-u)*P(1,10);zn=(10-u)*P(1,10)
    sn=10*an
    if near:
        # At the removable point use the denominator-free polynomial
        # sum z^k / (k+2)! for k = 0,...,8.
        G=P(1,math.factorial(10))
        for j in reversed(range(8)):
            G=P(1,math.factorial(j+2))+zn*G
        dw=sn*(sn*G-1)
    else:dw=sn*(1-sn-zn)
    target=[
      [P(-3,10)-120*m*m*m*h-36*n*n*n*n,360*m*m*h*(115-u),-144*n*n*n*(u+12),120*m*m*m*(115-u)],
      [P(-1,10)*am*(1-am-zm)*(1-m)+P(1,18)*bm*m*zm,-am-bm,0,0],
      [P(-1,100)*dw*(1-n)+P(1,80)*bn*n*(1 if near else zn),0,-an-bn,0],
      [P(-1,20)*ah*(1-h)-P(1,10)*bh*(1-bh)*h,0,0,-ah-bh]]
    # Clear an activation argument only if the physical voltage tube
    # stays sufficiently far from its zero. Test both the signed digit
    # bound and the full sum of absolute values directly.
    for i,row in enumerate(target):
      for j,x in enumerate(row):
        weight=(zm if i==1 and j==0 else zn if i==2 and j==0 and not near else 1)
        y=x-weight*P(z['J'][i][j],10**18)
        nterms=400 if near and i==2 and j==0 else 145
        tol=2*10**7 if i==0 else 125*10**9
        cap=2**((y.d//tol//nterms).bit_length()-1)
        if any(y.v[nterms:]):raise Error(('degree',index,i,j))
        mx=max(map(abs,y.v),default=0)
        l1=sum(map(abs,y.v))
        if mx>=cap:raise Error(('coefficient',index,i,j))
        if l1*tol>y.d:raise Error(('total',index,i,j))
        den = 1
        if isinstance(weight, P):
            # Direct lower bound by reverse triangle inequality.
            den = Rat(abs(weight.v[0])-sum(map(abs,weight.v[1:])),weight.d)
            if den < Rat(1,10):
                raise Error(('division gap',index,i,j))
        physical = Rat(l1,y.d)/den + Rat(1,10**20)
        limit = Rat(1,10**7 if i==0 else 10**10)
        if physical >= limit:
            raise Error(('entry budget',index,i,j))
        yield (Rat(mx,cap),Rat(l1,y.d),index,i,j,physical/limit)


def run(index,tables,data):
    if len(tables)!=len(data) or len(tables)<2:
        raise Error('step count')
    out=[]
    near_steps=[]
    crossed=[]
    for j,(t,z) in enumerate(zip(tables,data,strict=True)):
        check_shape(z, j)
        near = check_box(t, j)
        if near:
            near_steps.append(j)
        if (t['u'][0] - 10*2**220)*(sum(t['u']) - 10*2**220)<=0:
            crossed.append(j)
        out.extend(probe(t,z,j,near))
    if not set(crossed)<=set(near_steps):
        raise Error('unhandled activation singularity')
    print('source',index,'PASS',len(out),'Jacobian residuals on',len(tables),
          'steps,',len(near_steps),'near the removable point')
    print('Reference voltage crosses 10 mV on step(s)',crossed)
    for i in range(4):
        row=[a for a in out if a[3]==i]
        cap=max(row)
        largest=max(row,key=lambda a:a[5])
        print('row',i,'max digit ratio <=',math.ceil(cap[0]*10**6),'/10^6 at step',cap[2],
              'max fraction of Jacobian tolerance <=',math.ceil(largest[5]*10**6),
              '/10^6 at step',largest[2])
    # Exercise every row, including the near-field branch when present.
    near_index=near_steps[0] if near_steps else len(tables)//4
    for idx,i,j in [(0,0,3),(len(tables)//2,1,0),(near_index,2,0),(len(tables)-1,3,3)]:
        h=data[idx]['J'][i][j]
        h[0]*=-1
        try:
            near = check_box(tables[idx],idx)
            list(probe(tables[idx],data[idx],idx,near))
        except Error as exc:
            if exc.args[0] != ('coefficient',idx,i,j):
                raise
        else:
            raise Error(('mutation accepted',idx))
        finally:
            h[0]*=-1
    print('PASS four signed coefficient mutations rejected')
    return len(out)


if __name__=='__main__':
    if len(sys.argv)<4:
        raise SystemExit('usage: python3 -I checkj9.py PATH_TO_CENTERS.PY DATA_DIRECTORY SOURCE ...')
    center=runpy.run_path(sys.argv[1])
    indices=list(map(int,sys.argv[3:]))
    if len(set(indices))!=len(indices) or any(i not in range(26) for i in indices):
        raise Error('expected distinct sources from 0 to 25')
    count=0
    for index in indices:
        tables=list(center['trajectory'](index))
        data=json.loads((Path(sys.argv[2])/f'{index}.json').read_text())
        count+=run(index,tables,data)
    print('PASS',count,'entries in total. Analytic rate error allowance supplied by Lean.')

````

### `num/control9.log`

````text
<!-- R9 num/control9.log 845 5b7bf1b06cc2a5e4eb21b2c6576a7a9adda574f6fd9b775a32aab7726f5a0716 -->
PASS 7 to 8 windows 294 matrix residuals 4704
Largest coefficient sum for F-prime minus JF times 10^36: 33217850235571498449962178
Direct projection bounds in parts per million, rounded up: 12063876 1416652 4201456
Signed projection bounds in parts per million, rounded up: 184863 437284 12240
Clock deviation in femtoseconds, rounded up: 2908
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection
PASS 8 to 9 windows 262 matrix residuals 4192
Largest coefficient sum for F-prime minus JF times 10^36: 33138942599165764147361386
Direct projection bounds in parts per million, rounded up: 322346 551548 108937
Signed projection bounds in parts per million, rounded up: 44225 528083 12261
Clock deviation in femtoseconds, rounded up: 3410
PASS six negative controls for F, evaluation, tube, wrap, voltage and projection

````

### `num/control9.py`

````python
<!-- R9 num/control9.py 11276 c2c1e273fd651d64a46d1c0fbabc46bb4f49f551f29fe785768a50cb298a4104 -->
"""Exact independent check for matrix response and signed endpoint estimates.

Run python3 -I num/control9.py formal 7 8 from the review kit directory.
This parses data from the Lean sources and uses ordinary rational matrix
algebra. No witness generator or packed-polynomial evaluation is used.
The separate Jacobian approximation and ODE comparison arguments must
still be verified. The basis is the rounded and rescaled chart adapted
from Chase Hendrick, hh-dynamics, Apache-2.0, see full/NOTICE.txt.
"""
import ast
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
import re
import sys

S, A, G = 10**18, 10**30, 2**118
I = range(4)
edges = {
    # flight length, source time (10^-24), tilt (10^-12), target center (10^-24)
    7: (294, 18345191915479643520839039, (-719280858, 58762684960, 31933383),
        (85016669032606160372809, 376501942678061160236544, 433465214232640659452326)),
    8: (262, 16342832979398501281422795, (37020919177, -138241316759, 7216807333),
        (85061637502738129839301, 376826501272135473617802, 436027553853521701061062)),
}
basis = [
    [-347111156369647, 172886679146166, 9972341638577220],
    [-1917265814531972, 1251416312917606, 665370341528584],
    [-9808343674726676, 9919882429138840, -331186582024642]
]
B = G//10**11
basis = [[Q((c*w)//10**16, G) for c, w in zip(row, (B//12, B, B//12), strict=True)]
         for row in basis]
v = [Q(5, 10**5), Q(5, 10**7), Q(1, 10**7), Q(1, 10**7)]
unit = [[Q(i == j) for j in I] for i in I]


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def shape(xs, dims):
    if not dims:
        return type(xs) is int
    return (type(xs) is list and (dims[0] is None or len(xs) == dims[0])
            and all(shape(x, dims[1:]) for x in xs))


def parse(folder, index, length):
    rows = {}
    for letter in 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'[:(length+15)//16]:
        path = folder/('RawX'+str(index)+letter+'.lean')
        for line in path.read_text().splitlines():
            if not line.startswith('def '):
                continue
            name, data = line.split(' := ')
            key = name.split()[1]
            require(key not in rows, 'duplicate data')
            data = data.replace('!', '').replace('⟨', '[').replace('⟩', ']')
            require(re.fullmatch(r'[\[\]0-9,\-]+', data), 'non-integer list')
            rows[key] = ast.literal_eval(data)
    require(len(rows) == length*9+1, 'data count')
    for key, item in rows.items():
        tag = key[:2]
        if tag == 'fr':
            dims = [(4, 3), (4, 4), (4,), (4,)]
            ok = len(item) == 4 and all(shape(x, d) for x, d in zip(item, dims))
        elif tag in ('jj', 'ff'):
            ok = shape(item, (4, 4, None))
        elif tag in ('mm', 'cc', 'cp'):
            ok = shape(item, (4, 4))
        else:
            ok = shape(item, (4,))
        require(ok, 'bad shape for '+key)
    return rows


def scale(x, d):
    return [scale(a, d) for a in x] if isinstance(x, list) else Q(x, d)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def cost(a, r):
    return dot([abs(x) for x in a], r)


def mm(a, b):
    return [[dot(x, y) for y in zip(*b, strict=True)] for x in a]


def sub(a, b):
    return [[x-y for x, y in zip(r, t, strict=True)] for r, t in zip(a, b, strict=True)]


def norm(a):
    return sum(map(abs, a))


def frame(data, n):
    x = data['fr'+str(n)]
    return scale(x[0], A), scale(x[1], S), scale(x[2], A), scale(x[3], A)


def evalpoly(p, x):
    return sum(c*x**i for i, c in enumerate(p))


def step(data, n, length, phase):
    def read(s, d):
        return scale(data[s+str(n)], d)
    F, J, M, C, K = [read(s, S) for s in ('ff', 'jj', 'mm', 'cc', 'cp')]
    W, E, L = [read(s, A) for s in ('ww', 'ee', 'ex')]
    V, D, R, r = frame(data, n)
    Y, T, P, p = frame(data, n+1)
    # R and r bound residuals in physical and transformed coordinates.
    # The incoming cube may range over a full signed unit in each column.
    w = [norm(V[i])+R[i] for i in I]
    require(min(w+W+R+r) >= 0 and min(E) > 0 and max(W) <= Q(1, 100), 'width domain')
    u, m, a, h = W
    nonlin = [6000*m*m+3500*m*h+14*m*u+3*h*u+1700*a*a+21*a*u,
              Q(8, 100)*u*u+u*m/2,
              Q(6, 1000)*u*u+Q(2, 100)*u*a+Q(1, 10**12)*u,
              Q(1, 100)*u*u+u*h/10]
    worst = 0
    for i in I:
        for j in I:
            f = F[i][j]
            require((f[0] if f else 0) == unit[i][j], 'F(0)')
            # Normalized phase is 16 times elapsed time on this slab.
            diff = [16*k*c for k, c in enumerate(f) if k]
            for k in I:
                for s, b in enumerate(J[i][k]):
                    for t, c in enumerate(F[k][j]):
                        if len(diff) <= s+t:
                            diff.extend([0]*(s+t+1-len(diff)))
                        diff[s+t] -= b*c
            require(norm(diff) <= Q(5, 10**9), 'matrix ODE')
            worst = max(worst, norm(diff))
            if n+1 == length:
                require(abs(evalpoly(f, phase)-M[i][j]) <= Q(1, 10**12), 'end tick')
            else:
                require(sum(f) == M[i][j], 'end sum')
        require(E[i]+(sum(w)/10**12 if n+1 == length else 0) <= L[i], 'end charge')
        rem = Q(1, 10**29)+nonlin[i]+sum(W)/10**(7 if i == 0 else 10)+5*sum(w)/10**9
        require(dot(list(map(norm, F[i])), w)+E[i] < W[i], 'trial tube')
        require(dot(list(map(norm, J[i])), E)+rem < 16*E[i], 'error tube')
        rate = dot(list(map(norm, J[i])), W)+rem
        if i == 0:
            require(W[0] <= Q(1, 10**5) and rate <= Q(1, 8), 'slab')
        if n+1 == length:
            require(rate <= v[i], 'velocity')
    # Transfer in both coordinate systems. Account for a possible
    # imperfect basis change and imperfect prediction using signed products.
    for H, O, b in [(unit, K, P), (T, C, p)]:
        loss = sub(mm(H, M), mm(O, D))
        shift = mm(H, sub(mm(M, V), Y))
        for i in I:
            require(cost(O[i], r)+cost(loss[i], R)+cost(H[i], L)+norm(shift[i]) <= b[i],
                    'signed propagation')
    return worst


def inverse(a):
    z = [r+s for r, s in zip(a, unit, strict=True)]
    for i in I:
        j = next(j for j in range(i, 4) if z[j][i])
        z[i], z[j] = z[j], z[i]
        z[i] = [x/z[i][i] for x in z[i]]
        for j in I:
            if i != j:
                z[j] = [x-z[j][i]*y for x, y in zip(z[j], z[i], strict=True)]
    return [r[4:] for r in z]


def terminal(folder, index, length, phase, coords):
    # Bound actual trial speeds over the clock band via a bound on
    # acceleration, independently of the formal Horner interval.
    letter = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'[(length-1)//16]
    trial = (folder/('SetX'+str(index)+letter+'.lean')).read_text()
    packet = trial.split('def p'+str(length-1)+' : Packet :=')[1].splitlines()[0]
    p = [ast.literal_eval(a) for a in re.findall(r'\[[0-9,\-]+\]', packet)[:4]]
    require(shape(p, (4, None)), 'terminal data')
    source = (folder/'Speed9.lean').read_text()
    vel = re.search(r'def S'+str(index)+r'\.speedN : HH8\.IV := !(\[[0-9,\-]+\])', source)
    speed = scale(ast.literal_eval(vel.group(1)), 10**10)
    center = [Q(9, 2)]+[Q(a*G//10**24, G) for a in coords]
    eta = Q(500*B, G)
    require(Q(49, 10**10) < eta <= Q(5, 10**9), 'time margin')
    require(0 < phase-16*eta and phase+16*eta < 1, 'terminal interval')
    for i, x in enumerate(scale(p, 2**220)):
        require(abs(evalpoly(x, phase)-center[i])+Q(1, 2**220) <= Q(1, 10**16), 'trial end')
        vel = [16*k*c for k, c in enumerate(x) if k]
        acc = [16*k*c for k, c in enumerate(vel) if k]
        require(abs(evalpoly(vel, phase)-speed[i])+norm(acc)*eta <= v[i], 'trial speed')
        if i == 0:
            require(vel[0]-norm(vel[1:]) >= Q(9, 8), 'rising')
    return speed


def ends(data, length, tilt, speed):
    start = [[Q(0)]*3]+mm(basis, [tilt, [0, 1, 0], [0, 0, 1]])
    V, D, R, r = frame(data, 0)
    for i, d in enumerate(sub(start, V)):
        require(norm(d) <= Q(3, A) <= R[i] and norm(D[i])*Q(3, A) <= r[i], 'launch')
    V, D, R, r = frame(data, length)
    require(norm(V[0])+R[0]+Q(1, 10**16) <= Q(49, 10**10), 'voltage at nominal time')
    # Verify the three projected rows by ordinary rational elimination on
    # the gate basis extended by a fourth column for the common hit time.
    P = [x+[s] for x, s in zip([[Q(0)]*3]+basis, speed, strict=True)]
    H = inverse(P)
    require(mm(H, P) == unit, 'terminal inverse')
    budgets = [Q(1, 10**16)+2*v[i]*Q(5, 10**9) for i in I]
    limits = [Q(1, 2), Q(1), Q(1)]
    bounds, direct = [], []
    for i, row in enumerate(mm(H, V)[:3]):
        if i == 0:
            row[0] -= Q(3, 2)
        d = [H[i][k]-10**12*D[i][k] for k in I]
        common = norm(row)+cost(H[i], budgets)
        required = common+cost(d, R)+10**12*r[i]
        require(required < limits[i], 'projection')
        bounds.append(required)
        direct.append(common+cost(H[i], R))
    clock = (norm(V[0])+R[0]+budgets[0])/speed[0]
    require(0 < clock < Q(500*B, G), 'clock')
    return bounds, direct, clock


def negatives(data, length, phase, tilt, speed):
    tests = [
        (0, data['ff0'][0][0], 1, 10**15, 'matrix ODE'),
        (length-1, data['mm'+str(length-1)][0], 0, 10**9, 'end tick'),
        (length-1, data['ww'+str(length-1)], 0, -1, 'trial tube'),
        (144, data['fr145'][0][0], 0, 10**21, 'signed propagation'),
        (None, data['fr'+str(length)][0][0], 0, 2*10**22, 'voltage at nominal time'),
        (None, data['fr'+str(length)][3], 0, 10**18, 'projection'),
    ]
    for n, row, i, delta, reason in tests:
        old = row[i]
        row[i] += delta
        try:
            if n is None:
                ends(data, length, tilt, speed)
            else:
                step(data, n, length, phase)
        except ArithmeticError as exc:
            require(str(exc) == reason, 'unexpected failure in '+reason)
        else:
            raise ArithmeticError('altered witness accepted in '+reason)
        finally:
            row[i] = old
    print('PASS six negative controls for F, evaluation, tube, wrap, voltage and projection')


def audit(folder, index):
    length, time, coefficients, coords = edges[index]
    phase = Q(16*(time*G//10**24), G)-(length-1)
    tilt = scale(list(coefficients), 10**12)
    speed = terminal(folder, index, length, phase, coords)
    data = parse(folder, index, length)
    errors = [step(data, i, length, phase) for i in range(length)]
    signed, direct, clock = ends(data, length, tilt, speed)
    print('PASS', index, 'to', index+1, 'windows', length, 'matrix residuals', 16*length)
    print('Largest coefficient sum for F-prime minus JF times 10^36:', max(errors)*S**2)
    for basis_name, values in [('Direct', direct), ('Signed', signed)]:
        print(basis_name, 'projection bounds in parts per million, rounded up:',
              *[ceil(x*10**6) for x in values])
    print('Clock deviation in femtoseconds, rounded up:', ceil(clock*10**12))
    negatives(data, length, phase, tilt, speed)


if __name__ == '__main__':
    require(len(sys.argv) >= 3, __doc__)
    for item in sys.argv[2:]:
        audit(Path(sys.argv[1]), int(item))

````

### `num/gen9.py`

````python
<!-- R9 num/gen9.py 11106 375309031417eb534043e6ed67e13894fde89f6e9810ebb5d3457cefb9097435 -->
"""Generate rational strip trial data for the Lean checks.
All proposals use exact arithmetic on the central trajectory windows.
The gate chart is adapted from Chase Hendrick, hh-dynamics, Apache-2.0,
using the rounded and rescaled basis of Round 7. See full/NOTICE.txt.
Use --write to generate new files, or --check to verify existing files.
The matrices are untrusted inputs to the Lean proof.
"""
from math import isqrt, factorial
from fractions import Fraction as Rat
import json, sys, runpy
from pathlib import Path
HERE=Path(__file__).resolve().parent
wrapcost=runpy.run_path(str(HERE/'wrap8.py'))['wrapcost']

# Denominators for the matrix coefficients, the state deviations
# and temporary proposal arithmetic. K truncates only the proposal.
S=10**18
A=10**30
G=10**45
K=24
I=range(4)
Q=range(3)
HS=2**118
B=HS//10**11
E3=[[-347111156369647,172886679146166,9972341638577220],[-1917265814531972,1251416312917606,665370341528584],[-9808343674726676,9919882429138840,-331186582024642]]
chart=[[0,0,0]]+[[q*r//10**16 for q,r in zip(row,[B//12,B,B//12])] for row in E3]
tilts=[[45351540899, -22, 1], [45351540891, 9, 0], [45351540575, 494, 0], [45351530118, 16364, 26], [45351184244, 541250, 878], [45339744954, 17901834, 29071], [44962011142, 592069237, 961967], [-719280858, 58762684960, 31933383], [37020919177, -138241316759, 7216807333], [41987095352, -43825190561, 2330558251], [44338617113, -12752258913, 680458793], [45059656225, -3643318795, 194583433], [45268349530, -1035949218, 55342313], [45327901545, -294175913, 15716545], [45344829323, -83505364, 4461420], [45349635838, -23701505, 1266301], [45351000191, -6727047, 359407], [45351387436, -1909279, 102007], [45351497345, -541892, 28951], [45351528539, -153800, 8217], [45351537393, -43651, 2332], [45351539906, -12389, 661], [45351540619, -3516, 187], [45351540821, -997, 53], [45351540879, -283, 15], [45351540895, -80, 4]]
def rd(x,y):
    return (2*x+y)//(2*y)
def ceil(x,y):
    return -(-x//y)
def mat(f):
    return [[f(i,j) for j in I] for i in I]
def dot(x,y,i,j):
    return sum(x[i][k]*y[k][j] for k in range(len(y)))
def vec(x,v,i):
    return sum(x[i][k]*v[k] for k in I)
def norm(p):return sum(map(abs,p))
def c(n):return [n*G]+[0]*K
def scale(x,a,b=1):return [rd(v*a,b) for v in x]
def add(*args):return [sum(q) for q in zip(*args)]
def prod(x,y):return [rd(sum(a*b for a,b in zip(x[:k+1],y[k::-1])),G) for k in range(K+1)]
def mul(*terms):
    a,*other=terms
    for t in other:a=prod(a,t)
    return a
def negate(x):return [-v for v in x]
def sub(x,y):return add(x,negate(y))

def deriv(z,a):
    # -psi'(z) = psi(z)^2 int_0^1 s*exp(sz)ds.
    p=c(0)
    for k in range(45,-1,-1):
        p=prod(p,z)
        p[0]+=rd(G,(k+2)*factorial(k))
    return mul(a,a,p)
def jac(t):
    u,m,n,h,am,bm,an,bn,ah,bh=[scale(t[k][:K+1],G,2**220) for k in 'u m n h am bm an bn ah bh'.split()]
    m2=mul(m,m);m3=mul(m,m2);n3=mul(n,n,n)
    U=sub(c(115),u)
    one=c(1)
    j=mat(lambda i,k:c(0))
    j[0]=[negate(add(scale(one,3,10),scale(mul(m3,h),120),scale(mul(n3,n),36))),
          scale(mul(m2,h,U),360),scale(mul(n3,add(u,c(12))),-144),scale(mul(m3,U),120)]
    j[1][0]=add(scale(mul(deriv(scale(sub(c(25),u),1,10),am),sub(one,m)),1,10),scale(mul(bm,m),1,18))
    j[2][0]=add(scale(mul(deriv(scale(sub(c(10),u),1,10),scale(an,10)),sub(one,n)),1,100),scale(mul(bn,n),1,80))
    j[3][0]=negate(add(scale(mul(ah,sub(one,h)),1,20),scale(mul(bh,sub(one,bh),h),1,10)))
    j[1][1]=negate(add(am,bm))
    j[2][2]=negate(add(an,bn))
    j[3][3]=negate(add(ah,bh))
    return j

def trim(x):
    while x and x[-1]==0:x.pop()
    return x
def reducej(j,limit):
    def calc(i,k):
        z=j[i][k]
        for n in range(16):
            if norm(z[n+1:])<=limit[i][k]*(G//S)//8000: break
        else:raise ValueError(('J degree',i,k,norm(z[16:])/G))
        return trim(scale(z[:n+1],S,G))
    return mat(calc)
def solve(J,lim):
    # Coefficients in normalized time. Generate by triangular integration
    # and trim each column only if all four differential residuals fit.
    jt=mat(lambda i,k:J[i][k]+[0]*16)
    f=mat(lambda i,k:[G*int(i==k)])
    for n in range(16):
        for i in I:
            for k in I:
                a=sum(sum(p*q for p,q in zip(jt[i][l],f[l][k][n::-1])) for l in I)
                f[i][k].append(rd(a,16*S*(n+1)))
    F=mat(lambda i,k:scale(f[i][k],S,G))
    # test variable truncation degree per column
    for k in I:
        for n in range(4,16):
            ok=True
            for i in I:
                d=[0]*(n+16)
                for m in range(n): d[m]=16*(m+1)*F[i][k][m+1]*S
                for l in I:
                    for m,v in enumerate(J[i][l]):
                        for b,w in enumerate(F[l][k][:n+1]):
                            d[m+b]-=v*w
                if norm(d)>lim[i][k]*S//150:
                    ok=False;break
            if ok:break
        else:raise ValueError(('F degree',k,i,norm(d)/S**2))
        for i in I:F[i][k]=trim(F[i][k][:n+1])
    return F
def qr(b):
    # Approximate orthogonalization controls wrapping. The final checks
    # recompute the matrix defects without assuming exact orthogonality.
    cols=[]
    for j in I:
        v=[b[k][j] for k in I]
        for h in cols:
            dotp=sum(y*z for y,z in zip(v,h))
            v=[y-rd(dotp*z,G*G) for y,z in zip(v,h)]
        length=isqrt(sum(y*y for y in v))
        cols.append(scale(v,G,length))
    return mat(lambda i,k:cols[k][i])
weights=[100*G,G,G//5,G//4]
def frame0(tilt):
    V=[[rd(dot(chart,tilt,i,j)*10**18,HS) for j in Q] for i in I]
    return dict(V=V,D=mat(lambda i,k:int(i==k)*rd(S*G,weights[i])),R=[3]*4,r=[20]*4)
def propagate(frame,U,M,e,terminal=None):
    # Dnext projects a physical error into the new frame. C and Cp
    # express the projected and unprojected action on the old frame.
    V=frame['V']
    Vnext=[[rd(dot(M,V,i,j),S) for j in Q] for i in I]
    WU=mat(lambda i,j:rd(U[i][j]*weights[i],G))
    MWU=mat(lambda i,j:rd(dot(M,WU,i,j),S))
    Unext=qr(mat(lambda i,j:rd(MWU[i][j]*G,weights[i])))
    Dnext=mat(lambda i,j:rd(Unext[j][i]*S,weights[j]))
    if terminal is not None: Dnext=terminal
    Cp=mat(lambda i,j:rd(MWU[i][j]*S,G))
    C=mat(lambda i,j:rd(dot(Dnext,Cp,i,j),S))
    R,r=wrapcost(**frame,M=M,C=C,Cp=Cp,e=e,Vnext=Vnext,Dnext=Dnext)
    return dict(V=Vnext,D=Dnext,R=R,r=r),Unext,C,Cp
Jmax=mat(lambda i,k:10**11 if i==0 else 10**8)
Fmax=mat(lambda i,k:5*10**9)
def nonlinear(w):
    u,m,n,h=w
    return [6000*m*m+3500*m*h+14*m*u+3*h*u+1700*n*n+21*n*u,
            ceil(8*u*u+50*u*m,100),
            ceil(6*u*u+20*u*n,1000)+u*10**18,
            ceil(u*u+10*u*h,100)]
def tube(frame,J,F,last):
    # E is the all-times defect in the matrix response to the incoming
    # deviation. W bounds the full deviation from the reference curve.
    w0=[norm(row)+R for row,R in zip(frame['V'],frame['R'])]
    Fj=mat(lambda i,k:norm(F[i][k]))
    Jj=mat(lambda i,k:norm(J[i][k]))
    W=[ceil(vec(Fj,w0,i),S)+1 for i in I]
    E=[0]*4
    for _ in range(200):
        rem=nonlinear(W)
        E1=[( (vec(Jj,E,i)+vec(Jmax,W,i)+vec(Fmax,w0,i))*(A//S)+rem[i]+10*A )//(16*A)+1 for i in I]
        W1=[vec(Fj,w0,i)//S+1+E1[i] for i in I]
        if E1==E and W1==W: break
        W,E=W1,E1
    else:raise ValueError('tube')
    speed=[(vec(Jj,W,i)+vec(Jmax,W,i)+vec(Fmax,w0,i))*(A//S)+rem[i]+10*A for i in I]
    if last:
        if not all(v<t*(A*A//10**7) for v,t in zip(speed,[500,5,1,1])): raise ValueError("final speed")
    elif speed[0] >= A*A//8: raise ValueError("speed")
    return W,E,[z+(ceil(sum(w0),10**12) if last else 0) for z in E]
def final(p,st):
    y=0
    for q in reversed(p):y=q+rd(y*st,HS)
    return y
def inverse(a):
    z=[row+[Rat(i==j) for j in I] for i,row in enumerate(a)]
    for i in I:
        j=next(j for j in range(i,4) if z[j][i])
        z[i],z[j]=z[j],z[i]
        z[i]=[x/z[i][i] for x in z[i]]
        for j in I:
            if i!=j:
                z[j]=[x-z[j][i]*y for x,y in zip(z[j],z[i],strict=True)]
    return [z[i][4:] for i in I]

def horner(p,a,b,d):
    lo=hi=0
    for x in reversed(p):
        lo=x+Rat(lo*(a if lo>=0 else b),d)
        hi=x+Rat(hi*(b if hi>=0 else a),d)
    return lo,hi

def finish(t,tick,target):
    # The fourth column encodes a shift by one allowed clock radius.
    # Inverting this extension removes the common leading clock error.
    eta=Rat(500*B,HS)
    ref=2**220
    vel=[[16*(n+1)*x for n,x in enumerate(t[k][1:])] for k in 'umnh']
    speed=[round(horner(v,tick,tick,HS)[0]*10**10/ref) for v in vel]
    point=tick*10**18//HS
    a=(tick-16*500*B)*10**11//HS
    b=ceil((tick+16*500*B)*10**11,HS)
    if not 0<a<b<10**11: raise ArithmeticError('time window')
    origin=[9*HS//2]+[x*HS//10**24 for x in target[:3]]
    for i,k in enumerate('umnh'):
        x=horner(t[k],point,point+1,10**18)
        if any(abs(y-Rat(z*ref,HS))+1>Rat(ref,10**16) for y,z in zip(x,[origin[i]]*2)):
            raise ArithmeticError(('nominal center',i))
        u=horner(vel[i],a,b,10**11)
        if any(abs(y*10**10-speed[i]*ref)>[500000,5000,1000,1000][i]*ref for y in u):
            raise ArithmeticError(('velocity',i))
    if vel[0][0]-norm(vel[0][1:])<9*ref//8: raise ArithmeticError('rise')
    H=inverse([[Rat(c,HS) for c in chart[i]]+[Rat(speed[i],10**10)*eta] for i in I])
    D=mat(lambda i,j:round(H[i][j]*10**6))
    return dict(tick=tick,phase=point,lo=a,hi=b,speedN=speed), D

def generate(tables,index,tr):
    tick=16*(tr[index][3]*HS//10**24)-(len(tables)-1)*HS
    info,D=finish(tables[-1],tick,tr[(index+1)%26])
    U=mat(lambda i,k:int(i==k)*G)
    frame=frame0([tilts[index],[0,10**12,0],[0,0,10**12]])
    result=[]
    for n,t in enumerate(tables):
        last=n==len(tables)-1
        J=reducej(jac(t),Jmax)
        F=solve(J,Fmax)
        M=mat(lambda i,j:final(F[i][j],tick) if last else sum(F[i][j]))
        W,E,e=tube(frame,J,F,last)
        nxt,U,C,Cp=propagate(frame,U,M,e,D if last else None)
        result.append(dict(frame=frame,J=J,F=F,M=M,C=C,Cp=Cp,W=W,E=E,e=e,next=nxt))
        frame=nxt
    info.update(size=len(tables),frame=frame)
    return result,info

def produce(centers,index):
    source=runpy.run_path(str(centers))
    tables=list(source['trajectory'](index))
    return generate(tables,index,source['tr'])

if __name__=='__main__':
    if len(sys.argv)<5 or sys.argv[1] not in ('--check','--write'):
        raise SystemExit('usage: python3 -I gen9.py (--check|--write) PATH_TO_CENTERS.PY OUTPUT_DIRECTORY INDEX ...')
    for arg in sys.argv[4:]:
        i=int(arg)
        if i not in range(26): raise ValueError('index')
        data,info=produce(sys.argv[2],i)
        for name,obj in [(str(i)+'.json',data),(str(i)+'end.json',info)]:
            body=json.dumps(obj,separators=(',',':')).encode('ascii')
            p=Path(sys.argv[3])/name
            if sys.argv[1]=='--check':
                if p.read_bytes()!=body:raise ValueError('regeneration mismatch in '+name)
            else:
                with p.open('xb') as f:
                    f.write(body)
        print('PASS',i,'windows',len(data),flush=True)

````

### `num/plan9.log`

````text
<!-- R9 num/plan9.log 2696 b5d6b56ecc398ce95b12c8fc6d1c1911794db330aeb13949c6252fbe63d5d8a9 -->
0 to 1 windows 254 signed_ppm [42522, 287235, 12197] direct_ppm [153238, 296815, 51005] time_fs 1735 flags []
0 to 0 by translation, shift_ppm [23694, 47304, 1] signed_ppm [66215, 334539, 12197]
25 to 0 windows 254 signed_ppm [42522, 287235, 12197] direct_ppm [153238, 296815, 51005] time_fs 1735 flags []
6 to 7 windows 254 signed_ppm [42556, 292670, 12199] direct_ppm [156522, 302524, 52127] time_fs 1769 flags []
10 to 11 windows 255 signed_ppm [42640, 297491, 12202] direct_ppm [160969, 307713, 53647] time_fs 1808 flags []
1 to 2 windows 254 signed_ppm [42522, 287235, 12197] direct_ppm [153238, 296815, 51005] time_fs 1735 flags []
2 to 3 windows 254 signed_ppm [42522, 287235, 12197] direct_ppm [153238, 296815, 51005] time_fs 1735 flags []
3 to 4 windows 254 signed_ppm [42521, 287235, 12197] direct_ppm [153237, 296816, 51005] time_fs 1735 flags []
4 to 5 windows 254 signed_ppm [42522, 287240, 12197] direct_ppm [153241, 296821, 51006] time_fs 1735 flags []
5 to 6 windows 254 signed_ppm [42522, 287394, 12197] direct_ppm [153333, 296983, 51038] time_fs 1736 flags []
11 to 12 windows 254 signed_ppm [42545, 290058, 12198] direct_ppm [155332, 299814, 51721] time_fs 1755 flags []
12 to 13 windows 254 signed_ppm [42527, 288030, 12197] direct_ppm [153826, 297660, 51207] time_fs 1740 flags []
13 to 14 windows 254 signed_ppm [42523, 287460, 12197] direct_ppm [153404, 297054, 51062] time_fs 1736 flags []
14 to 15 windows 254 signed_ppm [42523, 287299, 12197] direct_ppm [153285, 296883, 51021] time_fs 1735 flags []
15 to 16 windows 254 signed_ppm [42522, 287253, 12197] direct_ppm [153251, 296835, 51010] time_fs 1735 flags []
16 to 17 windows 254 signed_ppm [42521, 287240, 12197] direct_ppm [153240, 296821, 51007] time_fs 1735 flags []
17 to 18 windows 254 signed_ppm [42522, 287237, 12197] direct_ppm [153239, 296817, 51006] time_fs 1735 flags []
18 to 19 windows 254 signed_ppm [42522, 287236, 12197] direct_ppm [153238, 296816, 51005] time_fs 1735 flags []
19 to 20 windows 254 signed_ppm [42521, 287235, 12197] direct_ppm [153237, 296816, 51005] time_fs 1735 flags []
20 to 21 windows 254 signed_ppm [42522, 287235, 12197] direct_ppm [153237, 296816, 51005] time_fs 1735 flags []
21 to 22 windows 254 signed_ppm [42522, 287235, 12197] direct_ppm [153238, 296815, 51005] time_fs 1735 flags []
22 to 23 windows 254 signed_ppm [42522, 287235, 12197] direct_ppm [153238, 296815, 51005] time_fs 1735 flags []
23 to 24 windows 254 signed_ppm [42522, 287235, 12197] direct_ppm [153238, 296815, 51005] time_fs 1735 flags []
24 to 25 windows 254 signed_ppm [42522, 287235, 12197] direct_ppm [153238, 296815, 51005] time_fs 1735 flags []
Exploratory only, sources 23 windows 5843 flags 0

````

### `num/plan9.py`

````python
<!-- R9 num/plan9.py 6351 b5c172371b1e33f4ce278e5257bc2fe2086dd935277c96023e97bea4cddd1169 -->
"""Exploratory test of extending the Round 9 witnesses to other sources.

Use Python 3.12 and the standard library. Arguments are the path to
numeric/centers.py, the path to scalar9.py, an output directory for gen9.py
containing the source JSON files, and one or more source indices.

This is a planning test. It shares code with the proposal generator and
arithmetic audits. It does not establish any new Lean covering relations.
The Jacobian and field estimates still need the analytic error proofs.
"""
from fractions import Fraction as Q
from math import ceil
import json
from pathlib import Path
import runpy
import sys

here = Path(__file__).resolve().parent
gen = runpy.run_path(str(here/'gen9.py'))
jac = runpy.run_path(str(here/'checkj9.py'))
ctrl = runpy.run_path(str(here/'control9.py'))
I = range(4)
A, S, G = 10**30, 10**18, 2**118
norm, require = ctrl['norm'], ctrl['require']


def matrix(J, F, M, tick):
    # Ordinary integer convolution, including the limit imposed on
    # coefficient counts and signed digits by the packed F check.
    bound = 2**((5*10**27//26).bit_length()-1)
    for i in I:
        for j in I:
            f = F[i][j]
            require((f[0] if f else 0) == S*(i == j), 'F identity')
            d = [0]*40
            for k, v in enumerate(f[1:]):
                d[k] = 16*(k+1)*v*S
            for k in I:
                for a, x in enumerate(J[i][k]):
                    for b, y in enumerate(F[k][j]):
                        d[a+b] -= x*y
            require(not any(d[26:]) and max(map(abs, d)) < bound, 'F coefficient')
            if tick is None:
                require(sum(f) == M[i][j], 'M')
            else:
                x = gen['horner'](f, tick, tick, G)[0]
                require(abs(x-M[i][j]) <= 10**6, 'M phase')


def transfer(row, last, tick):
    J, F, M, C, Cp, W, E, e = [row[k] for k in ('J','F','M','C','Cp','W','E','e')]
    matrix(J, F, M, tick if last else None)
    a, b = row['frame'], row['next']
    w = [norm(a['V'][i]) + a['R'][i] for i in I]
    require(min(w+W) >= 0 and min(E) > 0 and W[0]*10**5 <= A and max(W)*100 <= A,
            'range')
    u, m, n, h = W
    rem = [1000*(6000*m*m+3500*m*h+14*m*u+3*h*u+1700*n*n+21*n*u),
           80*u*u+500*u*m, 6*u*u+20*u*n+10**21*u, 10*u*u+100*u*h]
    for i in I:
        def mag(T, z):
            return sum(norm(T[i][j])*z[j] for j in I)
        cost = 10**34 + rem[i] + 10**15*((10**11 if i==0 else 10**8)*sum(W)+5*10**9*sum(w))
        require(mag(F,w)+S*E[i] < S*W[i], 'width')
        require(10**15*mag(J,E)+cost < 16*10**33*E[i], 'tube')
        r = 10**15*mag(J,W)+cost
        require(i!=0 or 8*r <= 10**63, 'coarse speed')
        if last:
            require(r <= [5*10**58,5*10**56,10**56,10**56][i], 'terminal speed')
        require(10**12*(e[i]-E[i]) >= (sum(w) if last else 0), 'endpoint rounding')
    R, p = gen['wrapcost'](**a,M=M,C=C,Cp=Cp,e=e,Vnext=b['V'],Dnext=b['D'])
    require(all(R[i]<=b['R'][i] and p[i]<=b['r'][i] for i in I), 'wrap')


def one(source, packet, directory, i):
    tables = list(source['trajectory'](i))
    rows = json.loads((directory/f'{i}.json').read_text())
    meta = json.loads((directory/f'{i}end.json').read_text())
    length = len(tables)
    require(length==len(rows)==meta['size'], 'count')
    tr = source['tr']
    tick = 16*(tr[i][3]*G//10**24)-(length-1)*G
    end, _ = gen['finish'](tables[-1], tick, tr[(i+1)%26])
    require(all(end[k]==meta[k] for k in end), 'terminal inputs')
    start = [9*G//2]+[x*G//10**24 for x in tr[i][:3]]
    prior = [x*(2**220//G) for x in start]
    failures = []
    for k,(t,row) in enumerate(zip(tables,rows,strict=True)):
        require([t[key][0] for key in 'umnh']==prior, 'link')
        prior = [sum(t[key]) for key in 'umnh']
        if k:
            require(row['frame']==rows[k-1]['next'], 'frame link')
        last = k+1==length
        try:
            packet(t, 10**38, k, last)
        except ArithmeticError as exc:
            failures.append(('scalar', k, str(exc)))
        try:
            near = jac['check_box'](t,k)
            list(jac['probe'](t,row,k,near))
        except ArithmeticError as exc:
            failures.append(('jacobian', k, str(exc)))
        transfer(row, last, tick)
    def key(frame):
        return [frame[s] for s in ('V','D','R','r')]
    tilt = [Q(c,10**12) for c in gen['tilts'][i]]
    speed = [Q(c,10**10) for c in end['speedN']]
    data = {'fr0':key(rows[0]['frame']), 'fr'+str(length):key(rows[-1]['next'])}
    signed, direct, clock = ctrl['ends'](data,length,tilt,speed)
    def ppm(z):
        return [ceil(x*10**6) for x in z]
    print(i,'to',(i+1)%26,'windows',length,'signed_ppm',ppm(signed),
          'direct_ppm',ppm(direct),'time_fs',ceil(clock*10**12),
          'flags',failures,flush=True)
    if i==0:
        # This candidate needs a chart translation, since its endpoint
        # was tested against the center of 1 and not that of 0.
        offset = [Q(0)] + [Q(a*G//10**24-b*G//10**24, G)
                            for a,b in zip(tr[1][:3],tr[0][:3],strict=True)]
        chart = [[Q(c,G) for c in gen['chart'][k]] + [speed[k]] for k in I]
        H = ctrl['inverse'](chart)
        change = [abs(ctrl['dot'](h,offset)) for h in H[:3]]
        total = [x+y for x,y in zip(signed,change,strict=True)]
        require(all(x<y for x,y in zip(total,[Q(1,2),1,1],strict=True)), 'self')
        print('0 to 0 by translation, shift_ppm',ppm(change),'signed_ppm',ppm(total),flush=True)
    return length, len(failures)


def main():
    if len(sys.argv)<5:
        raise SystemExit(__doc__)
    source = runpy.run_path(sys.argv[1])
    deps = {k:source[k] for k in 'names S norm velocity prime residuals'.split()}
    packet = runpy.run_path(sys.argv[2], init_globals=deps)['packet']
    directory = Path(sys.argv[3])
    indices = list(map(int,sys.argv[4:]))
    require(len(set(indices))==len(indices) and all(i in range(26) for i in indices), 'indices')
    flagged = count = 0
    for i in indices:
        try:
            n,f = one(source,packet,directory,i)
            flagged += f
            count += n
        except ArithmeticError as e:
            print('FLAG',i,str(e),flush=True)
            flagged += 1
    print('Exploratory only, sources',len(indices),'windows',count,'flags',flagged)


if __name__ == '__main__':
    main()

````

### `num/scalar9.log`

````text
<!-- R9 num/scalar9.log 272 d3034e72b8197fcbff9926902d89cb2020b29f6c1e6e55b8c57fcd0efca34632 -->
PASS 7 windows 294 scalar residuals 4704 crossings 78 176
Worst residual fraction in parts per million rounded up: 774130 ebh window 184
PASS 8 windows 262 scalar residuals 4192 crossings 77 148
Worst residual fraction in parts per million rounded up: 2975 ebh window 160

````

### `num/scalar9.py`

````python
<!-- R9 num/scalar9.py 3558 f090c139aaca07e914506c75c07bf64fea0ecdf2622bfbd7678a0e7d92057485 -->
"""Read both sets of Lean packets, recheck scalar bounds with direct convolutions.
Usage: python3 -I scalar9.py /path/to/formal /path/to/numeric/centers.py
The checker shares the polynomial operations of the earlier centers calculation.
It does not use the packed polynomial implementation or the Jacobian checker.
"""
import re, runpy, sys
from math import factorial
from pathlib import Path
from fractions import Fraction

def check(ok, message):
    if not ok:
        raise ArithmeticError(message)

def init_exp(a, b, y):
    check(0 < b and abs(a) <= b, 'argument')
    z, p = 1, 1
    for i in range(1,49):
        p *= a
        z = z * (i*b) + p
    w = 2*b**48
    d4 = (b**48*factorial(48))**4
    q = 10**58
    check(w <= z and (y*q-S)*d4 <= (z-w)**4*S*q and
          (z+w)**4*S*q <= (y*q+S)*d4, 'exponential initial condition')

def packet(t, D, j, last):
    check(10**36 <= D <= 10**55, 'scale')
    u=t['u']
    check(norm(velocity(u)) <= 75*S and norm(u) <= 16*S and
          all(norm(t[k]) <= S for k in ('m','n','h','am','bh','an')), 'mass')
    du=prime(u)
    h=u[0]
    end=sum(u)
    r=S//10**4
    delta=norm(u[1:])+r
    rising=9*S <= 128*(du[0]-norm(du[1:]))
    if last:
        check(rising, 'final ascent')
    else:
        check(2*h != 9*S or j==0,'noninitial axis')
        check(9*S < 2*(h-delta) or 2*(h+delta)<9*S or
              128*(du[0]+norm(du[1:])) < -S or
              (rising and (2*h==9*S or 9*S<=2*(h-r) or 2*(end+r)<9*S)), 'side')
    hi=h+max(0,u[1])+norm(u[2:])
    lo=h+min(0,u[1])-norm(u[2:])
    near=max(500*(10*S-hi),500*(lo-10*S)) < S
    if near:
        check((h-10*S)*(end-10*S)<=0 and
              32*(abs(u[1])-norm(du[1:]))>=S and
              norm(velocity(t['an']))<=S,'crossing')
    for name,k,d in zip(names[10:],(25,0,10,0,0,30),(10,18,10,80,20,10),strict=True):
        init_exp(k*S-h, 4*d*S, t[name][0])
    scores=[]
    for key,(z,d) in residuals(t).items():
        if key=='an' and near:
            z=velocity(z)
        if key=='bn':
            d//=8
        if key=='ah':
            d//=100
        check(norm(z)*D<=d,'residual '+key)
        scores.append((Fraction(norm(z)*D,d),key,j))
    return near,max(scores)

def check_flight(folder, idx, size):
    steps=[]
    prev=None
    crossings=[]
    for file in sorted(folder.glob(f'SetX{idx}*.lean')):
        for s in file.read_text().splitlines():
            if not s.startswith('def p'):
                continue
            n=int(s.split()[1][1:])
            check(n==len(steps),'order')
            values=[list(map(int,v.split(','))) for v in re.findall(r'\[([0-9,-]+)\]',s)]
            t=dict(zip(names,values,strict=True))
            D=10**int(re.search(r'10\^(\d+)⟩$',s)[1])
            if prev is not None:
                check(all(sum(prev[k])==t[k][0] for k in names[:4]),'link')
            near,score=packet(t,D,n,n+1==size)
            steps.append(score)
            if near:
                crossings.append(n)
            prev=t
    check(len(steps)==size,'number of windows')
    peak,key,j=max(steps)
    print('PASS',idx,'windows',size,'scalar residuals',size*16,'crossings',*crossings)
    print('Worst residual fraction in parts per million rounded up:',-(-peak*10**6//1),key,'window',j)

if __name__=='__main__':
    if len(sys.argv)!=3:
        raise SystemExit(__doc__)
    c=runpy.run_path(sys.argv[2])
    names,S,norm,velocity,prime,residuals=(c[k] for k in 'names S norm velocity prime residuals'.split())
    for i,n in [(7,294),(8,262)]:
        check_flight(Path(sys.argv[1]),i,n)

````

### `num/sweep9.log`

````text
<!-- R9 num/sweep9.log 3119 30e66239bc685c99b2537bb648cdb2c6a440284c61de6ecb9dd8dece79bbde21 -->
base 20 companion 3-6 minima x100 [59034, 10236, 101] first radius ppm rounded DOWN 5553419
base 20 companion 10-19 minima x100 [101, 31986, 101] first radius ppm rounded DOWN 2604818
base 21 companion 3-6 minima x100 [59034, 1186, 101] first radius ppm rounded DOWN 3871851
base 21 companion 10-19 minima x100 [101, 41035, 101] first radius ppm rounded DOWN 3961765
base 22 companion 3-6 minima x100 [59034, 1116, 101] first radius ppm rounded DOWN 3859911
base 22 companion 10-19 minima x100 [101, 43604, 101] first radius ppm rounded DOWN 4396922
base 23 companion 3-6 minima x100 [59034, 387, 101] first radius ppm rounded DOWN 3736544
base 23 companion 10-19 minima x100 [101, 44333, 101] first radius ppm rounded DOWN 4524429
base 24 companion 3-6 minima x100 [59034, 180, 101] first radius ppm rounded DOWN 3701837
base 24 companion 10-19 minima x100 [101, 44540, 101] first radius ppm rounded DOWN 4560958
base 25 companion 3-6 minima x100 [59034, 121, 101] first radius ppm rounded DOWN 3691971
base 25 companion 10-19 minima x100 [101, 44598, 101] first radius ppm rounded DOWN 4571219
base 0 companion 3-6 minima x100 [59033, 105, 101] first radius ppm rounded DOWN 3689181
base 0 companion 10-19 minima x100 [101, 44615, 101] first radius ppm rounded DOWN 4574229
base 1 companion 3-6 minima x100 [58980, 101, 101] first radius ppm rounded DOWN 3682320
base 1 companion 10-19 minima x100 [143, 44620, 101] first radius ppm rounded DOWN 4579862
base 2 companion 3-6 minima x100 [57252, 101, 101] first radius ppm rounded DOWN 3483254
base 2 companion 10-19 minima x100 [116, 44621, 101] first radius ppm rounded DOWN 4576987
base 3 companion all others minima x100 [36718, 101, 101] first radius ppm rounded DOWN 1539619
base 4 companion all others minima x100 [1486557, 101, 101] voltage width exceeds 1e-5 at step 120
base 5 companion all others minima x100 [21651253, 101, 101] voltage width exceeds 1e-5 at step 96
base 6 companion all others minima x100 [1580370468, 1186, 101] voltage width exceeds 1e-5 at step 19
base 10 companion all others minima x100 [268674851, 2624935158, 33070] voltage width exceeds 1e-5 at step 0
base 11 companion all others minima x100 [21719000, 753800796, 2802] voltage width exceeds 1e-5 at step 0
base 12 companion all others minima x100 [1751131, 214646099, 319] voltage width exceeds 1e-5 at step 0
base 13 companion all others minima x100 [141186, 60977409, 118] voltage width exceeds 1e-5 at step 0
base 14 companion all others minima x100 [11466, 17311240, 101] voltage width exceeds 1e-5 at step 13
base 15 companion all others minima x100 [1016, 4913719, 101] voltage width exceeds 1e-5 at step 76
base 16 companion all others minima x100 [174, 1394715, 101] voltage width exceeds 1e-5 at step 114
base 17 companion all others minima x100 [106, 395923, 101] voltage width exceeds 1e-5 at step 128
base 18 companion all others minima x100 [101, 112443, 101] voltage width exceeds 1e-5 at step 141
base 19 companion all others minima x100 [101, 31986, 101] first radius ppm rounded DOWN 2604819
Excluded by the fixed proposal: 434 ordered base and companion pairs

````

### `num/sweep9.py`

````python
<!-- R9 num/sweep9.py 3992 08df3992cb9897e1587483ec81dc6e51d7b285edc23c8d2cc1d89f2198a26067 -->
"""Optional planning scan for nonconsecutive bundles, after plan9.py.

    python3 -I num/sweep9.py numeric/centers.py scratchpilot

Scope is the proposal in bundle9.py. Take any of the remaining 23 sources
as a base, include its own strip and use its fixed trial, normalized tilt,
matrix data and QR frames. Round the column scales UP to hundredths for all
members, and propagate one shared set of radii. Try to include any source
outside the successful cluster, or use a base outside that cluster and
include any other source.

The result concerns this particular proposal algorithm only. It does not
rule out different bundles, coordinates, centers or tighter inequalities.
No dynamical impossibility or Lean certificate follows from this scan.
"""
import json
from pathlib import Path
import runpy
import sys


def minimum_scales(base,others):
    choices = []
    for i in others:
        if i==base:
            continue
        _,_,radii = b['bundle'](base,[base,i])
        choices.append(radii)
    # Adding sources cannot lower a column's required scale. Each minimum
    # may come from a different pair, which only weakens this test.
    return list(map(min,zip(*choices,strict=True))),len(choices)


def necessary(rows,radii):
    # Unscaled and scaled matrices V and Y follow the same linear
    # recurrence with entrywise rounding error less than one unit.
    # For scale s of a column, |Y_ij - s V_ij| <= (s+1) E_i starts with
    # E_i=1 and continues with E' >= 1 + |M| E (M in physical units).
    # Thus |Y_ij| >= max(0,s(|V_ij|-E_i)-E_i). This lower bound cannot
    # decrease with s>=0, even when |V_ij|<E_i and the bound is zero.
    #
    # The proposal's width and error iterations increase with these
    # magnitudes and incoming radii. In wrapcost we drop the nonnegative
    # contributions of M Y - Ynext by substituting two zero matrices.
    # All other terms increase with the incoming radii and tube charges.
    # QR, C and Cp depend only on the fixed M and initial axes. Use the
    # base's own phase for the last transfer. This gives a necessary
    # condition since each bundle includes its base strip.
    I = range(4)
    E,R,r = [1]*4,[3]*4,[20]*4
    zero = [[0]*3 for _ in I]
    for k,z in enumerate(rows):
        a,nxt = z['frame'],z['next']
        Y = [[max(0,radii[j]*(abs(a['V'][i][j])-E[i])//100-E[i])
              for j in range(3)] for i in I]
        W,_,charge = g['tube'](dict(V=Y,R=R),z['J'],z['F'],k+1==len(rows))
        if W[0]*10**5>10**30:
            return 'voltage width exceeds 1e-5 at step '+str(k)
        R,r = g['wrapcost'](zero,a['D'],R,r,z['M'],z['C'],z['Cp'],charge,zero,nxt['D'])
        E = [1+g['ceil'](sum(abs(x)*y for x,y in zip(row,E,strict=True)),10**18)
             for row in z['M']]
    # The projected error includes 10^12 * r[0] / 10^30 even if every
    # other term vanishes. The covering error must be strictly below 1/2.
    b['need'](2*r[0]>=10**18, 'inconclusive pair test')
    return 'first radius ppm rounded DOWN '+str(r[0]*10**6//10**18)


if __name__=='__main__':
    if len(sys.argv)!=3:
        raise SystemExit(__doc__)
    tr = runpy.run_path(sys.argv[1])['tr']
    folder = Path(sys.argv[2])
    b = runpy.run_path(str(Path(__file__).resolve().with_name('bundle9.py')),
                       init_globals={'tr':tr})
    g = b['g']
    cluster = [20,21,22,23,24,25,0,1,2]
    right,left = list(range(3,7)),list(range(10,20))
    indices = cluster+right+left
    count = 0
    for base in indices:
        rows = json.loads((folder/f'{base}.json').read_text())
        groups = [('3-6',right),('10-19',left)] if base in cluster else [('all others',indices)]
        for label,others in groups:
            radii,n = minimum_scales(base,others)
            print('base',base,'companion',label,'minima x100',radii,necessary(rows,radii))
            count += n
    b['need'](count==23*22-9*8,'count')
    print('Excluded by the fixed proposal:',count,'ordered base and companion pairs')

````

### `prior.txt`

````text
<!-- R9 prior.txt 2572 632f88a95fe321e9b93f6de039469d171079a5a079e341e6358574bdd32b5fea -->
chain8.py
controls.py
emit.py
formal/AnCore.lean
formal/AnTrial.lean
formal/Audit.lean
formal/Base8.lean
formal/Block.lean
formal/Box.lean
formal/Box8.lean
formal/Budget8.lean
formal/Certified.lean
formal/ChainExists.lean
formal/Control8.lean
formal/Cover.lean
formal/Decays8.lean
formal/ETrial.lean
formal/Edges.lean
formal/End8.lean
formal/Entropy.lean
formal/Envelope.lean
formal/EnvelopeBound.lean
formal/ErrorFace.lean
formal/Exit.lean
formal/ExpStability.lean
formal/Exponent.lean
formal/FCheck8.lean
formal/Factor.lean
formal/Field8.lean
formal/FieldDefs8.lean
formal/FirstExp.lean
formal/FirstVoltage.lean
formal/Flow.lean
formal/Fraction8.lean
formal/Gate8.lean
formal/GateFace.lean
formal/Geometry.lean
formal/Geometry26.lean
formal/Global.lean
formal/Gluing.lean
formal/GramTilt.lean
formal/GramTrack.lean
formal/Gramian.lean
formal/GraphEntropy.lean
formal/Growth.lean
formal/HHField.lean
formal/HHIntegral.lean
formal/HHLink.lean
formal/HHRates.lean
formal/HHResidual.lean
formal/Hit.lean
formal/Hit8.lean
formal/HitArc8.lean
formal/HitInput8.lean
formal/HitRows8.lean
formal/HitTrial8.lean
formal/Horner.lean
formal/InitExp.lean
formal/Input.lean
formal/Interior.lean
formal/Invariant.lean
formal/JBound8.lean
formal/JCode8.lean
formal/JTrial8.lean
formal/JValue8.lean
formal/JacApprox8.lean
formal/Journey.lean
formal/Last.lean
formal/Laws.lean
formal/Local8.lean
formal/LocalCore8.lean
formal/Marker.lean
formal/MarkerGrowth.lean
formal/Mask8.lean
formal/Model.lean
formal/Moving.lean
formal/NSlope8.lean
formal/Near26.lean
formal/PTrial.lean
formal/Packed.lean
formal/PackedExp.lean
formal/Packet.lean
formal/Physical.lean
formal/Plan.lean
formal/Polys8.lean
formal/Psi8.lean
formal/Quantitative8.lean
formal/RateSound.lean
formal/Reject8.lean
formal/Residual.lean
formal/Return26.lean
formal/Returns.lean
formal/Robust8.lean
formal/RoundEight.lean
formal/Rows.lean
formal/Segment.lean
formal/ShootGluing.lean
formal/Shooting.lean
formal/Slab.lean
formal/StepSigns.lean
formal/Stitch.lean
formal/StripMap8.lean
formal/TestTools.lean
formal/Tiles.lean
formal/TiltChart.lean
formal/Tilted.lean
formal/Tol8.lean
formal/Trace.lean
formal/Transit8.lean
formal/Transport8.lean
formal/Tube.lean
formal/Tube8.lean
formal/Unchart.lean
formal/Vel.lean
formal/Verified.lean
formal/Vertices.lean
formal/ViaWindows.lean
formal/Voltage8.lean
formal/VoltageFace.lean
formal/Walk.lean
formal/Wrap8.lean
formal/WrapEnds8.lean
full/NOTICE.txt
hit/audit8.log
hit/audit8.py
jchecks.py
num/checkj.log
num/checkj.py
num/gen8.py
num/wrap8.py
numeric/centers.py
numeric/emit9.py

````

### `proofs.sha256`

````text
<!-- R9 proofs.sha256 38111 0ac2eed50671f6163d6aa1190ab89073860112f7f08e155ac53579ff7db73eee -->
14a4d93ba94e2b5bb3a28792c3f3cd8cf2f2966166957ea51a7bd78eb714a14e  formal/AnCore.lean
19dfc8d14c7dda050ee4ae83423d3bfc41f0b5bc17af01367713e8bd8e3b7a75  formal/AnTrial.lean
45f9706bcf00141e47b55e35087c5a430f0e1e7b8c110d7b30d35bfe25d420e2  formal/Arrival9.lean
4146ac362a568ea020293b873400b90ad247b276a3fd989f7ce8eb8b90f89ecc  formal/ArrivalBounds9.lean
b49e63b7a56d810419d4834cf3668656af223cd7e7621e547e5cceade81b3aec  formal/ArrivalChecks9.lean
ade254ca70ff342ceb1c04bd44e4b804d80ba4848d29122f5b0023ea4bb3065c  formal/ArrivalTests9.lean
a462cdcc344e5b9f851b4be3abefb92896ce906f6dc3de0d26ba84bafec55111  formal/Audit.lean
a9b7b6959ffa07b208ee12b6297b173a63f00ab51bdf657fb8b887fce5a97aa8  formal/Audit9.lean
40bec1dec2b81dc81ea09cfcfe32fe4197226eaa0f6fb3f78dde42fa70f44932  formal/Base8.lean
7cc1693a17b7ab0801c1620e291d37c2cc21bbeaf10b93b66ba22ddd68ea02fa  formal/BinaryFactor9.lean
8e0c56841ad2707fb44e070d7f59fa8ff5b2f996f96d8a5a07de408d3c98dab5  formal/Block.lean
d9e0ccdca9b1e67602ead5230c0d49ce681787321ae33cb955779dc1a21aa8d8  formal/Box.lean
b2e2cb69be864f0315b27a37d7bd8065e1098790c1042ace4e3fa99ad7b1b22c  formal/Box8.lean
ffc624b45539f7d27d6121eeefa552a25c9a4c274da205830200a8aa2be8bb5b  formal/Box9.lean
63c41422a26a2432b9b00f36417442c27dd5a53f62b31104e09bf2c229ea7a3b  formal/Budget8.lean
2cfac277086f3c1926f29734f236d37b34ccdfd98abef5b43fcef74ca37a5855  formal/Budget9.lean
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
18fa34656cc83ad5ea639c4c48672712f41f4595c77b24b02cd14c02061832a3  formal/Control8.lean
b1c65555c93f5f2a437ce63bf75019a4eee2762bbc7c5b71b351edd2e45f8b91  formal/Cover.lean
f8b39a1a88022b79543f8c32972068a6c3b14148bab03016e2fae645688de486  formal/Decays8.lean
00c3629d72357aa0f06a89f31275129e2b71845a43eba5f65702a09f5feb8b90  formal/ETrial.lean
9502f509bccc56023a8ee90ecc41d3436fdc2f1f8053f0e6814b16beda8fd57a  formal/Edges.lean
830a1a5fb70f62e6f2cdc37e4a1e8fce0ddd55f27ea5e9565d0ac5c752699e2e  formal/End8.lean
cd06523df824d7ae5e1b564c6ce56e01e7a8694f7eb0087ac31799815ef1a3e8  formal/End9.lean
c1c560589748978b560e1ef1af188b7a5632e8620851d7961b352907161b5f20  formal/Entropy.lean
a6a2f5822c0c87079b27bf0c38841ddea56c04d8710f5c37260f0ff8af18fa10  formal/Envelope.lean
7d6276e0db5f8bf815f0a666397d8100eb104b1e88068c15b42f6c1294021b8b  formal/EnvelopeBound.lean
509ec5e8dd4d02495f9d535e6601568cb80a7140115d5c68760466acd66a19fd  formal/ErrorFace.lean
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
2fec0eb3b8cd2488b2e72a11eee4bf681400c77a41e9169565bdd828c5ef6ae6  formal/FlightX7.lean
acef961fdd6af51ca0dcab089d61171ac4fbb778329e928a31d849aa0010d114  formal/FlightX8.lean
86a991d0c86b00afb1d4def035cf02654d71c59cc7d119a78d4c564dae61eb14  formal/Flow.lean
e8af795946738275e224a9a00709bfebbd48bf86e0d0553bf0bd62c0dbf9244a  formal/Fraction8.lean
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
50867c03af03b45e78b959303dfa80ea52287dbb2a352869caf2a0539632edd0  formal/GraphEntropy.lean
a2469bcade8ab48c00b582890781d5b089412edccfa14603a2101d62d325b44e  formal/Growth.lean
3ce3f6162ee97dfb036951abe6d59f07b87c79e750fc75a52a135ad0cf404e70  formal/HHField.lean
a1f6a850aab822f9df3379cd36df9c876245384ec8101818029adcb09cf10c37  formal/HHIntegral.lean
51c47791cc427a3fdcfd3e74cf67ea3922472fdeddb80e33a3a5bf0e8845a123  formal/HHLink.lean
41a0b825b839ba4fe855a4877c14d883ef4abe3038bb6bea05c0116cc618dfb6  formal/HHRates.lean
773068868965270131ee76d23465237b59bc5cdecfa459d99e73839b556c57fb  formal/HHResidual.lean
a03fee48db6d07c0c77278e6a7cfd9f44c4fb5334e870e6f7f62e5015e9949d8  formal/Hit.lean
fa8a9d2fa614641a2bc314de1d815d1dc36a8af33200416e26e300d6fbae6d98  formal/Hit8.lean
2c1e087b188edaadb194cec4c7330e8558b56a2bfeb5c913e729581bcda45cf5  formal/HitArc8.lean
8699f13612cc279d465bf267d629b0efa6e1a3d20d998a1d1ae6fe2abc53f74e  formal/HitInput8.lean
30aa7a82487364b26bbf75fe15dfad61fc18c298f757a468f7d290711f26c076  formal/HitRows8.lean
ede1232cff6facc2b372fb19feab3d1bdca563dc8fb049ec1151871912e0f6d0  formal/HitTrial8.lean
7ef0c89d0fa06ee2bc82c17cd8070142f2b9eac00c7ca76b8828e4724ccd48df  formal/Horner.lean
99047ead739ce58b22b596d25ddaa7490c9a634f01410ee311071b5fc0bf3827  formal/InitExp.lean
008eff53912c6425eb71b4371f395648bdde21ec351e00b4fc2957e48c597c96  formal/InitialX7.lean
aa0c306d399ac020156ec582bb94c271e4c31c6e64f937016293ccff6fd8d980  formal/InitialX8.lean
edc03b4abfd500747af9e0f03c429ca39f0952e61ff633813e3e882bd8640eea  formal/Input.lean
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
8c37c4e4917f1ab794d833f9852bd0529c45a073c9d0b820801b57d98ea146e7  formal/Local8.lean
d24297f4e64d9ca17fddce9c6a823715988b8659b46cfe4b35d43612c33c8c8a  formal/Local9.lean
883fd877471fd423d97eb5a43ba2fd46f83236b709a69e2e488e47fbb644318f  formal/LocalCore8.lean
0378962474bf9158279913e848403a24326e33ffa191a6502ed077b4642fd205  formal/Localization9.lean
de264a63b642e8cd66374bcad5163ad620e2dc53d633bd6c3c9d45c5b73730d5  formal/Margins9.lean
5cc1342a011df09370bd0109c564d4212ec0a4b809157ce70bf989c8fca900a9  formal/Marker.lean
39ed4f2528f0a10eb44bfef3c19362177322af65514d5d9c75ddf8a9956ad5b5  formal/MarkerGrowth.lean
b01bab4fe1a8f4afe1706e27077ac2253651d04818a35eaa92e2b40e6ce1a124  formal/Mask8.lean
10d38437b26f336bb9d5271924102e884ddf9a150edc3afa7d9406669048c2e3  formal/Model.lean
4d66480ec55ced6f63a11dd6440413520ffd4f89a4740251eb6c60580cd9a955  formal/Moving.lean
803a2ce7c9d902d9ded20b1ca916180a960c1990e5723d6ac588b805b60a5120  formal/NSlope8.lean
7a2b4301c36c8fbc27c58ac55d477db549affec2bd4df2b386d5243bee23f259  formal/Near26.lean
d9367d2cde52e4f916c2bfadc9a9658616e49a0b7ca4400459ad6aa33a2c7533  formal/PTrial.lean
f4dfba9e6b8fa1b66334192e10f242d90b28f7ef23c45e5430a5c94b9a7148b2  formal/Packed.lean
9a7fd5dcd6ce967013d9dda64eac9104475c4a08f5b06c71759e5f6d65e51139  formal/PackedExp.lean
84bf27ce4affdb0383e51358e0f056d61b8aa6d2baac7f7378df6a20349fcdce  formal/Packet.lean
c9cadf086fc9f9be0ac51d59138a9452106cf2b56502014e1fa5e61b54db941f  formal/Phase9.lean
27df37fb31765ba4741334c0e3fb05407491fa8de2e26e184be89c7bfe3513bd  formal/Physical.lean
81ad002b313b952f77aa2cc2a664bd0bec82c4a6a9cbccab0950fdd37daf1138  formal/Plan.lean
2bc016de283ffece88196d3e1ae81cde07b0a10e415fc4fa025fabb2aa028eb2  formal/Polys8.lean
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
b6e22416133b8d18026a0576b2e9366526df0b119cdaafeea6fc3b1134bf6080  formal/RoundNine.lean
25b5d29ddadfeb701873b6dbd214770bfe5308c865abc41f25d305a6aa14b9fe  formal/Route9.lean
e71753e5a3f05c501eec9b7d403e83c47a2efb2ea4293d6830ac6b4586a4071a  formal/Rows.lean
9f3393a4c2c3924a2984c75b55087dca41c5cbbc219a8a0964bc7e844f615030  formal/Rows7X.lean
23e547f19ba295ca3d5f76b288bf5061b58f6d9c32782230348bfafe17c25fe7  formal/Rows8X.lean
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
b07e1422733b5a1e420b748d03b1b68705fb9c60239357de329602a4f58814f1  formal/Strip9.lean
903eaffe270f2dcfebdf0094ee5cf610b902ff1d988c08022f7ce8d96359540b  formal/StripMap8.lean
06d39fd5e8ab8039e9c6888c98e7b11faf2efaf2013952bb5a0be53d37599830  formal/Terminal9.lean
ad72bdb6f79bbd6bcb62cd45ff2e84a176ca234ab25fdd53bc154bf7223ac704  formal/TestTools.lean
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
07702a097c12713aa88663dd758525d98369553b0c4fdf8d9b6bf58fab34aeac  formal/Wrap8.lean
f0135cdb3a4cbdd871558bf008aaadbbd2b338418d25d0d581b0a39aa923a8e5  formal/WrapEnds8.lean
902f34aeac92969620325e2e4c7b835029a46883438453e78af7d0795eb1655d  num/7.json
ddbb46b07d8948c1c4b84e36ad0ce38ac38ecc47352679942bec754af723c507  num/7end.json
097cb86e2488625c6234fd3a2af8d21eb54b40702d84a30e77f751ebb6f5a779  num/8.json
b03ca1e4d6b16a8a14b3795558b7bf4f5fd4eca5089ed0a4591dbd6aad9532b5  num/8end.json
76c3bed5da3b46ff7756134dceaa1860791d5d60acdc8bd7171e0432bde9c457  num/data8.json

````

### `regenerate.py`

````python
<!-- R9 regenerate.py 2690 9a0ce8bda47b430dd4880ec1a7bf2638f2e67c85ca9720033ac965ebb555b6f1 -->
"""Expand the deterministic proof data. No external libraries or network required."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from shutil import copyfile
import subprocess, sys

root = Path(__file__).resolve().parent
target = root/'formal'
numeric = root/'numeric'
def digest(p):
    return sha256(p.read_bytes()).hexdigest()
def run(script,*args):
    subprocess.run([sys.executable,'-I',script,*args],check=True)

def runfile(k,c):
    lines = ['import Audit','import AnTrial','import Set9'+c,'',
             'set_option maxHeartbeats 0','set_option maxRecDepth 16000','namespace HHTrial']
    for i in range(16*k,16*k+16):
        lines.extend([f'theorem audit{i} : audit p{i} = true := by decide +kernel',
                      f'theorem an{i} : anOK p{i}.y.u p{i}.e.an p{i}.r.an p{i}.D = true := by decide +kernel'])
    return '\n'.join(lines+['end HHTrial',''])

if __name__ == '__main__':
    with TemporaryDirectory() as temp:
        path = Path(temp)
        formal = path/'formal'
        run(numeric/'emit9.py',formal)
        for k,c in enumerate('ABCDEFGHIJKLMNOP'):
            (formal/f'Run9{c}.lean').write_text(runfile(k,c))
        (formal/'sharp9.json').unlink()
        num=path/'num'
        num.mkdir()
        run(root/'num/gen8.py','--write',numeric/'centers.py',num/'data8.json')
        for script in ('emit.py','jchecks.py','controls.py','chain8.py'):
            copyfile(root/script,path/script)
            run(path/script)
        run(root/'num/gen9.py','--write',numeric/'centers.py',num,'7','8')
        for script in ('emit9x.py','tests9.py','chain9.py'):
            copyfile(root/script,path/script)
        run(path/'emit9x.py',numeric/'centers.py','7','8')
        run(path/'emit9x.py','matrix','7','8')
        run(path/'tests9.py','7','8')
        run(path/'chain9.py','7','8')
        hashes = {name:val for val,name in (s.split() for s in (root/'proofs.sha256').read_text().splitlines())}
        count = 0
        for f in [*formal.glob('*.lean'),*num.glob('*.json')]:
            name = f.relative_to(path)
            if digest(f)!=hashes[str(name)]:
                raise ValueError('generated bytes differ: '+str(name))
            p = root/name
            if p.exists():
                if digest(p)!=digest(f):
                    raise ValueError('existing bytes differ: '+str(name))
            else:
                copyfile(f,p)
            count+=1
        for name,val in hashes.items():
            if digest(root/name)!=val:
                raise ValueError(name)
        print('PASS',count,'generated files and',len(hashes)-5,'total source modules checked against manifest')


````

### `source.sha256`

````text
<!-- R9 source.sha256 16525 354a50722166c5754c4fb146cc116618cd5e1a5127fd942801f8a3c3989a6293 -->
4b5a9dab3799367d072ce573b972ce7efa142265ecc8f00e51a955d223f131ed  chain8.py
30b1b53ea18278ccd3be5a58d01921017481258b7fb1b0b580c7531a4a6861a7  chain9.py
c5ed4a8def672c0181525e2947cecb88b0548300c4b3a946c0f7ca7f33db7bc0  check.py
bfb04c4dfe246031b83c1241451ee2aa73bc99107453064fcf3a490f62e3e33e  controls.py
d258efce18e870b34b3ca4f6e24dbef3f7b0472c91dde3590d5f5f6440eb9c32  emit.py
3e14c4460515bf095fa5b7302b5ea747a4f1759a183d13706b74df5f995a4a9d  emit9x.py
3e4ebfa6f59bc620a35b7e8937dda1afdb14b5846e9afd28e57b2faa85422a9a  expand9.py
14a4d93ba94e2b5bb3a28792c3f3cd8cf2f2966166957ea51a7bd78eb714a14e  formal/AnCore.lean
19dfc8d14c7dda050ee4ae83423d3bfc41f0b5bc17af01367713e8bd8e3b7a75  formal/AnTrial.lean
45f9706bcf00141e47b55e35087c5a430f0e1e7b8c110d7b30d35bfe25d420e2  formal/Arrival9.lean
4146ac362a568ea020293b873400b90ad247b276a3fd989f7ce8eb8b90f89ecc  formal/ArrivalBounds9.lean
b49e63b7a56d810419d4834cf3668656af223cd7e7621e547e5cceade81b3aec  formal/ArrivalChecks9.lean
ade254ca70ff342ceb1c04bd44e4b804d80ba4848d29122f5b0023ea4bb3065c  formal/ArrivalTests9.lean
a462cdcc344e5b9f851b4be3abefb92896ce906f6dc3de0d26ba84bafec55111  formal/Audit.lean
a9b7b6959ffa07b208ee12b6297b173a63f00ab51bdf657fb8b887fce5a97aa8  formal/Audit9.lean
40bec1dec2b81dc81ea09cfcfe32fe4197226eaa0f6fb3f78dde42fa70f44932  formal/Base8.lean
7cc1693a17b7ab0801c1620e291d37c2cc21bbeaf10b93b66ba22ddd68ea02fa  formal/BinaryFactor9.lean
8e0c56841ad2707fb44e070d7f59fa8ff5b2f996f96d8a5a07de408d3c98dab5  formal/Block.lean
d9e0ccdca9b1e67602ead5230c0d49ce681787321ae33cb955779dc1a21aa8d8  formal/Box.lean
b2e2cb69be864f0315b27a37d7bd8065e1098790c1042ace4e3fa99ad7b1b22c  formal/Box8.lean
ffc624b45539f7d27d6121eeefa552a25c9a4c274da205830200a8aa2be8bb5b  formal/Box9.lean
63c41422a26a2432b9b00f36417442c27dd5a53f62b31104e09bf2c229ea7a3b  formal/Budget8.lean
2cfac277086f3c1926f29734f236d37b34ccdfd98abef5b43fcef74ca37a5855  formal/Budget9.lean
320899f79cdfa7bde4937dbfec6955605acd9f25ecebca0c17f2601f9e04f969  formal/Certified.lean
b086528f06a90ea716448edff64ef64a3a747e8c8f7f92ddfa055a1f4d32054c  formal/Certified9.lean
db1add54a850354b41a2cdc8c21f95ecc8ef07e2f6125cd14de6ded6939a053d  formal/ChainExists.lean
5d15c8b70c3d61ee6efc0377e47ea313b44e7083516068c24512beae88bcaaf6  formal/Clock9.lean
18fa34656cc83ad5ea639c4c48672712f41f4595c77b24b02cd14c02061832a3  formal/Control8.lean
b1c65555c93f5f2a437ce63bf75019a4eee2762bbc7c5b71b351edd2e45f8b91  formal/Cover.lean
f8b39a1a88022b79543f8c32972068a6c3b14148bab03016e2fae645688de486  formal/Decays8.lean
00c3629d72357aa0f06a89f31275129e2b71845a43eba5f65702a09f5feb8b90  formal/ETrial.lean
9502f509bccc56023a8ee90ecc41d3436fdc2f1f8053f0e6814b16beda8fd57a  formal/Edges.lean
830a1a5fb70f62e6f2cdc37e4a1e8fce0ddd55f27ea5e9565d0ac5c752699e2e  formal/End8.lean
cd06523df824d7ae5e1b564c6ce56e01e7a8694f7eb0087ac31799815ef1a3e8  formal/End9.lean
c1c560589748978b560e1ef1af188b7a5632e8620851d7961b352907161b5f20  formal/Entropy.lean
a6a2f5822c0c87079b27bf0c38841ddea56c04d8710f5c37260f0ff8af18fa10  formal/Envelope.lean
7d6276e0db5f8bf815f0a666397d8100eb104b1e88068c15b42f6c1294021b8b  formal/EnvelopeBound.lean
509ec5e8dd4d02495f9d535e6601568cb80a7140115d5c68760466acd66a19fd  formal/ErrorFace.lean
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
86a991d0c86b00afb1d4def035cf02654d71c59cc7d119a78d4c564dae61eb14  formal/Flow.lean
e8af795946738275e224a9a00709bfebbd48bf86e0d0553bf0bd62c0dbf9244a  formal/Fraction8.lean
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
50867c03af03b45e78b959303dfa80ea52287dbb2a352869caf2a0539632edd0  formal/GraphEntropy.lean
a2469bcade8ab48c00b582890781d5b089412edccfa14603a2101d62d325b44e  formal/Growth.lean
3ce3f6162ee97dfb036951abe6d59f07b87c79e750fc75a52a135ad0cf404e70  formal/HHField.lean
a1f6a850aab822f9df3379cd36df9c876245384ec8101818029adcb09cf10c37  formal/HHIntegral.lean
51c47791cc427a3fdcfd3e74cf67ea3922472fdeddb80e33a3a5bf0e8845a123  formal/HHLink.lean
41a0b825b839ba4fe855a4877c14d883ef4abe3038bb6bea05c0116cc618dfb6  formal/HHRates.lean
773068868965270131ee76d23465237b59bc5cdecfa459d99e73839b556c57fb  formal/HHResidual.lean
a03fee48db6d07c0c77278e6a7cfd9f44c4fb5334e870e6f7f62e5015e9949d8  formal/Hit.lean
fa8a9d2fa614641a2bc314de1d815d1dc36a8af33200416e26e300d6fbae6d98  formal/Hit8.lean
2c1e087b188edaadb194cec4c7330e8558b56a2bfeb5c913e729581bcda45cf5  formal/HitArc8.lean
8699f13612cc279d465bf267d629b0efa6e1a3d20d998a1d1ae6fe2abc53f74e  formal/HitInput8.lean
30aa7a82487364b26bbf75fe15dfad61fc18c298f757a468f7d290711f26c076  formal/HitRows8.lean
ede1232cff6facc2b372fb19feab3d1bdca563dc8fb049ec1151871912e0f6d0  formal/HitTrial8.lean
7ef0c89d0fa06ee2bc82c17cd8070142f2b9eac00c7ca76b8828e4724ccd48df  formal/Horner.lean
99047ead739ce58b22b596d25ddaa7490c9a634f01410ee311071b5fc0bf3827  formal/InitExp.lean
edc03b4abfd500747af9e0f03c429ca39f0952e61ff633813e3e882bd8640eea  formal/Input.lean
9bd8d81339bf83ee9e683a0f604399c6707e54a936fadd7d6a23b97f35165831  formal/Interior.lean
0943f1d8151c0af64aa1c09bbef43ae0ccb631cb46c14222fd1f1d095af572ad  formal/Invariant.lean
bbc73a7e226a53454db41054ea92919cf47f15bc046f22a45190085c8108f69e  formal/JBound8.lean
eebdfc4b5fa8bdc27780073ee210ac18af3e1cf4422b5cadcf70dd0be13ed003  formal/JBound9.lean
c32faa27a8b63cf8966a0efae909441f7c31ea7bb4e265457c2676754c762368  formal/JCode8.lean
59737fca7237695958e610ad44e49f5192a0bcbf6ed63586aacdb64a6786756c  formal/JTrial8.lean
0f8a893c92d942db381f2a9dec5a4c40a603e738f68214d9398329bc43196623  formal/JValue8.lean
93ced8ee7a662f35ea3ce67a7fb6f34fa19a633799c6938e34c4002fe7a78e85  formal/JValue9.lean
55da75466aea3928d305841a993e7989389b4acc3eab9012bc26fd9b28606061  formal/JacApprox8.lean
0a2f0c79db09e2ccf2c1f9c1cc16f85896d36160d699bad4a6abd0d43fbaa5c5  formal/Join9.lean
75807ed4ceeb9dc09e3147305f227a53b124afa2099c7c408b1b5c466124cf9c  formal/Journey.lean
afc20055fdac8a98d8bab869609a248f9544c0d2950037decfcd30af83197654  formal/Last.lean
c0e8ae86802961f2e0b8e022590b81c95e3deafccafcecf11da0e9bdaba69e60  formal/Launch9.lean
c35527a5d68b31f1eb0a293acdfda383a713c749db86100c6a224015d39be626  formal/Laws.lean
8c37c4e4917f1ab794d833f9852bd0529c45a073c9d0b820801b57d98ea146e7  formal/Local8.lean
d24297f4e64d9ca17fddce9c6a823715988b8659b46cfe4b35d43612c33c8c8a  formal/Local9.lean
883fd877471fd423d97eb5a43ba2fd46f83236b709a69e2e488e47fbb644318f  formal/LocalCore8.lean
0378962474bf9158279913e848403a24326e33ffa191a6502ed077b4642fd205  formal/Localization9.lean
de264a63b642e8cd66374bcad5163ad620e2dc53d633bd6c3c9d45c5b73730d5  formal/Margins9.lean
5cc1342a011df09370bd0109c564d4212ec0a4b809157ce70bf989c8fca900a9  formal/Marker.lean
39ed4f2528f0a10eb44bfef3c19362177322af65514d5d9c75ddf8a9956ad5b5  formal/MarkerGrowth.lean
b01bab4fe1a8f4afe1706e27077ac2253651d04818a35eaa92e2b40e6ce1a124  formal/Mask8.lean
10d38437b26f336bb9d5271924102e884ddf9a150edc3afa7d9406669048c2e3  formal/Model.lean
4d66480ec55ced6f63a11dd6440413520ffd4f89a4740251eb6c60580cd9a955  formal/Moving.lean
803a2ce7c9d902d9ded20b1ca916180a960c1990e5723d6ac588b805b60a5120  formal/NSlope8.lean
7a2b4301c36c8fbc27c58ac55d477db549affec2bd4df2b386d5243bee23f259  formal/Near26.lean
d9367d2cde52e4f916c2bfadc9a9658616e49a0b7ca4400459ad6aa33a2c7533  formal/PTrial.lean
f4dfba9e6b8fa1b66334192e10f242d90b28f7ef23c45e5430a5c94b9a7148b2  formal/Packed.lean
9a7fd5dcd6ce967013d9dda64eac9104475c4a08f5b06c71759e5f6d65e51139  formal/PackedExp.lean
84bf27ce4affdb0383e51358e0f056d61b8aa6d2baac7f7378df6a20349fcdce  formal/Packet.lean
c9cadf086fc9f9be0ac51d59138a9452106cf2b56502014e1fa5e61b54db941f  formal/Phase9.lean
27df37fb31765ba4741334c0e3fb05407491fa8de2e26e184be89c7bfe3513bd  formal/Physical.lean
81ad002b313b952f77aa2cc2a664bd0bec82c4a6a9cbccab0950fdd37daf1138  formal/Plan.lean
2bc016de283ffece88196d3e1ae81cde07b0a10e415fc4fa025fabb2aa028eb2  formal/Polys8.lean
02879be72ff877dad19ec5dc53ac7b9f9bfd3dc6abcdce386daa2995c7838e20  formal/Psi8.lean
1c2ddda884c2596191e61340b8e066c32d5ea26372226e7016357af7a6cfbc72  formal/Quantitative8.lean
5892dfe7f70e44378bf0fd926ca891588854a56326396e069625e5e546f596c8  formal/RateSound.lean
1bbee253d3a78781e37f3e2e3e32e27ee47aecbe348474686c8940bd7d6ad036  formal/Reduction9.lean
80083965692cbce2dc7678bfcde9dc312fdb4faecc0f44e5af48fee1ff2f5557  formal/Reject8.lean
70a26d2e3aaa61548ea8ba341fe8e366acc10a1f45891b4d7181a4480a0430f1  formal/Residual.lean
ef0b7afcae0e11ef5cc18a763cb5165575b6b9f0ed6e5061dd7dff0eb77dd757  formal/Return26.lean
aab3a9bf4985d7c94e44c5eceb1a74e852009c22aabff6230ed0b0701c367abb  formal/Returns.lean
fe23191c68a528012410c7fda4313b1e478a029b2d80e44c5eb1c28eae018e7f  formal/Robust8.lean
e72871778cd7b80b6fcbd83874ceceb18019ee65590f9ed1865a1044de48c834  formal/RobustGraph9.lean
3d0e29fb176846c86cf4d5952c643bc6817eb083cf83e2f82757c1cb470639a5  formal/RoundEight.lean
b6e22416133b8d18026a0576b2e9366526df0b119cdaafeea6fc3b1134bf6080  formal/RoundNine.lean
25b5d29ddadfeb701873b6dbd214770bfe5308c865abc41f25d305a6aa14b9fe  formal/Route9.lean
e71753e5a3f05c501eec9b7d403e83c47a2efb2ea4293d6830ac6b4586a4071a  formal/Rows.lean
9f3393a4c2c3924a2984c75b55087dca41c5cbbc219a8a0964bc7e844f615030  formal/Rows7X.lean
23e547f19ba295ca3d5f76b288bf5061b58f6d9c32782230348bfafe17c25fe7  formal/Rows8X.lean
3e211bae0e88235fe843283c7c97a262d9342af18f81cd89cd56b9ea1484493c  formal/Segment.lean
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
903eaffe270f2dcfebdf0094ee5cf610b902ff1d988c08022f7ce8d96359540b  formal/StripMap8.lean
06d39fd5e8ab8039e9c6888c98e7b11faf2efaf2013952bb5a0be53d37599830  formal/Terminal9.lean
ad72bdb6f79bbd6bcb62cd45ff2e84a176ca234ab25fdd53bc154bf7223ac704  formal/TestTools.lean
b7f17d2a429a61e1cbdd14d1998fee644d033e7abc32cc3aa9915e1a09b422e6  formal/Tiles.lean
1e7fe69e69131b8aa279dbc1b43e0ef72c71af6d240f198afdf8d651703859bd  formal/TiltChart.lean
a59fd0c593804d71f92d439231d660551788b96eb87eb5c7400f89791cb92917  formal/Tilted.lean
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
07702a097c12713aa88663dd758525d98369553b0c4fdf8d9b6bf58fab34aeac  formal/Wrap8.lean
f0135cdb3a4cbdd871558bf008aaadbbd2b338418d25d0d581b0a39aa923a8e5  formal/WrapEnds8.lean
e557ebae80939420484e19f5aaeba7860b3a1d2a280c08d084f6d4be5dae5870  full/NOTICE.txt
e2306b6dd309234e4cd485d19a838a53f48b450438bef1d13ac3cd62ea0ce463  hit/audit8.log
3bccef935d37b98112e937933b272a2077176c246dc8e390e4c335e39d459e65  hit/audit8.py
ffe9e225d0f66fb6d032636981df76c75d5d59c13f93695ad3d30536e158050f  imports.txt
fee3a14e18a3aff7421f6878dd6ad5ea877a09a8f93e004482ca9d4099a93a97  jchecks.py
1eccbd14213b7f654ebd522a409d07fd9ef273e45034dbeb8e3bd5af7ce1de7a  num/bundle9.log
f1af245a6e6c9df384d89b044b8b674dcfbf805b748b56262ce9462a5b77e6f2  num/bundle9.py
ee0a21a9876a6f9f903a3cec4b19aa67fe0ea0b97e92ca27a005a2d760cca972  num/checkj.log
43aecd555f552de6cf15e3876d7d1146f74930111976892652c5c062a680030b  num/checkj.py
24b816f2f4bb34e13d6738babe07a5f386f1dabe5cd2182d4b85738b214b6167  num/checkj9.log
cb8ad405579cd494e60d3bbb62b7ecf10f42d0dff03aeb72f920413edbe1caae  num/checkj9.py
5b7bf1b06cc2a5e4eb21b2c6576a7a9adda574f6fd9b775a32aab7726f5a0716  num/control9.log
c2c1e273fd651d64a46d1c0fbabc46bb4f49f551f29fe785768a50cb298a4104  num/control9.py
06dc921d541d3f105aa68a537b4263ec2b0fb8337995f300eea546fb0e6532c6  num/gen8.py
375309031417eb534043e6ed67e13894fde89f6e9810ebb5d3457cefb9097435  num/gen9.py
b5d6b56ecc398ce95b12c8fc6d1c1911794db330aeb13949c6252fbe63d5d8a9  num/plan9.log
b5c172371b1e33f4ce278e5257bc2fe2086dd935277c96023e97bea4cddd1169  num/plan9.py
d3034e72b8197fcbff9926902d89cb2020b29f6c1e6e55b8c57fcd0efca34632  num/scalar9.log
f090c139aaca07e914506c75c07bf64fea0ecdf2622bfbd7678a0e7d92057485  num/scalar9.py
30e66239bc685c99b2537bb648cdb2c6a440284c61de6ecb9dd8dece79bbde21  num/sweep9.log
08df3992cb9897e1587483ec81dc6e51d7b285edc23c8d2cc1d89f2198a26067  num/sweep9.py
19751a83cd0d4b8784e0a56374b647f833e4d9b7f2d393ae5ea3d7e319320566  num/wrap8.py
61ec410004dfb21ac83a510c4ec8f763aa1835c59e3b0baf49b2342657c21132  numeric/centers.py
34fdb7af225ec4bb310483000d56a071a92e613169480a8dd446ae958b986488  numeric/emit9.py
632f88a95fe321e9b93f6de039469d171079a5a079e341e6358574bdd32b5fea  prior.txt
0ac2eed50671f6163d6aa1190ab89073860112f7f08e155ac53579ff7db73eee  proofs.sha256
9a0ce8bda47b430dd4880ec1a7bf2638f2e67c85ca9720033ac965ebb555b6f1  regenerate.py
23d67ee1e7a694546dddf367855034b09bce9a122dc63745a85798a6cbfd94b0  tests9.py

````

### `tests9.py`

````python
<!-- R9 tests9.py 1306 23d67ee1e7a694546dddf367855034b09bce9a122dc63745a85798a6cbfd94b0 -->
"""Generate the per-window checks of matrix bounds and frame transitions."""
from pathlib import Path
import runpy
root=Path(__file__).resolve().parent
_lib=runpy.run_path(str(root/"emit9x.py"))
letters,write=_lib["letters"],_lib["write"]
import sys,json
def blocks(i):
    n=len(json.loads((root/'num'/(i+'.json')).read_text()))
    return [(k,letters[k//16],min(k+16,n),n) for k in range(0,n,16)]
def generate(i):
    ns='HH9.S'+i
    for lo,a,hi,n in blocks(i):
        suffix=i+a
        s=['import JCode8','import Box9','import End9','import RawX'+suffix,'import SetX'+suffix]
        if hi<n:s+=['import RawX'+i+letters[hi//16]]
        s+=['namespace '+ns,'open HH8','set_option maxHeartbeats 0','set_option maxRecDepth 20000']
        for j in range(lo,hi):
            last='true' if j+1==n else 'false'
            args=' '.join(k+str(j) for k in ('jj','ff','mm','cc','cp','ww','ee','ex'))
            s+=[f'theorem jac{j} : jOK p{j} jj{j} (nearN p{j}) = true := by decide +kernel',
                f'theorem bx{j} : HH9.boxOK p{j} = true := by decide +kernel',
                f'theorem ctl{j} : HH9.control {i} {j} {last} fr{j} fr{j+1} {args} = true := by decide +kernel']
        write('TestX'+suffix,'\n'.join(s+['end '+ns,'']))
if __name__=='__main__':
    for i in sys.argv[1:]:generate(i)

````
