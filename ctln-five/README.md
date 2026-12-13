# Five active neurons force a clique under strict stability

This is a Lean 4 proof for [part (a) of the CTLN problem](https://lefttosolve.com/biology/p/ctln-target-free-clique-smallest-counterexample). It treats all real legal weights and positive uniform drives.

**Result.** Suppose all five neurons have positive activity at a fixed point. If even one directed edge between distinct vertices is missing, the active Jacobian has a characteristic root $z$ with

$$
\operatorname{Re} z \ge (\delta-\varepsilon)/2.
$$

At legal parameters the right side is strictly positive. In particular, at standard parameters it is $1/8$. A linearly stable fixed point with five active neurons therefore requires all 20 directed edges among them. In a five-neuron network that clique has no outside target.

**Scope.** The formal theorem treats exactly five active vertices, the remaining case specified in part (a). Smaller supports are covered by prior results cited in the problem. The six-neuron example, minimality across all smaller support sizes, and part (b) on existence at standard weights are separate from this Lean theorem. The proof below does not assume a numerical stability test, global nondegeneracy, or an external enumeration.

## Read and replay

- [Standalone Lean file](FiveCTLN.lean) contains all definitions and proofs. Search for `Five.instability` and `Five.five_clique` (declared inside `namespace Five`).
- [Proposed project statement](../Statements/ctln-target-free-clique-smallest-counterexample.lean) and [companion proof](../proofs/ctln-target-free-clique-smallest-counterexample.lean) follow the repository's two-step review format. The statement file has the single placeholder required by the project. The companion theorem uses the statement's type. The standalone file has no placeholder.

Use the repository's pinned Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. With Git and elan installed, run

```sh
git clone --depth 1 --branch ctln-five-lean-round4 https://github.com/bigdog69-lab/left-to-solve-biology.git ctln-five-replay
cd ctln-five-replay
lake exe cache get
lake env lean -j1 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false ctln-five/FiveCTLN.lean
```

The standalone file passed locally with Lean 4.33.1. Its SHA-256 is `ded377a5e468347065dbdc6470aac24095bf031f93f83065365e51bc8123ab8b`. Both axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`. Single-threaded, synchronous elaboration limits peak memory for the finite proof. The graph checks use Lean kernel reduction (`decide +kernel`). No native decision procedure or input file is needed.

To audit the split submission using the project's checker, run

```sh
id=ctln-target-free-clique-smallest-counterexample
lake build "Statements.«$id»"
python3 -I tools/guard.py "Statements/$id.lean"
LEAN_NUM_THREADS=1 python3 -I tools/guard.py --timeout 1200 "proofs/$id.lean"
```

## How the proof works

1. **Translate the dynamics.** Let $N_{ij}=1$ when the arc $j\to i$ is missing, with zero diagonal. Let $U$ be the all-ones matrix. For $0<\varepsilon\le1$ and $\delta>0$, write $B=I+2N+tU$ with $t=2(1-\varepsilon)/(\varepsilon+\delta)\ge0$. Then
   $$J=\frac{\delta-\varepsilon}{2}I-\frac{\varepsilon+\delta}{2}B.$$
   If every root of the characteristic polynomial of $J$ lies strictly below the proposed real-part bound, every root of $\det(zI+B)$ lies in the open left half-plane. The fixed-point equations give a common value for $x_i+c\sum_jN_{ij}x_j$ with $c=1+\delta/\varepsilon>1$.
2. **Reduce the graph search.** Choose a labeling maximizing the base-32 number formed from the five missing-input masks. Every simultaneous swap of rows and columns must have a weakly smaller score. Prefix comparisons rule out impossible labelings early. Also, if row $k$ contains the missing inputs of $i$ and $i$ itself, subtraction of the two row equations contradicts positivity. Equal rows give equal activities, so one can sometimes substitute a different source of equal activity. Lean checks each such substitution directly.
3. **Recover the quintic exactly.** The determinant is monic of degree five in $z$ and affine in $t$ because $U$ has rank one. Interpolate the five lower coefficients at $z=0,1,2,3,4$ and $t=0,1$, scaled by $4!$. To reduce kernel work, evaluate one integer determinant at $z=B_0^2$, $t=B_0$ with $B_0=2^{36}$. After scaling by 24, its balanced digits recover the ten intercepts and slopes. Lean proves the digit bounds and the identities that prevent carries.
4. **Rule out stability.** A stable real monic quintic factors as one linear and two quadratic monic factors with strictly positive coefficients. Lean derives this from the location of the complex roots, then proves the necessary coefficient and Hurwitz determinant inequalities by algebra. For each remaining nonclique, a coefficient or one of the second through fourth Hurwitz determinants has all its coefficients in $t$ nonpositive. That contradicts strict positivity for every $t\ge0$, including parameter boundaries.
5. **Certify coverage.** Five masks with the diagonal bits fixed describe $2^{20}$ labeled graphs. The kernel proves that every surviving three-row prefix belongs to the list of 149 and checks every admissible completion. This list only divides the work. An omitted necessary prefix would fail the coverage proof.

An independent tally using integer arithmetic gave the following diagnostic counts, including repeated isomorphic graphs. The Lean proof is independent of these counts.

| First applicable check after prefix and direct row pruning | Descriptions |
|---|---:|
| Complete graph | 1 |
| Equal-row substitution | 108 |
| Nonpositive quintic coefficient | 4,779 |
| Nonpositive Hurwitz determinant | 540 |
| Total | 5,428 |

## Credit and provenance

[Geneson](https://arxiv.org/abs/2607.21396) supplied the six-neuron counterexample. The project already records the certified computation by [thijsmissiaen, PR #5](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/5). This work formalizes the five-vertex instability argument in [PR #268](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/268) with an alternative finite search and explicit proof of the needed quintic stability conditions. It makes no claim of priority for the minimum of six. Prepared with OpenAI Codex for bigdog69-lab.
