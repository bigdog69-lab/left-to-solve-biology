# CTLN target-free cliques in Lean 4

This directory contains machine-checked answers to the two questions in the [Left to Solve problem](https://lefttosolve.com/biology/p/ctln-target-free-clique-smallest-counterexample). Both files stand alone with the pinned Mathlib.

| Question | Answer | Lean theorem |
| --- | --- | --- |
| (a) Can a non-clique on five active vertices be stable? | **No.** A missing arc forces a characteristic root with real part at least $(\delta-\varepsilon)/2>0$ for any legal real weights and positive uniform drive. | [Five.instability and Five.five_clique](FiveCTLN.lean) |
| (b) Does a counterexample exist at $\varepsilon=1/4$, $\delta=1/2$? | **Yes.** Nine vertices suffice. All nine are active at a stable fixed point despite 18 missing arcs. | [Nine.witness and Nine.part_b](NineCTLN.lean) |

**Scope and credit.** Part (a) treats the five-active-vertex case singled out by the problem. The problem cites prior results for supports of size at most four. The six-vertex example at other weights and the project’s certified bound in [#5](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/5) are separate results. The [five-vertex proof guide](https://github.com/bigdog69-lab/left-to-solve-biology/tree/8ab986f46d90e63f89a189c46e631601b9edb191/ctln-five) explains the bound from [#268](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/268).

The nine-vertex graph and fixed point come from **jaykobdetar** in [#54](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/54) ([source at the reviewed revision](https://github.com/jaykobdetar/left-to-solve-biology/blob/bcac39191297f8278ca26d502a840e5f86e4a0c4/evidence/ctln-target-free-clique-smallest-counterexample/jaykobdetar-1/README.md)). This contribution supplies a Lean proof of that example, including global nondegeneracy. Part (b) asks for existence. The proof makes no claim that nine is minimal at the standard weights.

## How the nine-vertex proof works

Number the vertices 0 through 8. Bit $j$ of mask $i$ records a missing input $j\to i$. The masks in order are

```text
160, 24, 290, 128, 320, 130, 10, 272, 10
```

For example, $5\to 0$ is missing. The diagonal weights vanish. Edges have weight $-3/4$ and missing edges have weight $-3/2$. At unit drive the fixed point is

$$
x=\frac{1}{1729}(232,88,400,280,124,16,196,340,196)^T.
$$

1. **Activity.** Set $J=-I+W$ and $A=-4J$. Lean checks $A(1729x)=6916\,\mathbf{1}$ over the integers. Every entry of $x$ is positive, so the threshold equations hold and there are no outside vertices to check.
2. **Spectrum.** Lean checks all 81 entries of $P(-A)=0$ by Horner evaluation. If $\det(zI-J)=0$, a nonzero eigenvector gives $P(4z)=0$. The polynomial is

$$
\begin{aligned}
P(t)={}&t^9+36t^8+90t^7+678t^6+1314t^5\\
       &+2988t^4+4593t^3+4113t^2+3546t+1729.
\end{aligned}
$$

3. **Strict stability.** A Routh recurrence starts from $t,1$ and ends with the odd and even parts of $P$. For $\operatorname{Re}t\ge 0$ each adjacent pair has nonnegative real inner product and cannot vanish simultaneously. Two such numbers cannot sum to zero. This excludes the entire closed right half-plane, including the imaginary axis. Every eigenvalue of $J$ therefore has strictly negative real part.
4. **All subsets.** The separate theorem `Nine.all_principal` proves that every principal block of $I-W$ has nonzero determinant, also after replacing any one column by the unit drive. Indeed $A$ reduces to the identity modulo three. Each determinant, including each column replacement by ones, is 1 modulo three before unscaling. This covers 511 nonempty subsets and 2,304 column replacements. It does not assert stability on every subset.

## Replay

Use Git, elan, Python 3 and the pinned Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Run the following from a fresh checkout.

```sh
git clone --depth 1 --branch ctln-complete-round5 https://github.com/bigdog69-lab/left-to-solve-biology.git ctln-replay
cd ctln-replay
export LEAN_NUM_THREADS=1
lake exe cache get
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false ctln-round5/NineCTLN.lean
lake env lean -j1 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false ctln-round5/FiveCTLN.lean
```

Each file prints its axiom dependencies. The expected list is `propext`, `Classical.choice` and `Quot.sound`. Neither standalone file uses a placeholder. Synchronous elaboration limits memory for the five-vertex proof.

The [proposed statement](../Statements/ctln-target-free-clique-smallest-counterexample.lean) contains the project's required `sorry` pending human review in [#418](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/418). The [combined proof](../proofs/ctln-target-free-clique-smallest-counterexample.lean) takes its type from that statement and proves it independently. To repeat the local check with the project's unmodified checker, continue in the same shell.

```sh
id=ctln-target-free-clique-smallest-counterexample
python3 -I tools/guard.py --timeout 1200 "Statements/$id.lean"
mkdir -p .lake/build/lib/lean/Statements
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o ".lake/build/lib/lean/Statements/$id.olean" "Statements/$id.lean"
python3 -I tools/guard.py --timeout 1200 "proofs/$id.lean"
```

Both checks returned `accepted` locally. The checker confirmed exact type equality and the permitted axioms for the combined proof. The statement still requires project review.

## Independent arithmetic audit

[independent.py](independent.py) reconstructs the graph from missing-input sets, solves the equilibrium over the rationals, and derives $\det(tI+A)$ directly. It verifies all nine leading Hurwitz minors, a separate Schur recursion, and all principal and column-replacement determinants. Lean does not call this script. With SymPy 1.14.0 available in the Python environment, compare against [the recorded output](results.txt).

```sh
python3 -I ctln-round5/independent.py > audit.txt
diff -u ctln-round5/results.txt audit.txt
```
