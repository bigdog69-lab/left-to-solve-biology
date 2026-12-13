# A 24-state attractive cycle without local negative feedback

**No.** An AND-net can have an attractive cycle even though none of its local interaction graphs has a negative cycle. The [standalone Lean proof](AndCycle.lean) gives a 12-variable example and verifies 65,536 distinct labelled update maps with the same 24-state orbit. Each map also has no fixed point.

The [Left to Solve question](https://lefttosolve.com/biology/p/and-net-attractive-cycle-local-negative-cycle) asks about a Boolean model. At each point on an attractive cycle exactly one coordinate can change. This makes the next state compulsory. It does not require every initial state to reach the cycle.

**Credit.** [jaykobdetar's PR #56](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/56) supplied the counterexample, bit numbering and orbit. [woud420's PR #318](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/318) gave the family of optional inputs. This contribution formalizes the examples and gives a four-flag argument for all local graphs. The count is a lower bound on distinct labelled functions. We make no claim here about minimal dimension, completeness of the family or the number of isomorphism classes.

## The family

Indices are taken modulo four. Bits $i$, $4+2i$, and $5+2i$ encode $x_i$, $a_i$, and $b_i$. Each bracketed literal can independently be kept or removed.

$$
\begin{aligned}
x'_i &= \neg a_{i+2} \land \neg b_{i+2} \\
a'_i &= x_i \land \neg b_{i+1} \land \neg a_{i+2} \land [\neg b_{i+2}] \\
b'_i &= a_i \land \neg x_{i+2} \land [x_i] \land [\neg a_{i+2}] \land [\neg b_{i+2}].
\end{aligned}
$$

Keeping every optional input gives the original witness. Its state masks, in order, are

```text
57, 59, 123, 115, 243, 227, 195, 199, 455, 454, 966, 902,
774, 782, 1806, 1804, 3852, 3596, 3084, 3085, 3101, 3097, 3129, 2105
```

The last state returns to 57. Lean checks pairwise distinctness, every one-bit step and every possible row on this orbit. Checking a row only needs the four option bits of its own block. Conversely, four test inputs per block recover every option from the update function. This proves that the $16^4$ choices give distinct maps.

## Why negative cycles are impossible

Fix any state. Draw a signed edge $u\to v$ when flipping $u$ changes output $v$. A negative edge reverses the direction of the input change. A walk uses the local graph of this one state throughout.

1. Mark block $i$ if $x_{i+2}=1$ and $a_i=0$. Then two mandatory inputs of $b'_i$ are false. A single flip cannot change that output, so $b_i$ has no incoming edge. Give these $b_i$ vertices rank zero.
2. The only edges between the even pair of blocks and the odd pair are $b_i\to a_{i-1}$. Such an edge requires $x_{i-1}=1$ and $a_{i+1}=0$. Hence block $i+1$ is marked.
3. Among unmarked sources, all these crossings must therefore start in blocks of the same parity. Indeed, an unmarked $i$ followed by a marked $i+1$ precludes a crossing from $i+1$, and a crossing from $i-1$ would require $i$ marked. Give the source pair rank one and the other pair rank two, retaining all rank-zero assignments. If neither direction is possible, either order works.
4. Every edge preserves or increases rank. Every crossing increases it strictly, so a closed walk stays in one pair. Within a block the edges are positive. Between opposite blocks they are negative. Color blocks 0 and 1 one color, blocks 2 and 3 the other. Along a closed walk the number of color changes is even, so the sign is positive.

Lean verifies the edge constraints from the Boolean rules. It checks the rank assignment for all 16 patterns of marks and lifts the result to walks of arbitrary length by induction.

## Theorems to inspect

| Lean name | Result |
| --- | --- |
| `AndCycle.counterexample` | The proposed project statement, using the original example. |
| `AndCycle.unique_move` | Each orbit state has exactly one enabled asynchronous coordinate. |
| `AndCycle.rank_certificate` | A general rank and color criterion excluding negative closed walks. |
| `AndCycle.family_result` | Every choice of optional literals gives an AND-net with the orbit and no local negative closed walk. |
| `AndCycle.family_fixed_free` | A fixed point would force $b_i=a_i$ and $a_i=\neg a_{i+2}\land\neg a_{i+1}$, which is impossible. |
| `AndCycle.many` | An injective family indexed by `Fin 65536`, with all the properties above. |

## Reproduce the checks

Use Git, elan and Python 3. The checkout pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
git clone --depth 1 --branch and-net-lean-round1 https://github.com/bigdog69-lab/left-to-solve-biology.git and-net-replay
cd and-net-replay
export LEAN_NUM_THREADS=1
lake exe cache get
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false and-net/AndCycle.lean
```

The standalone file contains no placeholders. Its SHA-256 is `848edfd17d30075d0a6c69234a4e7d980b24c9021aa1b883b6f8bc04536eccf4`. The axiom reports contain only subsets of `propext`, `Classical.choice`, and `Quot.sound`. The finite checks use kernel reduction.

The [proposed statement](../Statements/and-net-attractive-cycle-local-negative-cycle.lean) includes the single review placeholder required by the project. The [companion proof](../proofs/and-net-attractive-cycle-local-negative-cycle.lean) takes that theorem's type and proves it independently. Both files passed the local project checker from upstream revision `a84d25c5621c4f1c416613194da4408ccc15bc2b`. Project review is separate.

```sh
id=and-net-attractive-cycle-local-negative-cycle
python3 -I tools/guard.py "Statements/$id.lean"
mkdir -p .lake/build/lib/lean/Statements
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o ".lake/build/lib/lean/Statements/$id.olean" "Statements/$id.lean"
python3 -I tools/guard.py "proofs/$id.lean"
```

For a second check, [audit.py](audit.py) evaluates just the original example, constructs the local graphs by finite differences, and enumerates their simple directed cycles. Across all 4,096 states it counts 29,696 edges, 640 positive cycles, zero negative cycles and zero fixed points. The [expected output](audit.txt) includes the return step. This script needs only the Python standard library and is independent of the Lean proof.

```sh
python3 -I and-net/audit.py > replay.txt
diff -u and-net/audit.txt replay.txt
```
