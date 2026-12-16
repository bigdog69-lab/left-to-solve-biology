"""Print the Search.lean certificate to stdout. Use Python 3.9 or newer.
The generator is optional. Lean checks the resulting trees independently.
"""
from functools import lru_cache

ORIGIN = (0, 0, 0)
LIMIT = 10
SURPLUS = 11
CHUNK = 3100


@lru_cache(None)
def neighbors(x):
    r = 1 - 2 * sum(x)
    return [tuple(v + r * (i == j) for i, v in enumerate(x)) for j in range(3)]


@lru_cache(None)
def heights(x):
    return tuple((2*v - sum(x))*s for v in x for s in (1, -1))


def clash(g, p, z, i, k, l):
    # A guard has two early contacts. l=3 denotes the hot vertex itself.
    assert g < 16 and max(p, z) < 64
    return (1, 24, 2 + 4*g + 64*p + 4096*z + 262144*i + 1048576*k + 4194304*l)


def guard_leaf(hot, guards, x, j, y, r, n):
    if len(guards) >= r:
        return (1, 2, 0)
    for idx, z in enumerate(reversed(guards)):
        if z in neighbors(y):
            return (1, 9, 3 + 8*(idx+1) + 128*neighbors(y).index(z))
    if sum(map(abs, y)) == r:
        for k, z in enumerate(neighbors(y)):
            if z != x and z in hot and hot[z] <= r+1:
                return clash(0, n, list(reversed(hot)).index(z), j, k, 3)
        for k, z in enumerate(neighbors(y)):
            if z == x:
                continue
            for l, w in enumerate(neighbors(z)):
                if w in hot and hot[w] <= r:
                    return clash(0, n, list(reversed(hot)).index(w), j, k, l)
    return None


def solve(hot, guards, h):
    # Indices in the certificate count backwards from each newest entry.
    u = next(reversed(hot.values()))
    if sum(h) >= SURPLUS + 3*u:
        args = [next(j for j, x in enumerate(reversed(hot))
                     if max(0, heights(x)[i]) == v) for i, v in enumerate(h)]
        assert max(args) < 64
        return (1, 39, 7 + sum(v << (3+6*i) for i, v in enumerate(args)))
    opts = []
    for x, d in hot.items():
        if d >= LIMIT:
            continue
        for j, y in enumerate(neighbors(x)):
            if y in hot or y in guards:
                continue
            new = tuple(map(max, h, heights(y)))
            opts.append(((d, sum(h)-sum(new), -sum(map(abs, y)), x), x, j, y, d+1, new))
    if not opts:
        raise ValueError("search failed to find a proof")
    _, x, j, y, r, new = min(opts)
    n = list(reversed(hot)).index(x)
    left = None
    for idx, (z, (p, m)) in enumerate(reversed(guards.items())):
        if m == r and sum(map(abs, z)) == m:
            for k, w in enumerate(neighbors(y)):
                if w in neighbors(z) and w != p:
                    left = clash(idx, 1+list(reversed(hot)).index(p), 0,
                                 neighbors(z).index(p), neighbors(z).index(w), k)
    if left is None:
        hot[y] = r
        left = solve(hot, guards, new)
        del hot[y]
    right = guard_leaf(hot, guards, x, j, y, r, n)
    if right is None:
        guards[y] = (x, r)
        right = solve(hot, guards, h)
        del guards[y]
    return (1 + left[0] + right[0], n, j, left, right)


def pack(t):
    if len(t) == 3:
        return t[1], t[2]
    _, m, i, left, right = t
    assert m < 64
    n, x = pack(left)
    k, y = pack(right)
    return n+k+10, x + (y << n) + ((1+4*i+16*m) << (n+k))


def block(t, n, counter):
    if t[0] <= CHUNK:
        _, val = pack(t)
        print(f'private def c{n} := read {t[0]} 0x{val:x} []')
        print(f'private theorem p{n} : test {SURPLUS} s{n} c{n} = true := by decide +kernel')
        return
    _, m, i, left, right = t
    b, g = next(counter), next(counter)
    print(f'private def s{b} := hot s{n} {m} {i}')
    print(f'private def s{g} := cold s{n} {m} {i}')
    block(left, b, counter)
    block(right, g, counter)
    print(f'private def c{n} := Tree.ask {m} {i} c{b} c{g}')
    print(f'private theorem p{n} : test {SURPLUS} s{n} c{n} = true := node s{n} {m} {i} p{b} p{g} (by decide +kernel)')


if __name__ == "__main__":
    tree = solve({ORIGIN: 0}, {}, (0,)*6)
    assert tree[0] == 99813
    print("""import Heights

/-!
# A kernel-checked lower bound in the proposed game

The literals encode small subtrees in postfix order. See Dynamic.read in Heights.
The interpretation of each leaf is proved by Dynamic.sound. No trust in the
search heuristic, generator or compression is required for the bound.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front.Dynamic
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
private def s0 := start""")
    block(tree, 0, iter(range(1, tree[0]+1)))
    print("""theorem score10 {C : Finset V} {d : V → ℕ} (s : Best C d) : ∃ u ≤ 11, 3*u+11 ≤ totalH C u :=
  certified (a:=11) s c0 p0
end Bio.hexagonal_grid_firefighter_one_per_turn.Front.Dynamic

namespace Bio.hexagonal_grid_firefighter_one_per_turn.Front
theorem seed_surplus {C : Finset V} {d : V → ℕ} (s : Best C d) :
    ∃ u ≤ 11, 3*u+11 ≤ totalH C u := Dynamic.score10 s
end Bio.hexagonal_grid_firefighter_one_per_turn.Front
#print axioms Bio.hexagonal_grid_firefighter_one_per_turn.Front.seed_surplus""")
