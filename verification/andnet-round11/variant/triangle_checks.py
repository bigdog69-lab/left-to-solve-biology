"""Exhaustive small local tests for the extra safe-triangle rule. Run beside run.py."""
from itertools import combinations, permutations, product
import run


def has_local_negative_triangle(positive, negative):
    """Recompute every one-bit derivative and inspect triples in each local graph."""
    table = [
        tuple(int(x & p == p and x & b == 0) for p, b in zip(positive, negative))
        for x in range(16)
    ]
    for x in range(16):
        negative_out = [sum(1 << i for i in range(4)
                           if (table[x][i] - table[x ^ (1 << j)][i]) *
                           (1 if x & (1 << j) else -1) < 0) for j in range(4)]
        for i in range(4):
            for j in range(4):
                if negative_out[i] & (1 << j):
                    for h in range(4):
                        if negative_out[j] & (1 << h) and negative_out[h] & (1 << i):
                            return True
    return False


def columns():
    # Corners 1,2,3 conflict pairwise. Label 0 has five choices at each
    # corner: unrelated, positive ancestor, conflict with both inhibitions,
    # conflict with Delta out of 0, conflict with Delta into 0.
    for side in product(range(5), repeat=3):
        for relation in product(range(3), repeat=3):
            positive, graph, actual = [0] * 4, [0] * 4, [0] * 4
            for i, t in enumerate(side, 1):
                if t == 1:
                    positive[i] = 1
                if t >= 2:
                    graph[i] |= 1
                    graph[0] |= 1 << i
                if t == 3:
                    actual[0] |= 1 << i
                if t == 4:
                    actual[i] |= 1
            for (i, j), t in zip(combinations(range(1, 4), 2), relation):
                graph[i] |= 1 << j
                graph[j] |= 1 << i
                if t == 1:
                    actual[i] |= 1 << j
                if t == 2:
                    actual[j] |= 1 << i
            negative = [g ^ d for g, d in zip(graph, actual)]
            if any((actual[i] >> j) & 1 and
                   (positive[i] & negative[j] or positive[j] & negative[i])
                   for i, j in permutations(range(4), 2)):
                continue
            if has_local_negative_triangle(positive, negative):
                continue
            # Several bounds including exact ones, empty lower, adjacency
            # upper, and redundant positive parents allowed on nonedges.
            for lo, hi, extra in ((0, 0, False), (0, 15, True), (15, 0, False),
                                  (15, 15, False), (5, 6, True), (3, 9, False)):
                P = [p | int(extra and i > 0 and not (graph[i] & 1))
                     for i, p in enumerate(positive)]
                D = [d & lo for d in actual]
                poss = [d | (g & hi) for d, g in zip(actual, graph)]
                yield graph, P, D, poss, actual


def main():
    run.test_triangle_filter()
    inputs = list(columns())
    new_arrows = unsound_naive = 0
    for offset in range(0, len(inputs), 127):
        rows = inputs[offset:offset+127]
        full = (1 << len(rows)) - 1
        def pack(n):
            return [[sum(((r[n][i] >> j) & 1) << t for t, r in enumerate(rows))
                     for j in range(4)] for i in range(4)]
        graph, P, D, poss, actual = map(pack, range(5))
        old = [s.copy() for s in D]
        run.triangle_filter(graph, P, D, poss, full, 1)
        for i, j in permutations(range(4), 2):
            assert D[i][j] & ~actual[i][j] == 0
            new_arrows += (D[i][j] ^ old[i][j]).bit_count()
            # A deliberately unsound comparison rule ignores all conflicts
            # among side requirements and must fail on this test set.
            unsafe = 0
            for h in range(4):
                unsafe |= graph[i][h] & ~poss[h][i] & graph[h][j] & ~poss[j][h]
            unsound_naive += (unsafe & graph[i][j] & ~actual[i][j]).bit_count()
    assert new_arrows and unsound_naive
    print("local templates considered", 5**3 * 3**3)
    print("eligible templates", len(inputs)//6, "bound variants tested", len(inputs))
    print("new arrows correctly required", new_arrows)
    print("incorrect arrows produced by deliberately unsound control", unsound_naive)


if __name__ == "__main__":
    main()
