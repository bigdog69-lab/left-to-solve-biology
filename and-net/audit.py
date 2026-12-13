"""Exact independent audit of jaykobdetar's 12-variable AND-net.

Source: https://github.com/lefttosolve-bio/left-to-solve-biology/pull/56
Run with python3 -I audit.py. No input files or third-party packages are used.
"""

N = 12
ORBIT = (
    57, 59, 123, 115, 243, 227, 195, 199, 455, 454, 966, 902,
    774, 782, 1806, 1804, 3852, 3596, 3084, 3085, 3101, 3097, 3129, 2105,
)


def update(state):
    """Bits i, 4+2i, 5+2i encode x_i, a_i, b_i, respectively."""
    bits = [(state >> j) & 1 for j in range(N)]
    x, a, b = bits[:4], bits[4::2], bits[5::2]
    new = [0] * N
    for i in range(4):
        k = (i + 2) % 4
        free = not a[k] and not b[k]
        new[i] = free
        new[4 + 2*i] = x[i] and not b[(i + 1) % 4] and free
        new[5 + 2*i] = x[i] and a[i] and not x[k] and free
    return sum(bit << j for j, bit in enumerate(new))


def local_graph(table, state):
    """The sign of j -> i is the change in output i as input j goes 0 to 1."""
    graph = [[] for _ in range(N)]
    for j in range(N):
        low = table[state & ~(1 << j)]
        high = table[state | (1 << j)]
        for i in range(N):
            change = ((high >> i) & 1) - ((low >> i) & 1)
            if change:
                graph[j].append((i, change))
    return graph


def cycle_signs(graph):
    """Enumerate simple directed cycles once each, from their least vertex."""
    def walk(start, vertex, seen, sign):
        for nxt, edge_sign in graph[vertex]:
            if nxt == start:
                yield sign * edge_sign
            elif nxt > start and nxt not in seen:
                yield from walk(start, nxt, seen | {nxt}, sign * edge_sign)

    for root in range(N):
        yield from walk(root, root, {root}, 1)


def main():
    table = [update(state) for state in range(1 << N)]
    if len(set(ORBIT)) != len(ORBIT) or len(ORBIT) != 24:
        raise ValueError("The cycle must have 24 distinct states")
    for s, t in zip(ORBIT, ORBIT[1:] + ORBIT[:1]):
        # The full update must differ in exactly the coordinate used by s -> t.
        if table[s] != t or bin(s ^ t).count("1") != 1:
            raise ValueError(f"Invalid or nondeterministic step {s} -> {t}")

    edges = cycles = 0
    for s, t in enumerate(table):
        if s == t:
            raise ValueError(f"Fixed point at {s}")
        graph = local_graph(table, s)
        edges += sum(map(len, graph))
        for sign in cycle_signs(graph):
            if sign < 0:
                raise ValueError(f"Negative local cycle at {s}")
            cycles += 1

    print("Attractive cycle (decimal masks, including return to start)")
    print(" -> ".join(map(str, ORBIT + ORBIT[:1])))
    print(f"Deterministic one-bit transitions checked: {len(ORBIT)}")
    print(f"States and local graphs checked: {len(table)}")
    print(f"Local edges counted across states: {edges}")
    print(f"Positive simple cycles counted across states: {cycles}")
    print("Negative local cycles: 0")
    print("Fixed points: 0")


if __name__ == "__main__":
    main()
