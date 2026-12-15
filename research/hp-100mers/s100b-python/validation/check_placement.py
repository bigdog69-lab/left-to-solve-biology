"""Exact placement controls loaded by verify.py."""
place = _module["place"]
SEQUENCE = "PPPHHPPHHHHPPHHHPHHPHHPHHHHPPPPPPPPHHHHHHPPHHHHHHPPPPPPPPPHPHHPHHHHHHHHHHHPPHHHPHHPHPPHPHHHPPPPPPHHH"
assert _module["SEQUENCE"] == SEQUENCE
SEED = "URRRDRUULLLURRRULLLURURDRUUURRRRDLDDDLUUULDDDDDDDDLDDRRUURRULLURRULLURRUUURDDDRUURDRDLDLDDDDDLUUUUU"
VECTORS = dict(U=1j, D=-1j, L=-1, R=1)


def walk(moves):
    assert isinstance(moves, str) and len(moves) == 99
    positions = [0j]
    for move in moves:
        positions.append(positions[-1] + VECTORS[move])
    assert len(set(positions)) == 100
    h = [i for i, kind in enumerate(SEQUENCE) if kind == "H"]
    score = sum(j > i+1 and abs(positions[j] - positions[i]) == 1
                for i in h for j in h)
    return {positions[i] for i in h}, score


def normalized(h):
    start = min(z.real for z in h) + 1j * min(z.imag for z in h)
    return {z - start for z in h}


def boards(h):
    for rot in (1, 1j, -1, -1j):
        for mirror in (False, True):
            s = normalized({(z.conjugate() if mirror else z)*rot for z in h})
            w, n = 1+int(max(z.real for z in s)), 1+int(max(z.imag for z in s))
            if w <= 11 and n <= 17:
                rows = [0] * n
                for z in s:
                    rows[int(z.imag)] |= 1 << int(z.real)
                yield rows, s
                yield [0]*(17-n) + [r << (11-w) for r in rows], s


def contains_segment(rows, a, b):
    # Independent direct walk search with no role or parity restrictions.
    # Failure of even this isolated substring excludes the complete chain.
    h = {x + y*1j for y, row in enumerate(rows) for x in range(11) if row >> x & 1}
    assert len(h) == 56 and SEQUENCE[a-1] == "H"
    used = set()

    def search(i, p):
        if i > b:
            return True
        for step in VECTORS.values():
            q = p + step
            if q in used or (q in h) != (SEQUENCE[i-1] == "H"):
                continue
            used.add(q)
            if search(i+1, q):
                return True
            used.remove(q)
        return False

    for p in h:
        used.add(p)
        if search(a+1, p):
            return True
        used.remove(p)
    return False


def main():
    good = bad = 0
    for seed, expected in [(SEED, 50), (SEED[:55] + SEED[55:59][::-1] + SEED[59:], 49)]:
        h, score = walk(seed)
        assert score == expected
        for rows, s in boards(h):
            h2, score2 = walk(place(rows))
            assert normalized(h2) == s and score2 == expected
            good += 1
    assert good >= 16
    for rows in (
        [1, 15, 30, 28, 60, 60, 60, 60, 62, 62, 62, 62, 30, 28, 4],
        [2, 14, 31, 31, 30, 30, 31, 31, 30, 30, 30, 30, 15, 12, 12],
        [1, 3, 14, 14, 62, 62, 62, 30, 30, 62, 62, 62, 62, 28, 16],
    ):
        assert not contains_segment(rows, 74, 91)
        for order in (rows, rows[::-1]):
            assert place(order + [0]*(17-len(order))) is None
            bad += 1
    assert place([]) is None and place([255] * 7) is None
    for malformed in ([-1], [2048], [0]*18):
        try:
            place(malformed)
        except ValueError:
            continue
        raise AssertionError("accepted malformed input")
    print(f"Verified {good} walks, {bad} impossible boards and input checks")


if __name__ == "__main__":
    main()
