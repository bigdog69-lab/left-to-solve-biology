"""Exhaustive 5-by-5 verification of the square identities and orientations."""


def square_controls():
    intervals = tuple((2 << r) - (1 << l) for l in range(5) for r in range(l, 5))
    # Use one byte per row, with an unused row and column on each side.
    def near(a):
        return (a << 1) | (a >> 1) | (a << 8) | (a >> 8)

    def profiles(rows):
        cols = tuple(sum(((r >> x) & 1) << y for y, r in enumerate(rows)) for x in range(5))
        for a in (rows, cols):
            for b in (a, a[::-1]):
                yield b
                yield tuple(reverse[x] for x in b)

    def valid(rows, mode, top, number):
        if mode == 0 and rows[0] != top:
            return False
        if mode == 1 and (rows[0] != 1 or rows[1] % 4 != 2):
            return False
        if mode == 2 and (rows[0] not in (1, 2, 4) or rows[1] or not rows[0] & rows[2]):
            return False
        left, right = mode == 1, False
        turns = (0, 2, 1)[mode]
        for i in range(mode, 5):
            y = rows[i]
            if y not in intervals:
                return False
            l, r = y & -y, y.bit_length()
            if i > mode:
                if not rows[i-1] & y:
                    return False
                if (l < old_l if left else l > old_l) or (r > old_r if right else r < old_r):
                    return False
                turns += (l != old_l) + (r != old_r)
            left |= l == 1
            right |= r == 5
            old_l, old_r = l, r
        return left and right and number == turns

    def marks(h, candidates, q):
        nonlocal tested
        tested += 1
        l, r, u, d = h << 1, h >> 1, h << 8, h >> 8
        two = (l & r) | (u & d) | ((l | r) & (u | d))
        three = (l & r & (u | d)) | (u & d & (l | r))
        opposite = (l & r) | (u & d)
        assert not three & ~h
        X = (two & ~h).bit_count()
        S = (opposite & ~h).bit_count()
        J = (h & ~(l | r | u | d)).bit_count()
        T = (h & opposite & ~three).bit_count()
        E = 20 - (h & ~(l & r & u & d)).bit_count()
        a, b, c, d = h, l, u, h << 9
        D = ((a & d & ~(b | c)) | (b & c & ~(a | d))).bit_count()
        c3 = (((a & b & (c ^ d)) | (c & d & (a ^ b)))).bit_count()
        c1 = (((a ^ b) & ~(c | d)) | ((c ^ d) & ~(a | b))).bit_count()
        assert (a & b & c & d).bit_count() == h.bit_count() - 9 + S + D
        assert X >= q + D and J <= S + D and c3 == X - S - 2*D
        assert E == c1 + 2*D + T - J == 4 + X + 2*D + 3*S + T - J
        assert E >= 4 + q + 2*(S + D)
        if E <= 6 + q:
            assert S + D <= 1 and J == S + D
            mode = D + 2*S
            rows = tuple((h >> (9 + 8*i)) & 31 for i in range(5))
            top = min(x[0] for x in profiles(rows))
            assert any(valid(x, mode, top, X) for x in profiles(rows))
            modes[mode] += 1
        # All subsets with minimum grid distance three.
        while candidates:
            p = candidates & -candidates
            candidates -= p
            n = near(p)
            marks(h ^ p, candidates & ~(n | near(n)), q + 1)

    def build(rows, used, closed, core):
        nonlocal cores
        if len(rows) == 5:
            if used != 31:
                return
            cores += 1
            a, b, c, d = core << 1, core >> 1, core << 8, core >> 8
            two = (a & b) | (c & d) | ((a | b) & (c | d))
            three = (a & b & (c | d)) | (c & d & (a | b))
            marks(core, core & two & ~three, 0)
            return
        for r in intervals:
            if (rows and not rows[-1] & r) or closed & r:
                continue
            build(rows + (r,), used | r, used & ~r, core | (r << (9 + 8*len(rows))))

    reverse = [int(format(i, '05b')[::-1], 2) for i in range(32)]
    cores = tested = 0
    modes = [0, 0, 0]
    build((), 0, 0, 0)
    assert (cores, tested, modes) == (19010, 349477, [92696, 704, 1252])
    return cores, tested, modes


if __name__ == '__main__':
    print(square_controls())
