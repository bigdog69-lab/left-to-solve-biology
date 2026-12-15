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

    def valid(rows, quotas, s, d):
        # Both square cases may use horizontal/vertical reflections. Only
        # the nonstraight mode uses transposition for top-row selection.
        if s:
            if not rows.count(0) == 1:
                return False
            if rows[0] > min(rows[-1],reverse[rows[0]],reverse[rows[-1]]):
                return False
        elif rows[0] != min(x[0] for x in profiles(rows)):
            return False
        if rows[0] not in intervals or rows[0]>reverse[rows[0]]:return False
        left = right = blank = False
        prev = diagonal = 0
        turns = [0,0]
        for i,y in enumerate(rows):
            if y==0:
                if i in (0,4) or blank or not s or not (left or right or prev.bit_count()==1):
                    return False
                blank = True
                continue
            if y not in intervals:return False
            L,R=(y&-y).bit_length()-1,y.bit_length()-1
            if i:
                if (L<l if left else L>l) or (R>r if right else R<r):
                    return False
                if not rows[i-1]:
                    if (prev&y).bit_count()!=1:return False
                    turns[((prev & y).bit_length() - 1 + i - 1) % 2]+=1
                elif not prev&y:
                    if s or not ((L==r+1 and left and not right) or (R==l-1 and right and not left)):
                        return False
                    diagonal+=1
                    turns[(r if L==r+1 else l) % 2 ^ (i%2)]+=1
                else:
                    collision = (L<l==r<R or l<L==R<r)
                    colors=[]
                    if L!=l:colors.append((l%2 if L<l else 1-L%2) ^ (i%2))
                    if R!=r:colors.append((r%2 if R>r else 1-R%2) ^ (i%2))
                    if collision:assert len(set(colors))==1
                    for color in colors[:1] if collision else colors:turns[color]+=1
            l,r,prev=L,R,y
            left |= l==0
            right |= r==4
            if not s:
                k=rows[0].bit_length()-1
                if i>=4-k and not (left and right):return False
                if i<=k and ((left and l>0) or (right and r<4)):return False
        return left and right and all(t>=v for t,v in zip(turns,quotas)) and diagonal==d

    def marks(h, candidates, q, even=0):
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
        if E <= 7 + q:
            assert S + D <= 1 and J <= S + D
            mode = D + 2*S
            rows = tuple((h >> (9 + 8*i)) & 31 for i in range(5))
            assert any(valid(x, (even,q-even), S, D) for x in profiles(rows)), (rows, q, S, D, list(profiles(rows)))
            modes[mode] += 1
        # All subsets with minimum grid distance three.
        while candidates:
            p = candidates & -candidates
            candidates -= p
            n = near(p)
            marks(h ^ p, candidates & ~(n | near(n)), q + 1, even+((p.bit_length()-1)%2 == ((p.bit_length()-1)//8)%2))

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

    assert (cores,tested,modes)==(19010,349477,[178400,4608,6628])
    return cores, tested, modes
