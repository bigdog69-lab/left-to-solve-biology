"""Generate dyadic jet recurrence data from fold_box and A.nodes8 data."""


O = 2**128
ZERO = (0, 0)


def dot(a, b):
    c = sum(x*y for (x, p), (y, q) in zip(a, b, strict=True))
    r = sum(abs(x)*q + p*abs(y) + p*q for (x, p), (y, q) in zip(a, b, strict=True))
    return c//O, r//O + 2


def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def pack(x):
    out = 0
    for i, (c, r) in enumerate(sum(x, [])):
        if not (abs(c) < 2**159 and 0 <= r < 2**160):
            raise ValueError('invalid ball')
        out += ((abs(c)*2 + (c < 0)) + (r << 160)) << (320*i)
    return hex(out)


def tables(arcs, nodes8):
    x = [[(O*int(i == j+1), 0) for j in range(5)] for i in range(4)]
    for k, (a, b) in enumerate(arcs):
        vv = [(v, 68719476737) for v in nodes8[k][3+(k != 0):]]
        if k == 0:
            vv[2] = (O, 0)
        coeff = [([ZERO] if k == 0 else []) + r + [dot(s[:-1], vv)]
                 for r, s in zip(a, b, strict=True)]
        if k == 47:
            coeff.insert(0, [ZERO]*6)
        yield pack(coeff), pack(x)
        x = [[add(dot(r[:4], col), r[j+1] if j >= 3 else ZERO)
              for j, col in enumerate(zip(*x, strict=True))] for r in coeff]
    yield '0x0', pack(x)


def mixed(arcs, nodes8):
    for k, (_, b) in enumerate(arcs):
        vv = [(v, 68719476737) for v in nodes8[k][3+(k != 0):]]
        if k == 0:
            vv[2] = (O, 0)
            vv.insert(0, ZERO)
        coeff = [([ZERO] if k == 0 else []) + s[:-1] + [ZERO]*2 for s in b]
        if k == 47:
            coeff.insert(0, [ZERO]*6)
        yield pack(coeff), pack([[v] + [ZERO]*4 for v in vv])
