#!/usr/bin/env python3
"""Compare all dyadic inputs in the Lean files with the pinned local fold computation.

Usage: python3.12 -I replay_inputs.py /path/to/PR269/evidence/hodgkin-huxley-fold-of-cycles/bigdog69-lab-2/run.py
This executes the local verification portion of a single SHA-256-pinned source.
The added callback lines only observe intermediate results. This is
a reproducibility test, not a proof that the ODE enclosures are sound.
"""
import hashlib
from pathlib import Path
import re
import sys

PIN = "d0e0b5199a6638626799c7fdf316fa3b79fe7e08b3fa9673f723615ce6988278"
ROOT = Path(__file__).resolve().parent


def check(good, what):
    if not good:
        raise ValueError(what)


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


seen = set()


def check_rows(G, Y):
    rows = [(int(y), int(g, 16)) for y, g in
            re.findall(r"^  \(([0-9]+), (0x[0-9a-f]+)\)", read("HHRows.lean"), re.M)]
    check(len(G) == len(Y) == len(rows) == 383, "row count")
    for i, (gg, yy, (y, g)) in enumerate(zip(G, Y, rows, strict=True)):
        check(y == yy, f"residual {i}")
        check(len(gg) == 383, f"column count {i}")
        for j, cell in enumerate(gg):
            check((g & 0xffffffff) == cell, f"matrix entry {i},{j}")
            g >>= 32
        check(not g, f"high padding {i}")
    print(f"PASS all 383 rows. Maximum G row sum {max(map(sum,G))}, maximum Y {max(Y)}")
    seen.add("rows")


def check_spectrum(M, v, w, q):
    data = {f"m{i}{j}": x for i, row in enumerate(M) for j, x in enumerate(row)}
    data.update({f"v{i}": x for i, x in enumerate(v)})
    for k, vec in (("w", w), ("q", q)):
        data.update({f"{k}{i}": x[0] for i, x in enumerate(vec)})
    bounds = {name: (int(lo), int(hi)) for name, lo, hi in re.findall(
        r"^  (\w+) : Box \([Mvqw] [0-2](?: [0-2])?\) \((-?\d+)/2\^128\) \((-?\d+)/2\^128\)",
        read("HHSpectral.lean"), re.M)}
    check(len(data) == len(bounds) == 18 and data.keys() == bounds.keys(), "spectrum coverage")
    for key, (c, r) in data.items():
        if not key.startswith("v"):
            r += 1 << 94  # exact 2^-34 padding in 2^-128 units
        check((c-r, c+r) == bounds[key], f"dyadic endpoint {key}")
    print("PASS 18 dyadic boxes, including the documented 2^-34 propagation padding")
    seen.add("spectrum")


def check_raw(R, colc, F, arcs, A):

    def encode(j, c, r):
        check(0 <= j < 383 and abs(c) < 2**150 and r >= 0, "sparse format")
        return j + 512*(c < 0) + 1024*abs(c) + (r << 160)

    def parse(s):
        return [int(t, 16) for t in s.split(",") if t.strip()]

    base = read("HHRawBase.lean")
    f0 = parse(base.split("def f0 : Sparse := [")[1].split("]")[0])
    check(f0 == [encode(j, c, r) for j, (c, r) in enumerate(F)], "raw residual")
    check(len(colc) == 383, "matrix shape")
    columns = [parse(t) for t in re.findall(r"^  \[([0-9a-fx,]*)\]", base, re.M)]
    check(len(columns) == 383, "sparse column shape")
    for j, parts in enumerate(colc):
        entries = [encode(o + k, c, r) for o, cc, rr in parts
                   for k, (c, r) in enumerate(zip(cc, rr, strict=True)) if c or r]
        check(entries == columns[j], f"raw column {j}")
    indices = []
    for offset in range(0, 383, 4):
        file = ROOT / f"HHRaw{offset}.lean"
        for j, words in re.findall(r"^def r(\d+) : Nat := (0x[0-9a-f]+)", read(file.name), re.M):
            row = R[int(j)]
            check(len(row) == 383 and all(abs(x) < 2**148 for x in row), "row bounds")
            check(int(words, 16) == sum((abs(v)*2+(v<0)) << (149*k)
                                      for k,v in enumerate(row)), f"R row {j}")
            indices.append(int(j))
    check(indices == list(range(383)), "R row coverage")
    print(f"PASS raw residual and {sum(map(len,columns))} sparse entries, {len(indices)} R rows")
    seen.add("raw")
    analytic = ROOT.parent / "analytic"
    if (analytic / "HHFoldJetData.lean").is_file():
        from runpy import run_path
        module = run_path(str(analytic / "jet_panels.py"))
        tables = module["tables"]
        expected = list(tables(arcs, A.nodes8))
        actual = re.findall(r"^  \((0x[0-9a-f]+),(0x[0-9a-f]+)\)",
                            (analytic / "HHFoldJetData.lean").read_text(), re.M)
        check(actual == expected and len(actual) == 49, "jet panel table")
        print("PASS 48 arc derivative panels and the final propagated enclosure")
        seen.add("jets")
        expected = list(module["mixed"](arcs, A.nodes8))
        actual = re.findall(r"^  \((0x[0-9a-f]+),(0x[0-9a-f]+)\)",
                            (analytic / "HHFoldMixed.lean").read_text(), re.M)
        check(actual == expected and len(actual) == 48, "mixed panel table")
        print("PASS 48 mixed derivative and tangent panels")
        seen.add("mixed")


def check_center(a):
    packed = a.nodes[0][:3] + [a.Jc] + a.nodes[0][3:] + sum(a.nodes[1:], [])
    text = read("HHStart.lean").split("def trialNums : List ℤ := [")[1].split("]")[0]
    nums = [int(x) for x in text.split(",")]
    check(packed == nums and len(nums) == 383, "trial center")
    print("PASS all 383 trial coordinates")
    seen.add("center")


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    raw = Path(sys.argv[1]).read_bytes()
    check(hashlib.sha256(raw).hexdigest() == PIN, "Need run.py at d61b77ffe1453ab471ed62745f45f6ea967c1d70")
    source = raw.decode("utf-8")
    source = source[source.index("def verify_local_fold():"):source.index("def verify_saddles():")]
    for line, callback in [
        ("        A.r = r", "        check_raw(R, colc, F, arcs, A)"),
        ("        return Y, e, worst, th", "        check_rows(G, Y)"),
        ("        return tr, l, a, b", "        check_spectrum(Mx, v0, w, q)"),
        ("        arcs,n,gate=fold_box(A)", "        check_center(A)"),
    ]:
        check(source.count(line) == 1, "extraction hook")
        source = source.replace(line, callback + "\n" + line)
    env = {"check_raw": check_raw, "check_rows": check_rows, "check_spectrum": check_spectrum, "check_center": check_center}
    exec(compile(source, "<pinned local fold>", "exec"), env)
    env["verify_local_fold"]()
    check({"raw", "jets", "mixed", "rows", "spectrum", "center"} == seen, "all hooks")
    print("PASS input data comparisons")


if __name__ == "__main__":
    main()
