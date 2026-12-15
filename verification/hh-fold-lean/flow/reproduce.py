"""Compare generated Lean constants against a replay of the pinned #269 code.

Run python reproduce.py RUN_PY SOURCE_DIRECTORIES... . Every directory is
searched directly for the named Lean modules. Imports are never executed.
The generated comparison files are temporary, and sources are left intact.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import re

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from all_data import visit
from gather import render
from mkTables import group, packed
from mixed_data import mixed
from package import generate


def replay(src, dirs):
    def read(name):
        for root in dirs:
            path = root / (name + ".lean")
            if path.is_file():
                return path.read_text()
        raise FileNotFoundError(name + ".lean")

    def same(name, expected):
        if read(name) != expected:
            raise ValueError(f"file differs: {name}.lean")

    def check_rows(name, values):
        actual = [(int(x), int(y)) for x, y in
                  re.findall(r"⟨(-?[0-9]+),(-?[0-9]+)⟩", read(name))]
        if actual != [tuple(v) for v in values]:
            raise ValueError(f"intervals differ: {name}.lean")

    def endpoints(row, c):
        return [[x - r, x + r] for x, r in (q[c] for q in row)]

    def encoded(rows, c, P):
        value = 0
        for row in reversed(rows):
            for pair in reversed(endpoints(row, c)):
                for x in reversed(pair):
                    if not -2**(P+15) <= x < 2**(P+15):
                        raise OverflowError("packed dyadic endpoint")
                    value = (value << (P+16)) + x + 2**(P+15)
        return hex(value)

    mesh = [[] for _ in range(48)]
    packets = {str(P): [[[] for _ in range(m)] for _ in range(48)]
               for P, m in ((128, 12), (192, 2))}

    def collect(P, k, n, rows):
        a, b = rows
        table = a["S"] + [b["S"][-1]]
        out = [[tuple(map(sum, zip(*(r[i][c] for r in table))))
                for c in range(len(a["J"]))] for i in range(4)]
        for c, column in enumerate(packets[str(P)][k]):
            column.append([a["hn"], encoded([b["x"]], c, P),
                           encoded(table, c, P), encoded([out], c, P)])
        if P != 128:
            return
        mesh[k].append([a["hn"], a["hq"], endpoints(b["x"], 0),
                        endpoints(a["x"], 0)[0], endpoints(out, 0)[0],
                        [endpoints(r, 0) for r in table], endpoints(out, 0)])
        if k == n == 0:
            same("HHMixedFirst", mixed(rows))
            for r, short, full in ((a, "HHTrialData", "HHRateStart"),
                                   (b, "HHTrialRem", "HHRateWideExtended")):
                values = [x[i][0] for i in range(4) for x in r["S"]]
                values.extend(x for g in r["g"] for x in g[:r["N"]])
                check_rows(short, values + [r["J"][0]])
                check_rows(full, [x for g in r["g"] for x in g])

    counts = visit(src, collect)
    same("HHMeshData", render(mesh))
    for i in range(4):
        same(f"HHMeshTable{i}", group(mesh, i))
    terminal = mesh[-1][-1]
    if re.findall(r"0x[0-9a-f]+", read("HHMeshChain")) != [
            packed(terminal[5]), packed([terminal[6]])]:
        raise ValueError("terminal mesh packet differs")
    with TemporaryDirectory() as tmp:
        generate(Path(tmp), packets)
        for path in Path(tmp).glob("*.lean"):
            same(path.stem, path.read_text())
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="pinned run.py")
    parser.add_argument("dirs", nargs="+", type=Path, help="folders with the Lean modules")
    args = parser.parse_args()
    a, b = replay(args.source, args.dirs)
    print(f"PASS {a} mixed and {b} center steps, mesh, initial tables and rates")
