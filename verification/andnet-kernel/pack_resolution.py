#!/usr/bin/env python3
"""Prepare new Lean proofs from DIMACS CNF and a textual ordered RUP/LRAT trace.

Optional search aid. Replay of existing proofs never calls this file.
Use the exact CNF passed to the solver, with a single clause per line.
For example, using CaDiCaL 2.1.2:

    cadical -q --plain --lrat --no-binary case.cnf case.lrat
    python3 -I pack_resolution.py case.cnf case.lrat CaseName new-directory
    cd new-directory
    python3 -I replay.py CaseNameUnsat

Add --compact to use sparse mask literals and the optimized checker.
It requires QuickResolution.lean and SparseMask.lean beside this script.
The optional compressed syntax emits ordinary natural number literals.

The output proves that no assignment can satisfy every seed. Proving that
a hypothesized network supplies those seeds is a separate formal obligation.
Variables are ranked by increasing original ID, starting at zero.
Seed indices begin at zero and preserve CNF file order. Out-of-range indices
repeat seed zero. The search is untrusted. Lean checks every seed comparison,
every resolution step and the final contradiction via Resolution.lean.
"""
import argparse
import json
from pathlib import Path
import re
import shutil


def load_inputs(cnf, lrat):
    rows = {}
    count = None
    with cnf.open() as f:
        for line in f:
            parts = line.split()
            if not parts or parts[0] == "c":
                continue
            if parts[:2] == ["p", "cnf"]:
                count = int(parts[3])
                continue
            clause = [int(x) for x in parts]
            if clause[-1] != 0 or 0 in clause[:-1]:
                raise ValueError("one zero-terminated clause per line required")
            rows[len(rows) + 1] = frozenset(clause[:-1])
    if not rows or count != len(rows):
        raise ValueError("check the DIMACS header and clause count")
    steps = {}
    with lrat.open() as f:
        for line in f:
            parts = line.split()
            if not parts or parts[0] == "c" or parts[1] == "d":
                continue
            values = list(map(int, parts))
            idx = values[0]
            end = values.index(0)
            if idx <= len(rows) or idx in steps or values[-1] != 0:
                raise ValueError(f"invalid LRAT line at {idx}")
            steps[idx] = frozenset(values[1:end]), values[end+1:-1]
            if end == 1:
                break
    if not steps or steps[idx][0]:
        raise ValueError("trace must end in an empty clause")
    keep = {idx}
    for i in reversed(steps):
        if i in keep:
            for parent in steps[i][1]:
                if parent <= 0 or parent >= i:
                    raise ValueError(f"only positive ordered RUP hints supported at {i}")
                keep.add(parent)
    return rows, {i: steps[i] for i in steps if i in keep}


def resolve(active, target, hints):
    """Backtrack from the unit-propagation conflict. Keep stronger clauses."""
    assumptions, trail = set(target), []
    for parent in hints:
        free = active[parent] - assumptions
        if not free:
            root = parent
            break
        if len(free) != 1:
            raise ValueError(f"non-unit propagation at clause {parent}")
        pivot, = free
        assumptions.add(-pivot)
        trail.append((parent, -pivot))
    else:
        raise ValueError("no conflict in RUP trace")
    clause = set(active[root])
    actions = []
    for parent, pivot in reversed(trail):
        if pivot in clause:
            clause.remove(pivot)
            clause.update(active[parent] - {-pivot})
            actions.append((parent, pivot))
    if not clause <= target:
        raise ValueError("resolution did not yield a subclause of the target")
    return root, actions, frozenset(clause)


def encode(active, steps):
    original = sorted({abs(x) for row in active.values() for x in row})
    ranks = {a: i for i, a in enumerate(original)}
    if len(ranks) > 32768:
        raise ValueError("16-bit pivot overflow. Split the instance or first trim the CNF.")

    def bit(x):
        return 2 * ranks[abs(x)] + (x > 0)

    def mask(row):
        return sum(1 << bit(x) for x in row)

    # Row 0 is the two-literal tautology. A resolution sequence reads at
    # most 96 instructions in a row so that kernel reduction stays bounded.
    cells = [3] + [mask(c) for c in active.values()]
    records = [2*i for i in range(len(active))]
    row = {i: i for i in active}
    binary = 0
    for i, (target, hints) in steps.items():
        root, actions, active[i] = resolve(active, target, hints)
        pos = row[root]
        value = cells[pos]
        for off in range(0, max(1, len(actions)), 96):
            seq = actions[off:off+96]
            rec = 1 | (len(seq) << 1) | (pos << 16)
            for j, (parent, pivot) in enumerate(seq):
                p, a = bit(pivot), row[parent]
                value = (value ^ (1 << p)) | (cells[a] ^ (1 << (p ^ 1)))
                rec |= (a | (p << 18)) << (34*(j+1))
            binary += len(seq)
            pos = len(cells)
            if pos >= 262144:
                raise ValueError("18-bit reference overflow. Split the instance or trim the trace.")
            cells.append(value)
            records.append(rec)
        row[i] = pos
        if value != mask(active[i]):
            raise ValueError(f"packed resolution mismatch at row {i}")
    if cells[-1] != 0:
        raise ValueError("final clause is nonempty")
    return original, cells, records, binary


def binary_tree(names, split):
    if len(names) == 1:
        return names[0][1]
    j = len(names)//2
    a = binary_tree(names[:j], split)
    b = binary_tree(names[j:], split)
    return f"({split(names[j][0])} {a} {b})"


def sparse(w):
    z, k = 0, 0
    while w:
        low = w & -w
        z |= low.bit_length() << k
        k += 16
        w ^= low
    return f'(sparseMask 0x{z:x})'


def write_sources(out, name, width, seeds, cells, records, compact):
    ns = name + "SAT"

    def emit(mod, imports, body, header=""):
        lines = [f"import {s}" for s in imports]
        lines += [f"namespace {ns}", "open Resolution", "set_option maxHeartbeats 0",
                  "set_option maxRecDepth 8192", header, *body, f"end {ns}", ""]
        (out/(mod+".lean")).write_text("\n".join(lines), encoding="utf-8")

    slots = 1
    if compact:
        if width > 65535:
            raise ValueError("compact mask positions must fit in 16 bits")
        bits, cap, volume = 40000, 800, 25000000
        selector, unpack = "ResolutionFast.select", "ResolutionFast.unpack"
        modules, checkpoint = ["QuickResolution", "SparseMask"], "ResolutionFast.verified"
    else:
        bits, cap, volume = 20000, 400, 6000000
        selector, unpack = "fork", "piece"
        modules, checkpoint = ["Resolution"], "checkpoint"
    while 2*width*slots <= bits:
        slots *= 2
    chunk = max(8, min(cap, volume//(width*slots)))
    leaves, parts = [], []
    branch = lambda mid: f"{selector} {mid}"
    for j in range(0, len(cells), chunk*slots):
        waves, body = [], []
        for i in range(j, min(len(cells), j+chunk*slots), slots):
            word = sum(x << (width*k) for k, x in enumerate(cells[i:i+slots]))
            encoded = sparse(word) if compact else f"0x{word:x}"
            body.append(f"def w{i} : DB := {unpack} {encoded} {width} {slots-1}")
            waves.append((i, f"w{i}"))
        body += [f"def part{j} : DB := " + binary_tree(waves, branch), "end"]
        mod = name+"Mask"+str(len(parts))
        emit(mod, modules, body, "noncomputable section")
        parts.append(mod)
        leaves.append((j, f"part{j}"))
    emit(name+"Seeds", parts, [
        "def db : DB := " + binary_tree(leaves, branch),
        f"def seeds (i : Nat) := if i < {seeds} then db (i+1) else db 1", "end"
    ], "noncomputable section")

    blocks = []
    start = 1
    while start <= len(records):
        end, cost, seq = start, 0, []
        while end <= len(records) and cost < 1050 and len(seq) < 128:
            item = records[end-1]
            seq.append(f"0x{item:x}")
            cost += item.bit_length()//34 + 4
            end += 1
        text = f"theorem b{start} : Span seeds db {start} {end} :=\n"
        text += f"  {checkpoint} seeds db {start} {end} [" + ",\n    ".join(seq)
        text += "] (by decide) (by decide) (by decide +kernel)\n"
        blocks.append((start, end, text))
        start = end
    fuse = lambda xs: binary_tree(xs, lambda _: "fuse")
    shards = []
    for j in range(0, len(blocks), 11):
        group = blocks[j:j+11]
        mod = name+"Proof"+str(len(shards))
        title = f"theorem {mod} : Span seeds db {group[0][0]} {group[-1][1]} :=\n  "
        body = [s for _, _, s in group] + [title + fuse([(k, f"b{k}") for k, _, _ in group])]
        emit(mod, [name+"Seeds"], body)
        shards.append((j, mod))
    end = len(records)
    emit(name+"Unsat", [mod for _, mod in shards], [
        f"theorem all : Span seeds db 1 {end+1} :=\n  " + fuse(shards),
        "theorem unsat (t : Nat → Bool) (h : ∀ i, Yes t (seeds i)) : False :=",
        f"  Resolution.contradiction (k := {end}) all (by decide +kernel) (by decide +kernel) t h"
    ])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cnf", type=Path)
    ap.add_argument("lrat", type=Path)
    ap.add_argument("name", help="capitalized namespace prefix")
    ap.add_argument("output", type=Path, help="fresh output directory")
    ap.add_argument("--compact", action="store_true", help="sparse masks and faster kernel checks")
    a = ap.parse_args()
    if not re.fullmatch("[A-Z][A-Za-z0-9_]*", a.name):
        ap.error("expected a capitalized Lean module prefix")
    rows, steps = load_inputs(a.cnf, a.lrat)
    seeds = len(rows)
    original, cells, records, count = encode(rows, steps)
    del rows, steps
    a.output.mkdir(parents=True, exist_ok=False)
    files = ["Resolution.lean", "replay.py"]
    if a.compact:
        files += ["QuickResolution.lean", "SparseMask.lean"]
    for path in files:
        shutil.copy2(Path(__file__).with_name(path), a.output/path)
    write_sources(a.output, a.name, max(2, len(original)*2), seeds, cells, records, a.compact)
    (a.output/"variables.json").write_text(json.dumps(original)+"\n")
    print(f"{seeds} seeds, {len(original)} variables, {count} binary resolutions")
    print(f"Check in the output directory with python3 -I replay.py {a.name}Unsat")


if __name__ == "__main__":
    main()
