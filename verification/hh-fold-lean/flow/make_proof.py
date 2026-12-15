"""Generate a proof for all 1,035 local integrations in the pinned HH certificate.

The generated Lean files contain only integer data, proof terms and invocations
of the kernel's decision procedure. Neither the generator nor the original
integer verifier contributes axioms to the result.
"""
import argparse
import importlib.util
import sys
from pathlib import Path


def module(name):
    loc = Path(__file__).resolve().with_name(name + '.py')
    spec = importlib.util.spec_from_file_location(name, loc)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


sys.modules["fastend"] = module("fastend")
rate = module("ratewitness")
vector_step = module("vector_step")


def strip(P, rows):
    columns = range(2 if P == 192 else 12)
    def coordinate(i):
        return "sample [" + ",\n    ".join(
            rate.series(P, [row[i][j] for row in rows]) for j in columns) + "]"
    return "⟨" + ",\n    ".join(coordinate(i) for i in range(4)) + "⟩"


def tag(P, k, n):
    return f"HHRun{P}K{k}N{n}"


def step(P, k, n, records):
    if P == 128:
        return vector_step.step(P, k, n, records, rate)
    if P != 192:
        raise ValueError(P)
    name = tag(P, k, n)
    hn = records[0]["hn"]
    # Range is checked in Lean. This decision only chooses between
    # two proved checkers for the same coefficient enclosure.
    weights = (max(abs(c), r) * i * (i-1)
               for row in records[1]['g'] for i,(c,r) in enumerate(row))
    wide = max(weights) > 2**230
    checker = "HHBatchWide" if wide else "HHBatchPacked"
    lines = ["import HHVerifiedBatch", "import " + checker, "", f"namespace {name}",
             "open HHBatch HHMixed HHQ", "set_option maxHeartbeats 100000000",
             "set_option maxRecDepth 65536"]
    for pre, rec in zip(("init", "tube"), records, strict=True):
        v, r = rec["x"][0][0]
        N = rec["N"]
        w = rate.build(P, v-r, v+r, N+2)
        failures = rate.validate(w, rec['g'])
        if failures:
            raise ValueError((P, k, n, pre, failures[:4]))
        lines += [f"def {pre}S : Strip := {strip(P, rec['S'])}",
                  f"def {pre}G : Rates := {rate.target(P, rec['g'])}"]
        lines += rate.display(P, w, pre)
        lines += [f"theorem {pre}Rates : {pre}Witness.check {P} {N+2} ({pre}S.u 0 0) {pre}G = true := by",
                  "  decide +kernel"]
        a = f"{pre}S.center"
        check = "packedWide" if wide and pre == "tube" else "packed"
        lines += [f"theorem {pre}Ok0 : {check} {a} {P} {hn} 32768 {N} curC {pre}G = true := by",
                  "  decide +kernel",
                  f"theorem {pre}Proof0 : Proved {a} {P} {hn} 32768 {N} curC := by",
                  f"  exact HHBatch.{check}_proved (by decide) (by decide) (by decide)" +
                  f" {pre}Rates {pre}Ok0"]
    lines += [f"theorem link : linkC initS.center tubeS.center {k} {n} {hn} = true := by decide +kernel",
              f"theorem verified : Center {k} {n} := certifyC initProof0 tubeProof0 link"]
    lines += ["#print axioms verified", f"end {name}", ""]
    return "\n".join(lines)


def assemble(out, counts):
    for k in range(48):
        lengths = [counts[P,k] for P in (192,128)]
        if lengths[0] != 2 * lengths[1] or not lengths[1]:
            raise ValueError(("missing steps", k, lengths))
        imports = ["import " + tag(P,k,n) for P in (192,128) for n in range(counts[P,k])]
        lines = imports + ["open HHBatch HHJoint", f"theorem HHRun.node{k} : Node {k} := by", "  constructor"]
        for P, expr in [(192, f"pairRows {k} false"), (128, f"quadRows {k} 1 (false,false)")]:
            lines += ["  · intro n hn", f"    have e : ({expr}).length = {counts[P,k]} := by decide +kernel",
                      "    rw [e] at hn", "    interval_cases n"]
            lines += [f"    · exact {tag(P,k,i)}.verified" for i in range(counts[P,k])]
        (out / f"HHNode{k}.lean").write_text("\n".join(lines) + "\n")
    lines = [f"import HHNode{k}" for k in range(48)] + [
        "", "theorem HHRun.fold : HHFold.Target := by", "  apply HHBatch.close",
        "  intro k hk", "  interval_cases k"]
    lines += [f"  · exact HHRun.node{k}" for k in range(48)]
    lines += ["", "#print axioms HHRun.fold"]
    (out / "HHComplete.lean").write_text("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='run.py from #269 at d61b77f')
    parser.add_argument('output', type=Path, help='new directory for generated Lean sources')
    args = parser.parse_args()
    args.output.mkdir(parents=True)
    counts = {(P,k):0 for P in (128,192) for k in range(48)}
    def receive(P,k,n,records):
        if n != counts[P,k]:
            raise ValueError(("order", P,k,n))
        if n == 0:
            print(P, "node", k, flush=True)
        text = step(P,k,n,records)
        (args.output / (tag(P,k,n) + ".lean")).write_text(text)
        counts[P,k] += 1
    print(module("all_data").visit(args.source, receive), flush=True)
    assemble(args.output, counts)
    from hashlib import sha256
    hashes = [f"{sha256(p.read_bytes()).hexdigest()}  {p.name}" for p in sorted(args.output.glob("HH*.lean"))]
    if hashes != Path(__file__).with_name("generated.sha256").read_text().splitlines():
        raise ValueError("generated proof source digest mismatch")
    print(f"Confirmed {len(hashes)} generated Lean sources against the pinned manifest.")


if __name__ == "__main__":
    main()
