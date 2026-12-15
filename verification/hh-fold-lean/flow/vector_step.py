"""Build one packed microstep proof, including all required directions."""


def strip(P, rows):
    def encode(series):
        z = 0
        for c, r in reversed(series):
            if not (-2**239 <= c < 2**239 and 0 <= r < 2**240):
                raise OverflowError("invalid packed center or radius")
            z = (z << 480) + (r << 240) + c + 2**239
        return hex(z)

    def coordinate(i):
        cols = range(2 if P == 192 else 12)
        vals = [encode([row[i][j] for row in rows]) for j in cols]
        return "(fun j => ([" + ",\n    ".join(vals) + "] : List ℕ)[j]?.getD 0)"
    return "⟨" + ",\n    ".join(coordinate(i) for i in range(4)) + "⟩"


def step(P, k, n, records, rate):
    name = f"HHRun{P}K{k}N{n}"
    center = P == 192
    hn = records[0]["hn"]
    lines = ["import HHBatchVector", "import HHVerifiedBatch", "", f"namespace {name}",
             "open HHBatch HHMixed HHQ", "set_option maxHeartbeats 100000000",
             "set_option maxRecDepth 65536"]
    for pre, rec in zip(("init", "tube"), records, strict=True):
        v, r = rec["x"][0][0]
        N = rec["N"]
        w = rate.build(P, v-r, v+r, N+2)
        failures = rate.validate(w, rec["g"])
        if failures:
            raise ValueError((P, k, n, pre, failures[:4]))
        lines += [f"def {pre}S : Wide := {strip(P, rec['S'])}",
                  f"def {pre}G : Rates := {rate.target(P, rec['g'])}"]
        lines += rate.display(P, w, pre)
        lines += [f"theorem {pre}Rates : {pre}Witness.check {P} {N+2} "
                  f"({pre}S.strip.u 0 0) {pre}G = true := by decide +kernel"]
    if center:
        lines += [
            f"theorem valid : (vector initS 192 0 {hn} 32768 35 curC initG &&",
            f"    vector tubeS 192 0 {hn} 32768 36 curC tubeG &&",
            f"    linkC (initS.tbl 192 0) (tubeS.tbl 192 0) {k} {n} {hn}) = true := by decide +kernel",
            f"theorem verified : Center {k} {n} := by",
            "  have h := valid",
            "  simp only [Bool.and_eq_true] at h",
            "  exact certifyC",
            "    (vector_proved (by decide) (by decide) (by decide) (by decide) initRates h.1.1)",
            "    (vector_proved (by decide) (by decide) (by decide) (by decide) tubeRates h.1.2)",
            "    h.2"]
    else:
        js = "[1,2,3,4]" if k == 0 else "[0,1,2,3,4]"
        lines += [
            f"theorem valid : (({js} : List ℕ).all fun j =>",
            f"    vector initS 128 j {hn} 16384 24 (curD j) initG &&",
            f"    vector tubeS 128 j {hn} 16384 25 (curD j) tubeG &&",
            f"    linkD (initS.tbl 128 j) (tubeS.tbl 128 j) {k} {n} j {hn}) = true := by",
            "  decide +kernel",
            f"theorem verified : DStep {k} {n} := by",
            "  intro j hj ok",
            f"  have mem : j ∈ ({js} : List ℕ) := by",
            "    simp only [List.mem_cons,List.not_mem_nil]","    omega",
            "  have h := List.all_eq_true.mp valid j mem",
            "  simp only [Bool.and_eq_true] at h",
            "  exact certifyD",
            "    (vector_proved (by decide) (by decide) (by decide) (by decide) initRates h.1.1)",
            "    (vector_proved (by decide) (by decide) (by decide) (by decide) tubeRates h.1.2)",
            "    h.2"]
    lines += ["#print axioms verified", f"end {name}", ""]
    return "\n".join(lines)
