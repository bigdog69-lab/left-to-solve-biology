"""Check the registered evidence and Lean entry files for Gerko's upper bound.

Run with no arguments to download the public artifacts. For offline use pass
--record <entry.json> --report <mechanical-report.json> --repo <source>.
This checks evidence and source-file integrity. It does not run the Lean kernel.
"""
from argparse import ArgumentParser
from hashlib import sha256
from json import loads
from pathlib import Path
from urllib.request import Request, urlopen

ID = "PALOMAR-2026-12-14-000041"
REPO = "agerko1729/hilbert-16-quadratic"
REV = "01071278ca1967fa0933a0a9ba58d9a193069f71"
BASE = "https://data.palomar-registry.org/"
EVIDENCE = "17f6648342fc748f237158f0e52d5ece428a8046696872b08ef903c0c262b9f0"
REPORT_SHA = "34a417273978492f19e03cc4fae4f1356b726c9afb6ca991f3f5969fb68c44a7"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read(local, url):
    if local is not None:
        return local.read_bytes()
    with urlopen(Request(url, headers={"User-Agent": "ResearchRecordChecker/1.0"}), timeout=60) as response:
        return response.read()


def main():
    parser = ArgumentParser(description=__doc__)
    for flag in ("record", "report", "repo"):
        parser.add_argument("--" + flag, type=Path)
    args = parser.parse_args()
    entry = loads(read(args.record, BASE + f"entries/{ID}-v1.json"))
    check(entry["id"] == ID and entry["version"] == 1, "entry or version changed")
    check(entry["status"] == "registered", "unexpected registry status")
    verify = entry["verification"]
    path = f"evidence/{ID}-v1/{EVIDENCE}/"
    check(verify["evidence_path"] == path, "evidence path changed")
    data = read(args.report, BASE + path + "mechanical-report.json")
    check(sha256(data).hexdigest() == verify["mechanical_report_sha256"] == REPORT_SHA,
          "mechanical report digest mismatch")
    report = loads(data)
    for obj in (entry, report):
        source = obj["source"]
        check(source["commit"] == REV and source["repository"] == REPO, "source mismatch")
    check(report["status"] == "pass" and not report["errors"], "report did not pass")
    cmp = report["comparator"]
    check("QuadraticODE.Palomar.bound" in cmp["theorem_names"], "nest theorem missing")
    check(set(cmp["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"},
          "unexpected permitted axioms")
    accepted = {item["name"] for item in report["kernel_attempts"]
                if item["status"] == "accepted" and item["exit_code"] == 0}
    check({"nanoda", "con-ron"} <= accepted, "missing checker acceptance")
    for mod in ("Challenge", "Solution"):
        key = mod.lower()
        fn = mod + ".lean"
        check(report[key]["path"] == fn and cmp[key + "_module"] == mod, "wrong module")
        data = read(args.repo / fn if args.repo else None,
                    f"https://raw.githubusercontent.com/{REPO}/{REV}/{fn}")
        digest = sha256(data).hexdigest()
        check(digest == verify[key + "_sha256"] == report[key]["sha256"], fn + " mismatch")
        print(fn, digest)
    print(ID, "v1", "report and source entry files match.")
    print("Registry reports acceptance of QuadraticODE.Palomar.bound by", sorted(accepted))


if __name__ == "__main__":
    main()
