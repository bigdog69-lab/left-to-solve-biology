"""Print the Round Ten unconditional theorem and its dependencies as one Lean file.

From the checkout root, build the proposed statement, then run
    python3 -I combine_wh.py --audit | lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --stdin
The readable export does not import any local proof modules. It is meant for
independent review and a direct Lean run. See the separate submission file for
the dependency-pruned export that targets the size limit of the project guard.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
QUESTION = "wilhelm-heinrich-oscillator-unique-limit-cycle"
DIGEST = "4024e460116d28fc333f5e08195d27525ddfa0a95ce9907dba77538110cc5db3"
NAME = "Bio.wilhelm_heinrich_oscillator_unique_limit_cycle"
statement = ROOT / "Statements" / (QUESTION + ".lean")
if sha256(statement.read_bytes()).hexdigest() != DIGEST:
    raise SystemExit("Check statement against PR 463 before using this reduction.")

imports = set()
modules = {}


def collect(name):
    if name in modules:
        return
    body = []
    for line in (ROOT / (name + ".lean")).read_text(encoding="utf-8").splitlines():
        if line.startswith("import "):
            module = line.split()[1]
            if module.startswith(("Mathlib.", "Statements.")):
                imports.add(line)
            elif module.isalnum():
                collect(module)
            else:
                raise ValueError(line)
        elif line != "noncomputable section" and not line.startswith("#print axioms "):
            body.append(line)
    modules[name] = "\n".join(body).strip()


options = ArgumentParser(description=__doc__)
options.add_argument("--audit", action="store_true", help="append local axiom reports")
options.add_argument("--all-real", action="store_true", help="include the optional extension to all real periodic solutions")
args = options.parse_args()
collect("AllReal" if args.all_real else "RoundTen")
print(*sorted(imports), sep="\n")
for name, body in modules.items():
    print(f"\n-- {name}.lean\nnoncomputable section\n{body}\nend")
if args.audit:
    for lemma in ["Basins.project_exists", "RoundTen.neutral", "RoundTen.strict", "RoundTen.attracts", "proof"]:
        print(f"#print axioms {NAME}.{lemma}")
    if args.all_real:
        for lemma in ["AllReal.positive", "AllReal.uniqueness"]:
            print(f"#print axioms {NAME}.{lemma}")
