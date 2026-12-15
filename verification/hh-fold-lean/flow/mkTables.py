"""Reproduce the signed Taylor rows and the mesh endpoint certificates."""
from pathlib import Path
import sys,json
import gather

def packed(row):
    z=0
    for item in reversed(row):
        for band in reversed(item):
            for value in reversed(band):
                assert -2**135 <= value < 2**135
                z = (z << 136) + value + 2**135
    return '0x%x'%z

def group(d,i):
    low=12*i
    out=["import HHMeshPacks","",f"/-! Degree-24 tube coefficients and degree-25 remainder for arcs {low} through {low+11}. -/",
         "noncomputable section","namespace HHMesh","",f"def packets{i} : ℕ → List ℕ"]
    for k in range(low,low+12):
        arc=d[k] if k<47 else d[k][:-1]
        out.append("  | %i => ["%k)
        out.append(",\n".join("    "+packed(row[5]) for row in arc)+"]")
    out+=["  | _ => []","",f"def exit{i} : ℕ → Box"]
    for k in range(low,low+12):
        arc=d[k] if k<47 else d[k][:-1]
        out.append(f"  | {k} => rowField "+packed([arc[-1][-1]]))
    out+=["  | _ => rowField 0","",
            "set_option maxHeartbeats 8000000 in","set_option maxRecDepth 4096 in",
            f"theorem checked{i} : ((List.range 12).all fun j => let k := {low} + j",
            f"    ; valid (prefixBoxes k) (packets{i} k) (exit{i} k)) = true := by decide +kernel",
            "",f"#print axioms HHMesh.checked{i}","","end HHMesh",""]
    return "\n".join(out)

if __name__=="__main__":
    d=json.load(open("rawsteps.json"))
    for i in range(4):
        s=group(d,i)
        Path(f"HHMeshTable{i}.lean").write_text(s)
