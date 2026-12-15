"""Extract the Taylor integration mesh and rational tube bounds from the pinned original."""
from pathlib import Path
import sys,hashlib,json
PIN="d0e0b5199a6638626799c7fdf316fa3b79fe7e08b3fa9673f723615ce6988278"
def gather(src):
    b=Path(src).read_bytes()
    if hashlib.sha256(b).hexdigest()!=PIN: raise ValueError('need run.py from #269 d61b77f')
    source=b.decode();source=source[source.index("def verify_local_fold():"):source.index("def verify_saddles():")]
    needle = "                st = K.Step(x, Jj, hn, A.hq, A.p_box, K.ALG_B)"
    assert source.count(needle)==1
    source=source.replace(needle,needle+"\n                save(K,A,i,hn,st)")
    source=source.replace("        arcs,n,gate=fold_box(A)","        arcs,n,gate=fold_box(A)\n        return")
    steps=[]
    def save(K,A,i,hn,st):
        if len(steps)==i:steps.append([])
        row=[hn,A.hq,[[K.lo_(q[0]), K.hi_(q[0])] for q in st.W], [K.lo_(st.S[0][0][0]),K.hi_(st.S[0][0][0])], [K.lo_(st.end()[0][0]),K.hi_(st.end()[0][0])]]
        assert K.P==128
        def phase(z):
            return [[K.lo_(q[0]), K.hi_(q[0])] for q in z]
        row.extend([[phase(q) for q in st.S + [st.rem]],phase(st.end())])
        steps[-1].append(row)
    env={"save":save}
    exec(compile(source,"<pinned integration>","exec"),env)
    env["verify_local_fold"]()
    return steps

def render(steps):
    assert len(steps)==48 and sum(map(len,steps))==345
    def band(b): return '⟨%i,%i⟩'%tuple(b)
    def box(b):
        ticks, exp, bands=b[:3]
        assert exp==14 and len(bands)==4
        return '⟨'+str(ticks)+','+','.join(map(band,bands))+'⟩'
    last=steps[-1][-1]
    out=["import HHMeshList", "", "/-! The 345-step mesh from the local integration in #269.",
        "Each time increment has denominator 16384. State bounds are dyadic",
        "pairs with denominator 2¹²⁸ in voltage, m, n, h order. -/",
        "noncomputable section","namespace HHMesh", "",
        "def prefixBoxes : ℕ → List Box"]
    for i,arc in enumerate(steps):
        prefix=arc if i<47 else arc[:-1]
        out.append("  | %i => ["%i)
        out.append(",\n".join("    "+box(b) for b in prefix)+"]")
    out.extend(["  | _ => []", "", "def endBox : Box := "+box(last),
        "def before : Band := "+band(last[3]), "def after : Band := "+band(last[4]), "",
        "set_option maxHeartbeats 2000000 in",
        "theorem checked : ((List.range 48).all fun k => check k (prefixBoxes k)) = true := by",
        "  decide +kernel", "",
        "theorem checked_at {k : ℕ} (hk : k < 48) : check k (prefixBoxes k) = true :=",
        "  List.all_eq_true.mp checked k (List.mem_range.mpr hk)", "",
        "theorem step_count : ((List.range 48).map fun k => (prefixBoxes k).length).sum + 1 = 345 :=",
        "  by decide +kernel", "",
        "theorem checked_end : 0 < endBox.len ∧ endBox.up ∧",
        "    before.hi < 20*unit ∧ 20*unit < after.lo := by decide +kernel", "",
        "#print axioms HHMesh.checked_at", "#print axioms HHMesh.checked_end", "",
        "end HHMesh", ""])
    return "\n".join(out)

if __name__=="__main__":
    steps=gather(sys.argv[1])
    assert render(steps)==Path(__file__).with_name("HHMeshData.lean").read_text()
    print("PASS 345 steps, 48 arcs, terminal endpoint intervals and tube bounds")
