from pathlib import Path
import sys,json

def generate(root,d):
    def put(name, text):
        (root/(name+'.lean')).write_text(text)
    gen=[]
    api=["import HHBundle"]
    dispatch=[]
    refs=[]
    checks=[]
    for P,cols,group in [(128,12,12),(192,2,4)]:
        blocks=cols*48//group
        for i in range(blocks):
            label=f'P{P}B{i}'
            name='HHBundleD'+label
            api.append('import '+name)
            gen.append(name)
            a=['import HHBundle','',f'namespace HHBundle','',f'def block{label} : ℕ → List Raw']
            for j in range(group):
                c,k=divmod(i*group+j,48)
                a.append(f'  | {j} => [')
                a.append(',\n'.join('    ⟨'+','.join(map(str,row))+'⟩' for row in d[str(P)][k][c])+']')
            a+=['  | _ => []','','end HHBundle','']
            put(name,'\n'.join(a))
            ns='HHBundleV'+label
            refs.append('import '+ns)
            put(ns,f"""import {name}

namespace HHBundle

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem pass{label} : ∀ i : Fin {group},
    checkList {P} (({i} * {group} + i.val) % 48) (block{label} i.val) = true := by
  decide +kernel

#print axioms HHBundle.pass{label}
end HHBundle
""")
        dispatch += [f'def blocks{P} : ℕ → ℕ → List Raw']
        dispatch += [f'  | {i} => blockP{P}B{i}' for i in range(blocks)]
        dispatch += ['  | _ => fun _ => []','']
        checks += [f'theorem pass{P} : ∀ u, u < {blocks} → ∀ i : Fin {group},',
          f'    checkList {P} ((u*{group} + i.val) % 48) (blocks{P} u i.val) = true']
        checks += [f'  | {i},_ => passP{P}B{i}' for i in range(blocks)]
        checks += [f'  | _+{blocks},h => by omega','']
    api+=['','namespace HHBundle','']+dispatch+['''def data (P k c : ℕ) : List Raw :=
  let i := c*48+k
  if P = 192 then blocks192 (i/4) (i%4) else blocks128 (i/12) (i%12)

def first (P k c : ℕ) : Raw := (data P k c).headD ⟨0,0,0,0⟩
def last (P k c : ℕ) : Raw := (data P k c).getLast?.getD ⟨0,0,0,0⟩

end HHBundle
''']
    put('HHBundleFinal','\n'.join(api))
    put('HHBundleVerified','\n'.join(['import HHBundleFinal']+refs+['','namespace HHBundle','']+checks+['''theorem checked (P k c : ℕ) (hP : P = 128 ∨ P = 192)
    (hk : k < 48) (hc : c < columns P) : checkList P k (data P k c) = true := by
  rcases hP with rfl|rfl
  · change c < 12 at hc
    have h := pass128 ((c*48+k)/12) (by omega) ⟨(c*48+k)%12,by omega⟩
    have eq : (((c*48+k)/12)*12+(c*48+k)%12)%48=k := by omega
    simp only [eq] at h
    exact h
  · change c < 2 at hc
    have h := pass192 ((c*48+k)/4) (by omega) ⟨(c*48+k)%4,by omega⟩
    have eq : (((c*48+k)/4)*4+(c*48+k)%4)%48=k := by omega
    simp only [eq] at h
    exact h

#print axioms HHBundle.checked
end HHBundle
''']))
    (root/'datamodules.txt').write_text('\n'.join(gen+['HHBundleFinal'])+'\n')
    (root/'proofmodules.txt').write_text('\n'.join(x.split()[-1] for x in refs)+'\n')

if __name__=='__main__':
    root=Path(sys.argv[1])
    generate(root, json.loads((root/'raw.json').read_text()))
