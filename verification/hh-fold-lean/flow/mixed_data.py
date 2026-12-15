from pathlib import Path
import json

def mixed(a):
    def values(seq):
        return '['+','.join('⟨%i,%i⟩'%(x,y) for x,y in seq)+']'
    lines=['import HHMixedTable','namespace HHMixed.First','open HHQ']
    lines.append('def assemble (f : ℕ → B) (j : ℕ) : D := ((f 0, f (2+j)),(f 1,f (7+j)))')
    lines.append('def current (j : ℕ) : D := assemble (fun i => (%s : List B)[i]?.getD B.zero) j'%values(a[0]['J']))
    for d,name in zip(a,['input','tube']):
        for i,c in enumerate('umnh'):
            rows=[values(row[i]) for row in d['S']]
            lines.append('def %s%s (j k : ℕ) : D :=\n  let rows : List (List B) := [%s]\n  assemble (fun i => ((rows[k]?).getD [])[i]?.getD B.zero) j'%(name,c,',\n    '.join(rows)))
        lines.append('def %s (j : ℕ) : Table := ⟨%su j,%sm j,%sn j,%sh j⟩'%tuple([name]*5))
    lines.append('end HHMixed.First')
    return '\n'.join(lines)+'\n'
if __name__=='__main__':
    Path('HHMixedFirst.lean').write_text(mixed(json.load(open('first.json'))))
