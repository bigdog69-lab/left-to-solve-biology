#!/usr/bin/env python3
"""Audit the archived result, or reproduce both independent finite inputs.

A full run executes the pinned solvers in a temporary directory. The source
files are included in the offline archive. Use --fetch if they are absent.
No compiled or cached output is loaded from the archive.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = 'https://raw.githubusercontent.com/'
SUB = '/notes/perfect-phylogeny-local-obstructions-four-states/'
CPP = ROOT + 'retiredrats/left-to-solve-biology/fd18fec2e7eec4db77a4c2b685c00d1553b1c4c1' + SUB + 'retiredrats-finite-frontiers/'
NOTE = ROOT + 'ururk/left-to-solve-biology/ec358b20d31422079567710fba68eeebcf33f932' + SUB + 'ururk-1.md'
PINS = {
    'audit.py': '9fb1c550c2c4842bc8326dbfe48cc19e10d99c33988c17d9e7febf0e9bff6025',
    'compare.py': 'b9608b3c99a5015371182e78b23089d1e7650fa1673b21d703d3c100dc3a1789',
    'crosscheck.py': 'eba5849059c2cfcb9db06d10f04cce4a189bd8b3f3bf13b3df48251857d911fa',
    'results.json': 'c742b295e03e9d5eb405bfa4d5b5d84c3c746a92fe6f86f523a6bc34a8172579',
    'shapes.py': '173a602137803392c860d1d51380fb84040032bba811242feecb0ae759d1ed48',
    'ternary.py': '2a4f8612174cc7cda23100ef5ae57ba01b4eec9eef9e3cc2370c3b4c2deae692',
    'triangulation.py': '8fb4e2ad3cebdb46509a5156c80c822979382bd2b6c83bcf88d160c093838573',
    'verify.cpp': '73e055fd45edca6edeb7142eb0dc2c5ba98f3108da6e7f28ce604b4cb432e1aa',
    'verify.py': 'a643279a906dd2e11d12d0b04d0ea1ed2ebe05a0ff0a3b0c0ae489d6cd95837f',
}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def block(note, name):
    header = '### ' + chr(96) + name + chr(96)
    body = note.split(header,1)[1].split(chr(96)*3+'python\n',1)[1]
    return body.split(chr(96)*3,1)[0].encode()

def sources(work, fetch):
    text = None
    for name, expected in PINS.items():
        source = HERE/'inputs'/name
        if source.is_file():
            data = source.read_bytes()
        elif not fetch:
            raise FileNotFoundError(f'{source} missing. Supply pinned inputs or use --fetch.')
        elif name in ('ternary.py','compare.py','crosscheck.py'):
            if text is None:
                with urllib.request.urlopen(NOTE, timeout=90) as response:
                    text = response.read().decode()
            data = block(text, name)
        else:
            with urllib.request.urlopen(CPP+name, timeout=90) as response:
                data = response.read()
        require(hashlib.sha256(data).hexdigest()==expected, 'Incorrect source hash for '+name)
        (work/name).write_bytes(data)
    print(f'Checked {len(PINS)} SHA-256 source pins.',flush=True)

def audit(work):
    ref = json.loads((work/'results.json').read_text())['12']
    twelve = json.loads((work/'twelve.json').read_text())
    tri = json.loads((work/'triangulated.json').read_text())
    require(set(ref)==set(twelve)|{'triangulation'},'Unexpected fields')
    require(all(ref[k]==v for k,v in twelve.items()),'Twelve-leaf reference mismatch')
    require(all(tri[k]==v for k,v in ref['triangulation'].items()),'Triangulation mismatch')
    require((twelve['taxa'],twelve['states_at_most'],twelve['maximum'],twelve['cover_solvers'])==(12,4,5,2), 'Wrong search parameters')
    require(len(twelve['shapes'])==tri['shapes_checked']==37, 'Shape coverage')
    require(sum(t['projection_checks'] for t in twelve['shapes'])==tri['subset_decisions']==4736,'Audit coverage')
    require(tri['lower_bound_checked'] and twelve['lower_bound']['full']==0 and all(twelve['lower_bound']['deletions']), 'Control failure')
    print(f"12 taxa. {twelve['pivot_orbits']:,} pivot orbits, {twelve['cover_checks']:,} nontrivial covers. All 37 shapes agree with the pinned reference.")
    print(f"Independent sampled decisions agree on {tri['subset_decisions']:,} subsets. {tri['compatible']:,} are compatible.")

def run(work, *args, output=None, isolated=False):
    command = [sys.executable,'-B']+(['-I'] if isolated else [])+list(map(str,args))
    if output is None:
        subprocess.run(command,cwd=work,check=True)
    else:
        with (work/output).open('w') as stream:
            subprocess.run(command,cwd=work,check=True,stdout=stream)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fetch', action='store_true',help='Fetch missing source files at pinned GitHub commits')
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--audit',action='store_true',help='Compare archived outputs only. No enumeration.')
    parser.add_argument('--extra',action='store_true',help='Also run both nine-leaf searches')
    args=parser.parse_args()
    require(sys.version_info>=(3,10) and __debug__, 'Use Python 3.10+ with assertions enabled')
    require(args.jobs>0, 'Jobs must be positive')
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        sources(work,args.fetch)
        if args.audit:
            print('Archive comparison only. No new search.')
            for name in ('twelve.json','triangulated.json'):
                shutil.copyfile(HERE/'results'/name,work/name)
            audit(work)
            log=(HERE/'results'/'eight-replay.log').read_text()
            require("('excluded', 11, 11154, 54)" in log and "('witness'," in log, 'Unexpected eight-leaf log')
            print(log,end='')
            return
        code="""from runpy import run_path
search=run_path('ternary.py')['enumerate_checks']
control=search(6,4,4)
print('Six-leaf control',control,flush=True)
assert control[0]=='witness'
result=search(8,3,4)
print('Eight-leaf search',result,flush=True)
assert result==('excluded',11,11154,54)
"""
        run(work,'-c',code,isolated=True)
        cross=(work/'crosscheck.py').read_text()
        require(cross.count('write_shapes(9,root)')==1,'Cross-check signature changed')
        (work/'eight.py').write_text(cross.replace('write_shapes(9,root)','write_shapes(8,root)'))
        run(work,'eight.py',isolated=True,output='eight.log')
        log=(work/'eight.log').read_text()
        require(log.count(' NONE ')==4 and 'dual searches 511' in log, 'Eight-leaf C++ cross-check failed')
        print(log,flush=True)
        print('Starting full 12-leaf run.',flush=True)
        run(work,'verify.py',12,4,'--dual','--jobs',args.jobs,output='twelve.json')
        run(work,'triangulation.py','twelve.json','--jobs',args.jobs,output='triangulated.json')
        run(work,'compare.py','.',isolated=True)
        audit(work)
        if args.extra:
            run(work,'ternary.py',isolated=True)
            run(work,'crosscheck.py',isolated=True)
        print('All requested searches passed.')

if __name__=='__main__':
    main()
