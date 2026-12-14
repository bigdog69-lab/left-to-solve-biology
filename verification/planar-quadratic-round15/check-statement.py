#!/usr/bin/env python3
"""Exercise only the statement side of the biology guard on a proposed id.
Use a prepared checkout with the desired Lean and Mathlib versions.
It neither changes the project checkout nor invokes an official submission.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('environment',type=Path)
p.add_argument('biology',type=Path)
args=p.parse_args()
q=args.environment.resolve()
guard=args.biology.resolve()/'tools/guard.py'
pid='planar-two-nest-minimum'
base=Path(__file__).resolve().parent
parts=['S2Model','GoelModel','Round14Model','CountModel15','FullModel15']
files=[(base/'lean'/f'{f}.lean').read_text() for f in parts]
imports=[l for f in files for l in f.splitlines() if l.startswith('import Mathlib.')]
model='\n'.join(imports)+'\n'+'\n'.join('\n'.join(l for l in f.splitlines() if not l.startswith('import ')) for f in files)+'\n'
# The placeholder belongs only to the temporary statement template.
# No code under lean/ imports the template.
stmt=model+'\ntheorem Bio.planar_two_nest_minimum.statement : PlanarOrderTwo.completeClassification := by sorry\n'
if model != (base/'review/Target.lean').read_text():
    raise SystemExit('Proposed statement and definitions do not match')
with tempfile.TemporaryDirectory() as tmp:
    directory=Path(tmp)
    for path in ['Statements','problems']:
        (directory/path).mkdir()
    (directory/'problems'/(pid+'.json')).write_text(json.dumps(
        {'id':pid,'title':'Proposed test fixture for the two-nest minimum'}))
    name='Statements/'+pid+'.lean'
    (directory/name).write_text(stmt)
    for file in ['lean-toolchain','lake-manifest.json','lakefile.toml','.lake']:
        os.symlink(q/file,directory/file)
    subprocess.run(['python3','-I',str(guard),'--root',tmp,name],cwd=directory,check=True)
