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
s2=(base/'lean/S2Model.lean').read_text()
goel=(base/'lean/GoelModel.lean').read_text().replace('import S2Model\n','')
combined=(base/'lean/Round14Model.lean').read_text().replace('import GoelModel\n','')
imports,defs=goel.split('/-!',1)
model=imports+s2+'\n/-!'+defs+combined
# The placeholder belongs only to the temporary statement template.
# No code under lean/ imports the template.
stmt=model+'\ntheorem Bio.planar_two_nest_minimum.statement : PlanarOrderTwo.reactionMinima := by sorry\n'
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
