#!/usr/bin/env python3
"""Exercise only the statement side of the biology guard on a proposed id.
This uses the prepared Gerko checkout's Lean and Mathlib (4.35.0).
It neither changes the project checkout nor invokes an official submission.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('quadratic',type=Path)
p.add_argument('biology',type=Path)
args=p.parse_args()
q=args.quadratic.resolve()
guard=args.biology.resolve()/'tools/guard.py'
pid='planar-order-two-sharp'
model=(Path(__file__).parent/'lean/S2Model.lean').read_text()
# The placeholder belongs only to the temporary statement template.
# No code under lean/ imports the template.
stmt=model+'\ntheorem Bio.planar_order_two_sharp.statement : PlanarOrderTwo.goal := by sorry\n'
with tempfile.TemporaryDirectory() as tmp:
    directory=Path(tmp)
    for path in ['Statements','problems']:
        (directory/path).mkdir()
    (directory/'problems'/(pid+'.json')).write_text(json.dumps(
        {'id':pid,'title':'Proposed test fixture for the sharp order-two bound'}))
    name='Statements/'+pid+'.lean'
    (directory/name).write_text(stmt)
    for file in ['lean-toolchain','lake-manifest.json','lakefile.toml','.lake']:
        os.symlink(q/file,directory/file)
    subprocess.run(['python3','-I',str(guard),'--root',tmp,name],cwd=directory,check=True)
