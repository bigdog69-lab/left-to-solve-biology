#!/usr/bin/env python3
"""Build a local review fixture with the biology pins and the proposed external imports."""
import argparse
import concurrent.futures as cf
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile
import time

HERE = Path(__file__).resolve().parent
BIO = '40df138ebc9826807c54e5fa3d291dab0bddc7f5'
GERKO = '01071278ca1967fa0933a0a9ba58d9a193069f71'
PID = 'planar-two-nest-minimum'

def source(repo,rev,name):
    return sp.check_output(['git','-C',repo,'show',rev+':'+name])

def relative(m,ext='.lean'):
    return Path(m.replace('.', '/')+ext)

def imports(p):
    return set(re.findall(r'^(?:(?:public |meta )*)import (\S+)', p.read_text(),re.M))

def build(args,d):
    bio=args.biology.resolve()
    gerko=args.quadratic.resolve()
    pkgs=(args.prepared or bio).resolve()/'.lake/packages'
    if not (pkgs/'mathlib').is_dir():
        raise SystemExit('Run lake exe cache get in the pinned biology checkout first.')
    os.environ.pop('LEAN_PATH',None)
    os.environ.setdefault('LEAN_NUM_THREADS','2')
    def run(cmd,**kw):
        return sp.run(cmd,cwd=d,check=True,**kw)
    for name in ('lean-toolchain','lake-manifest.json','lakefile.toml'):
        (d/name).write_bytes(source(bio,BIO,name))
    for name in ('guard.py','biology_check.py','biology_claim.py'):
        rel='tools/'+name
        if (bio/rel).read_bytes()!=source(bio,BIO,rel):
            raise SystemExit('Expected the pinned biology checker at '+rel)
    manifest=json.loads((d/'lake-manifest.json').read_text())
    for package in manifest['packages']:
        repo=pkgs/package['name']
        commit=sp.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()
        if commit!=package['rev']:
            raise SystemExit('Unexpected dependency revision for '+package['name'])
    out=d/'.lake/build/lib/lean'
    out.mkdir(parents=True)
    (d/'.lake/packages').symlink_to(pkgs,target_is_directory=True)
    for sub in ['Biology','Statements','proofs','problems']:
        shutil.copytree(HERE/sub,d/sub)
    run(['lean','--version'])
    run(['python3','-I',bio/'tools/biology_check.py','problems/'+PID+'.json'])
    guard=['python3','-I',bio/'tools/guard.py','--root',str(d)]
    stmt='Statements/'+PID+'.lean'
    proof='proofs/'+PID+'.lean'
    run(guard+['--timeout','900',stmt])
    run(guard+['--static-only',proof])
    # Only the listed files in the registered source tree are materialized.
    deps={}
    mods=(HERE/'modules.txt').read_text().splitlines()
    for m in mods:
        if not re.fullmatch(r'FourCycles\.[A-Za-z0-9_]+',m):
            raise SystemExit('Bad module name '+m)
        p=relative(m)
        (d/p).parent.mkdir(exist_ok=True)
        (d/p).write_bytes(source(gerko,GERKO,p.as_posix()))
    run(['git','apply','--no-index',str(HERE/'lean-4.33.1.patch')])
    for m in mods+['Biology.Quadratic']:
        imps=imports(d/relative(m))
        other={i for i in imps if not i.startswith('Mathlib.') and i not in mods}
        if other:
            raise SystemExit('Unexpected imports '+repr(other))
        deps[m]=imps.intersection(mods)
    lib=sp.check_output(['lake','env','printenv','LEAN_PATH'],cwd=d,text=True).strip()
    env=dict(os.environ,LEAN_PATH=lib)
    def compile_module(m,flags=()):
        obj=out/relative(m,'.olean')
        obj.parent.mkdir(exist_ok=True,parents=True)
        p=sp.run(['lean',*flags,'-o',obj,relative(m)],cwd=d,env=env,
            stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        if p.returncode:
            print(p.stdout,flush=True)
            p.check_returncode()
    compile_module('Statements.'+PID,['-DautoImplicit=false','-DrelaxedAutoImplicit=false'])
    done=set()
    active={}
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while len(done)<len(deps):
            for m in deps:
                if m in done or m in active.values() or not deps[m]<=done: continue
                if len(active)<args.jobs: active[pool.submit(compile_module,m)]=m
            if not active: raise SystemExit('Cyclic imports')
            for task in cf.wait(active,return_when=cf.FIRST_COMPLETED)[0]:
                task.result()
                done.add(active.pop(task))
                if len(done)%10==0: print('Compiled',len(done),'modules',flush=True)
    print('Built',len(mods),'Gerko modules and the import file. Running the proof guard.',flush=True)
    start=time.monotonic()
    run(guard+['--timeout','1200',proof])
    print('Local guard passed in %.1f seconds.'%(time.monotonic()-start),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('biology',type=Path,help='pinned biology repository')
    p.add_argument('quadratic',type=Path,help='pinned Gerko repository')
    p.add_argument('--prepared',type=Path,help='separate checkout with the same cached biology dependencies')
    p.add_argument('--jobs',type=int,default=2)
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        build(args,Path(tmp))
