#!/usr/bin/env python3
"""Compile all local modules against a prepared, pinned checkout in a fresh directory."""
import argparse
import concurrent.futures
import hashlib
import os
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent
COMMIT = '01071278ca1967fa0933a0a9ba58d9a193069f71'

def check():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=pathlib.Path)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--built', action='store_true', help='use an existing build of Solution')
    parser.add_argument('--replay', action='store_true', help='also replay each local module')
    parser.add_argument('--fresh', action='store_true', help='also replay Round15 with its entire dependency graph')
    parser.add_argument('--interface', action='store_true',
        help='link the proof to the exact type of the proposed statement in a temporary tree')
    args = parser.parse_args()
    if args.interface and (args.replay or args.fresh):
        parser.error('Run the separate interface test without the replay flags.')
    for row in (ROOT/'SHA256SUMS').read_text().splitlines():
        digest, f = row.split('  ', 1)
        if hashlib.sha256((ROOT/f).read_bytes()).hexdigest() != digest:
            sys.exit(f'Bad hash for {f}')
    os.chdir(args.checkout)
    head = subprocess.check_output(['git','rev-parse','HEAD'], text=True).strip()
    if head != COMMIT:
        sys.exit('Please check out '+COMMIT)
    subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--', '*.lean', 'lake-manifest.json',
                    'lean-toolchain', 'lakefile.toml'], check=True)
    if not args.built:
        subprocess.run(['lake','build','+Solution'],check=True)
    with tempfile.TemporaryDirectory() as out:
        lib = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
        os.environ['LEAN_PATH'] = out + os.pathsep + lib
        os.environ.setdefault('LEAN_NUM_THREADS','2')
        src = ROOT/'lean'
        if args.interface:
            # Relocate the blocks of Mathlib-only definitions to the
            # statement module, exactly as in the biology statement test.
            import shutil
            src = pathlib.Path(out)/'src'
            shutil.copytree(ROOT/'lean', src)
            dst = src/'Statements'/'planar-two-nest-minimum.lean'
            dst.parent.mkdir()
            model = (ROOT/'review/Target.lean').read_text()
            dst.write_text(model+'\ntheorem Bio.planar_two_nest_minimum.statement : PlanarOrderTwo.completeClassification := by sorry\n')
            obj = pathlib.Path(out)/'Statements'/'planar-two-nest-minimum.olean'
            obj.parent.mkdir()
            subprocess.run(['lean','--root='+str(src),'-o',str(obj),str(dst)],check=True)
            for name in ['S2Model','GoelModel','Round14Model','CountModel15','FullModel15']:
                (src/(name+'.lean')).write_text('import Statements.«planar-two-nest-minimum»\n')
            shutil.copyfile(ROOT/'review/Interface.lean',src/'Interface.lean')
        modules = {p.stem:p for p in sorted(src.glob('*.lean'))}
        deps = {m:set(re.findall(r'^(?:public )?import (\w+)', p.read_text(),re.M)) & modules.keys()
                for m,p in modules.items()}
        def compile_one(m):
            print('Compiling',m,flush=True)
            cmd = ['lean', '--root='+str(src), '-o', str(pathlib.Path(out)/(m+'.olean')), str(modules[m])]
            p = subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            print(p.stdout,end='',flush=True)
            p.check_returncode()
            if m == 'Interface':
                report = [line for line in p.stdout.splitlines()
                          if 'Bio.planar_two_nest_minimum.proof' in line and 'depends on axioms:' in line]
                if len(report) != 1 or set(report[0].split('[')[-1].rstrip(']').split(', ')) != {
                        'propext', 'Classical.choice', 'Quot.sound'}:
                    sys.exit('Unexpected axiom report for interface')
            if 'sorryAx' in p.stdout or 'declaration uses `sorry`' in p.stdout:
                sys.exit('Unexpected placeholder in '+m)
        done = set()
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while len(done)<len(modules):
                independent = [m for m in modules if m not in done and deps[m]<=done]
                if not independent:
                    sys.exit('Cyclic import')
                list(pool.map(compile_one, independent))
                done.update(independent)
        if args.replay or args.fresh:
            os.environ['LEAN_NUM_THREADS'] = '1'
        if args.replay:
            subprocess.run(['leanchecker','-v',*modules], check=True)
        if args.fresh:
            subprocess.run(['leanchecker','-v','--fresh','Round15'],check=True)
        print('Verified',len(modules),'modules.')

if __name__ == '__main__':
    check()
