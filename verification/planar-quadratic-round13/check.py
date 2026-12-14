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
    parser.add_argument('--fresh', action='store_true', help='also replay Sharp13 with its entire dependency graph')
    args = parser.parse_args()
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
        modules = {p.stem:p for p in sorted((ROOT/'lean').glob('*.lean'))}
        deps = {m:set(re.findall(r'^(?:public )?import (\w+)', p.read_text(),re.M)) & modules.keys()
                for m,p in modules.items()}
        def compile_one(m):
            print('Compiling',m,flush=True)
            cmd = ['lean', '--root='+str(ROOT/'lean'), '-o', str(pathlib.Path(out)/(m+'.olean')), str(modules[m])]
            p = subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            print(p.stdout,end='',flush=True)
            p.check_returncode()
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
            subprocess.run(['leanchecker','-v','--fresh','Sharp13'],check=True)
        print('Verified',len(modules),'modules.')

if __name__ == '__main__':
    check()
