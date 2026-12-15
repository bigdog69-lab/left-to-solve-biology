"""Time the isolated program on a single Linux CPU. Let it finish past the cap."""
import hashlib,os,sys,resource,time,platform,subprocess,pathlib
import numpy as np
f=pathlib.Path(__file__).resolve().parents[1]/'candidate'/'bound49.py'
assert len(os.sched_getaffinity(0))==1
print('Linux',platform.machine(),'Python',platform.python_version(),'NumPy',np.__version__)
print('bound49.py SHA256',hashlib.sha256(f.read_bytes()).hexdigest())
print('emulated time budget 600 s, 1 CPU, address space limit 2147483648 bytes')
resource.setrlimit(resource.RLIMIT_AS,(2147483648,2147483648))
with open('bound49.txt','w') as log:
    start=time.monotonic()
    proc=subprocess.Popen([sys.executable,'-I',str(f)],stdout=log)
    try:
        proc.wait(timeout=600)
    except subprocess.TimeoutExpired:
        print('At the 600 s limit the run was still in progress. Continuing to measure the full search.')
        print('Last output at limit',pathlib.Path('bound49.txt').read_text().strip().splitlines()[-1],flush=True)
        proc.wait()
    wall=time.monotonic()-start
r=resource.getrusage(resource.RUSAGE_CHILDREN)
print('Wall %.3f s   user %.3f s   system %.3f s   maxrss %d KiB   exit %d'%(wall,r.ru_utime,r.ru_stime,r.ru_maxrss,proc.returncode))
sys.exit(proc.returncode)
