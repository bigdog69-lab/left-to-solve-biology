import hashlib,os,sys,resource,time,platform,subprocess,pathlib
import numpy as np
f=pathlib.Path(sys.argv[1])
assert len(os.sched_getaffinity(0))==1
print('Linux',platform.machine(),'Python',platform.python_version(),'NumPy',np.__version__)
print('Program SHA256',hashlib.sha256(f.read_bytes()).hexdigest())
print('1 CPU, address space limit 2147483648 bytes, monitoring 600 s',flush=True)
resource.setrlimit(resource.RLIMIT_AS,(2147483648,2147483648))
with open(sys.argv[2],'w') as log:
    start=time.monotonic()
    proc=subprocess.Popen([sys.executable,'-I',str(f)],stdout=log)
    try:proc.wait(timeout=600)
    except subprocess.TimeoutExpired:
        print('At 600 s, still in progress. Continuing for measurement.',flush=True)
        proc.wait()
    wall=time.monotonic()-start
r=resource.getrusage(resource.RUSAGE_CHILDREN)
print('Wall %.3f s   user %.3f s   system %.3f s   maxrss %d KiB   exit %d'%(wall,r.ru_utime,r.ru_stime,r.ru_maxrss,proc.returncode))
sys.exit(proc.returncode)
