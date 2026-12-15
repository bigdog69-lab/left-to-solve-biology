"""Measure the standalone 11 by 11 search."""
from pathlib import Path
import sys,os,time,platform,hashlib,subprocess,resource
import numpy as np
assert __debug__ and len(os.sched_getaffinity(0))==1
p=Path(__file__).resolve().parent/'run.py'
print('S100a square search. Python',platform.python_version(),'NumPy',np.__version__,'one CPU, 2 GiB address-space limit')
print('SHA256',hashlib.sha256(p.read_bytes()).hexdigest(),flush=True)
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
t=time.monotonic()
result=subprocess.run([sys.executable,'-I','-u',str(p)])
r=resource.getrusage(resource.RUSAGE_CHILDREN)
print('Exit',result.returncode,'wall',round(time.monotonic()-t,3),'user',round(r.ru_utime,3),'system',round(r.ru_stime,3),'maxrss KiB',r.ru_maxrss)
sys.exit(result.returncode)
