"""Run the square prefix of the complete candidate on one CPU. No global interval."""
import sys,os,runpy,time,hashlib,resource,platform
from pathlib import Path
import numpy as np
assert __debug__ and len(os.sched_getaffinity(0))==1
resource.setrlimit(resource.RLIMIT_AS,(2**31,2**31))
v=Path(__file__).resolve().parent
src=v.parent/'candidate/run.py'
print('Python',platform.python_version(),'NumPy',np.__version__,'one CPU, 2 GiB address-space limit')
print('SHA256',hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)
wall=time.monotonic()
m=runpy.run_path(str(src))
m['check_disconnected']()
m['check_walk']()
m['check_boards'](m['square_boards'](32768),'square',209637697)
print('Only the disconnected cases and the 11 by 11 square are covered. No global interval.')
print('Wall',round(time.monotonic()-wall,3),'CPU',round(time.process_time(),3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
