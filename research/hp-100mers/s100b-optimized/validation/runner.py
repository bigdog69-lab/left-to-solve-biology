"""Record time and verdict of the unmodified local project runner. Run from the project root."""
import hashlib, os, pathlib, platform, resource, subprocess, sys, time
import numpy
target, problem = sys.argv[1:]
assert len(os.sched_getaffinity(0)) == 1
assert os.environ['BIOLOGY_SANDBOX'] == 'unshare'
assert not os.environ.get('BIOLOGY_TIMEOUT') and not os.environ.get('PHYSICS_TIMEOUT')
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 2**31
print('Linux', platform.machine(), 'Python', platform.python_version(), 'NumPy', numpy.__version__)
print('run.py SHA256', hashlib.sha256((pathlib.Path(target)/'run.py').read_bytes()).hexdigest())
print('unshare, default timeout 600 s, 1 CPU, address space limit 2147483648 bytes', flush=True)
start = time.monotonic()
r = subprocess.run(['bash', 'tools/biology_run.sh', target, problem])
end = time.monotonic()
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
print('Wall %.3f s   user %.3f s   system %.3f s   maxrss %d KiB' %
      (end-start, usage.ru_utime, usage.ru_stime, usage.ru_maxrss))
print('Exit', r.returncode)
sys.exit(r.returncode)
