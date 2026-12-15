"""Time a full native replay on Linux with one CPU and 2 GiB per process."""
import os
import platform
import resource
import subprocess
import sys
from pathlib import Path
from time import monotonic

def main():
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    limit = 2 * 1024**3
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    print("Linux affinity", sorted(os.sched_getaffinity(0)), "address-space limit", limit, flush=True)
    print(platform.python_version(), "GCC", subprocess.check_output(
        ["g++", "-dumpfullversion"], text=True).strip(), flush=True)
    start = monotonic()
    status = subprocess.run(["bash", "fast.sh"], cwd=Path(__file__).resolve().parent).returncode
    elapsed = monotonic() - start
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(f"wall {elapsed:.3f} s   user {r.ru_utime:.3f} s   system {r.ru_stime:.3f} s   "
          f"maxrss {r.ru_maxrss} KiB   exit {status}")
    sys.exit(status)

if __name__ == "__main__":
    main()
