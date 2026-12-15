"""Reproduce the development tests. Only candidate/run.py goes into the runner.

python3 -I verify.py controls
python3 -I verify.py square
python3 -I verify.py graph
python3 -I verify.py partitions 9
python3 -I verify.py profile
"""
from pathlib import Path
import argparse
import contextlib
import multiprocessing as mp
import os
import resource
import runpy
import tempfile
import time
import numpy as np

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "candidate" / "run.py"
COUNT = 144
if not __debug__:
    raise RuntimeError("Enable assertions")


def replace_one(s, old, new):
    assert s.count(old) == 1, old
    return s.replace(old, new)


def derived(source):
    # Use a private temporary copy for development only. The candidate
    # neither performs these edits nor imports any validation code.
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "test_copy.py"
        path.write_text(source)
        return runpy.run_path(str(path))


def partition_module():
    s = SOURCE.read_text()
    # Expose the computed arrays separately from the traversal. Every
    # worker receives the same immutable arrays via Linux fork.
    s = replace_one(s, 'def narrow_boards(batch=16384):',
                    'def narrow_boards(data=None,index=None,stride=None,batch=16384):')
    start = s.index('    V=reach()')
    end = s.index('    yield from all_joined(data,batch)', start)
    setup = ''.join('    ' + line for line in s[start:end].splitlines(keepends=True))
    s = s[:start] + '    if data is None:\n' + setup + '        yield data\n        return\n' + s[end:]
    # Split *before* sorting. Test the expected raw count for this
    # partition here, and the global total after all workers return.
    s = replace_one(s, '        a=pa[junction];b=sa[junction]',
                    '''        assert 0<=index<stride
        junction=junction[index::stride]
        a=pa[junction];b=sa[junction]
        expected=int(a@b)''')
    s = replace_one(s, '        assert checked==179308362334',
                    '        assert checked==expected')
    return derived(s)


def controls():
    # Expose the candidate's nested functions for positive and negative
    # controls. These changes only replace the factories' return values.
    s = SOURCE.read_text()
    for name in ('place', 'late', 'preliminary'):
        s = replace_one(s, '    return ' + name + '\n\n' + name + ' = _make_',
                        '    return locals()\n\n' + name + ' = _make_')
    s = replace_one(s, '    V=reach()', '    yield locals()\n    return\n    V=reach()')
    s = replace_one(s, '        print("narrow",round(time.process_time(),3),*args,flush=True)',
                    '        pass')
    module = derived(s)
    narrow = next(module['narrow_boards']())
    inputs = {
        'check_graph.py': dict(bridge=narrow['bridge'], halves=narrow['halves']),
        'check_placement.py': dict(_module=module['place']),
        'check_front.py': dict(early=module['preliminary']['preliminary'],
                               count_half_A=narrow['count_half_A']),
        'check_late.py': dict(module=module['late']),
        'check_square.py': {}
    }
    for name, values in inputs.items():
        print(name, flush=True)
        runpy.run_path(str(HERE / name), init_globals=values, run_name='__main__')


def work(i):
    start = time.process_time()
    pa, sa = shared[:2]
    junction = np.flatnonzero((pa > 0) & (sa > 0))[i::COUNT]
    raw = int(pa[junction] @ sa[junction])
    with open(os.devnull, 'w') as quiet, contextlib.redirect_stdout(quiet):
        gen = module['narrow_boards'](shared, i, COUNT)
        totals = module['check_boards'](gen, 'narrow', None)
    elapsed = round(time.process_time() - start, 4)
    return (i, len(junction), raw, *totals, elapsed, resource.getrusage(0).ru_maxrss)


def partitions(workers, profile=False):
    global module, shared
    module = partition_module()
    shared = next(module['narrow_boards']())
    # The fifth entry in each direction is an integer terminal index.
    for array in (*shared[:2], *shared[2][:4], *shared[3][:4]):
        array.flags.writeable = False
    assert int(shared[0] @ shared[1]) == 179308362334
    if profile:
        import cProfile
        import pstats
        prof = cProfile.Profile(timer=time.process_time)
        result = prof.runcall(work, 16)
        print(result)
        pstats.Stats(prof).strip_dirs().sort_stats("cumulative").print_stats("test_copy", 38)
        return
    start = time.monotonic()
    got = []
    with mp.get_context("fork").Pool(workers) as pool:
        for rec in pool.imap_unordered(work, range(COUNT)):
            print(*rec, round(time.monotonic() - start, 3), flush=True)
            got.append(rec)
    assert sorted(x[0] for x in got) == list(range(COUNT))
    fields = [sum(row[k] for row in got) for k in range(1, 7)]
    assert fields[0] == np.count_nonzero((shared[0] > 0) & (shared[1] > 0))
    assert fields[1] == 179308362334
    print('complete', COUNT, *fields)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['controls', 'graph', 'square', 'partitions', 'profile'])
    parser.add_argument('workers', nargs='?', type=int, default=1)
    args = parser.parse_args()
    if args.mode == 'controls':
        controls()
    elif args.mode in ('partitions', 'profile'):
        partitions(args.workers, args.mode == 'profile')
    else:
        module = runpy.run_path(str(SOURCE))
        if args.mode == 'graph':
            stream = module['narrow_boards']()
            batch = next(stream)
            print('first batch', batch.shape, flush=True)
            assert batch.shape == (17, 16384)
            stream.close()
        else:
            module['check_disconnected']()
            module['check_walk']()
            module['check_boards'](module['square_boards'](8192), 'square', 219022527)
