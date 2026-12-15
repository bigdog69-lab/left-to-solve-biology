"""Repeat a paired comparison on the same inputs with the revised program going first."""
from pathlib import Path
import sys

if len(sys.argv)!=2 or sys.argv[1] not in ('dense','benchmark'):
    raise SystemExit('Pass dense or benchmark')
p=Path(__file__).with_name(sys.argv[1]+'.py')
s=p.read_text()
a="print('Prior version',flush=True)\nprev=measure(old)\n"
b="print('New version',flush=True)\ncurrent=measure(new)\n"
assert s.count(a+b)==1
exec(compile(s.replace(a+b,b+a),str(p),'exec'),dict(__name__='reverse',__file__=str(p)))
