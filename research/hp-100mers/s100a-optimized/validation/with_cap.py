"""Write a standalone budget-22 variant with the optional six-row test to stdout."""
from pathlib import Path
import sys
d=Path(__file__).resolve().parents[1]/'candidate'
a=(d/'run.py').read_text()
b=(d/'combined.py').read_text()
c=a[:a.index('def assemble(')]+b[b.index('CW=(1<<60)'):b.index('def narrow_boards()')]+a[a.index('def narrow_boards()'):]
compile(c,'variant.py','exec')
sys.stdout.write(c)
