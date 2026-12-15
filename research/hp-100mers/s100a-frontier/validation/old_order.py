"""Reconstruct the intermediate narrow comparison with the previous ordering and general late filter."""
from pathlib import Path
import sys
v=Path(__file__).resolve().parent
old=(v.parents[1]/'s100a-optimized/candidate/run.py').read_text()
s=(v.parent/'candidate/run.py').read_text()
s=s[:s.index('def _build_seams')]+old[old.index('def _build_seams'):old.index('def n(mask)')]+s[s.index('def n(mask)'):]
a=s.index('import numpy as np\ndef _checkerboard_screen')
b=s.index('def check_boards',a)
s=s[:a]+s[b:]
s=s.replace('        ids=word_late(z)','        ids=late(z)')
sys.stdout.write(s)
