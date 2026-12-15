"""Reconstruct the timed intermediate square program from the previous source."""
from pathlib import Path
from hashlib import sha256
import sys
v=Path(__file__).resolve().parent
base=v.parents[2]/'s100a-frontier/candidate/run.py'
s=base.read_text()
s=s.replace('for start,stop,step in ((7,100,1),(100,7,-1)):', 'for start,stop,step in ((100,7,-1),(7,100,1)):')
s=s.replace('and seq[j-step]==seq[j+step]',"and seq[j-step]==seq[j+step] and (repeat==0 or seq[j]=='P')")
s=s.replace('for off in range(0,len(idx),16384):','for off in range(0,len(idx),32768):').replace('kk=idx[off:off+16384]','kk=idx[off:off+32768]')
s=s.replace("        ids=square_preliminary(b[:11]) if label=='square' else preliminary(b)","        ids=np.arange(b.shape[1]) if label=='square' else preliminary(b)").replace('if block%5000==0:', 'if block%1000==0:')
s=s[:s.index("    check_boards(narrow_boards()")]+"""    print('All connected 11x11 cases exhausted. No global interval.')
if __name__=='__main__':main()
"""
digest=sha256(s.encode()).hexdigest()
if (v/'run.txt').read_text().splitlines()[1]!='SHA256 '+digest:
    raise ValueError('Program hash mismatch')
print('Reconstructed',digest)
if '--check' not in sys.argv:
    with (v/'run.py').open('x') as f:f.write(s)
