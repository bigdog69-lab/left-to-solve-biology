"""Write the reduced 48 to 49 bound into an empty local directory for the runner."""
from pathlib import Path
import sys,hashlib,json
def build(src):
    s=src.read_text()
    s=s[:s.index('def _make_square_boards():')]+s[s.index('def _build_seams(store):'):]
    for a,b in [('S100a exact search','S100a reduced search for 50 or more contacts'),
              ('The final interval refers to the maximum number of contacts.','The interval encloses the maximum number of contacts.'),
              ('    P=22','    P=21'),('np.maximum(22-p-C16','np.maximum(21-p-C16'),
              ('(p+C16)==22+c','(p+C16)==21+c'),('(p+C16)>22+c','(p+C16)>21+c'),
              ('(cost<=22)','(cost<=21)'),('pc(x&~(x<<1))<22','pc(x&~(x<<1))<21'),
              ('''    check_boards(square_boards(32768),'square',209637697)
    print("elapsed CPU seconds",round(time.process_time()-start,3),flush=True)
''','''    # Half-perimeter 21 excludes an 11 by 11 square.
'''),('["48","48"]','["48","49"]')]:
        if s.count(a)!=1:raise ValueError(a)
        s=s.replace(a,b)
    compile(s,'run.py','exec')
    return s
if __name__=='__main__':
    txt=build(Path(__file__).resolve().parent.parent/'candidate/run.py')
    out=Path(sys.argv[1])
    out.mkdir(exist_ok=False)
    (out/'run.py').write_text(txt)
    (out/'claim.json').write_text(json.dumps({'interval':['48','49']})+'\n')
    print('Reduced program SHA256',hashlib.sha256(txt.encode()).hexdigest())
