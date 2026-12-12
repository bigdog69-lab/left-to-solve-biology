"""Copy the eight raw notes to the paths passed below. This runs no extracted code."""
from pathlib import Path
from hashlib import sha256
import re, sys
r5,r6,r7,r8,r9,r10,r11,r12,root = map(Path,sys.argv[1:])
sha = lambda buf: sha256(buf).hexdigest()
pins = ('603d1028b056e4e4e1fabbe281200d9aeb03ec903a79d240c785198239c5d3e5',
        'f46e9924a125bdb25206f5f6f343899bda80c8d855bfae991e3f534f5eb6a554',
        '4a1d31ecc7e0f1dd30f469fc9b807f1acbf435704dc6a983109eb6485a8e81ca',
        '30dac0563819a6f5fd28123cf6ae146b033414b5ddfd7bd7d8046b0e7e8d7644',
        'f879609c2defa0ded77d64315ff805a8b87528e15468bfeccc65d8f1c6f4ff14',
        '150974e403cdafcd4f5651deab62d1abe585fc4ac09ba587f00140eccc7a81eb',
        '5f9edda8c6d4fbf5262f760a54b8e0a119c917094d2b9c1ae04c941eaafef219')
if tuple(sha(p.read_bytes()) for p in (r5,r6,r7,r8,r9,r10,r11)) != pins:
    raise ValueError('check the pinned raw notes')
root.mkdir()
old, new, latest = root/'r9', root/'round10', root/'round11'
current = root/'round12'
safe = rb'(?:[a-z]+/)?[A-Za-z0-9_][A-Za-z0-9_.-]*'
def blocks(path,tag):
    data = path.read_bytes()
    rx = rb'(?m)^<!-- R'+str(tag).encode()+rb' ('+safe+rb') (\d+) ([0-9a-f]{64}) -->\n'
    for m in re.finditer(rx,data):
        buf = data[m.end():m.end()+int(m[2])]
        name = m[1].decode()
        if sha(buf) != m[3].decode():
            raise ValueError(name)
        yield name,buf
def put(folder,name,buf):
    path = folder/name
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as f:
        f.write(buf)
for src,dest,tag in [(r9,old,9),(r10,new,10),(r11,latest,11),(r12,current,12)]:
    for name,buf in blocks(src,tag):
        put(dest,name,buf)
wanted = set((old/'prior.txt').read_text().split())
expected = {name:val for val,name in (s.split() for s in (old/'source.sha256').read_text().splitlines())}
for tag,path in enumerate((r5,r6,r7,r8),5):
    for name,buf in blocks(path,tag):
        if name in wanted and sha(buf)==expected[name]:
            put(old,name,buf)
            wanted.remove(name)
if wanted: raise ValueError(wanted)
for folder in (old,new,latest,current):
    for s in (folder/'source.sha256').read_text().splitlines():
        val,name=s.split()
        if not re.fullmatch(safe,name.encode()) or sha((folder/name).read_bytes())!=val:
            raise ValueError(name)
    print('PASS source checksums',folder)
