"""Check saved logs against their programs and print comparable timings."""
from pathlib import Path
from hashlib import sha256
import runpy
import json

if not __debug__:raise RuntimeError('Keep assertions enabled')
v=Path(__file__).resolve().parent
old=v.parents[1]/'s100a-lookup/candidate/run.py'
new=v.parent/'candidate/run.py'
def digest(p):return sha256(p.read_bytes()).hexdigest()
a,b=old.read_text(),new.read_text()
for first,last in [('def walk(', 'def _build_seams'),('def _build_seams','def _checkerboard_screen'),('def main()',None)]:
    assert a[a.index(first):a.index(last) if last else None]==b[b.index(first):b.index(last) if last else None]
def lines(k):return (v/(k+'.txt')).read_text().splitlines()
def row(k,tag,i=0):return [s.split() for s in lines(k) if s.startswith(tag)][i]
def improvement(a,b):return round(100*(1-b/a),2)
def finished(k,s):assert lines(k)[-1].startswith(s),k
for log,f in [('runner',new),('bound',v.parent/'interval/run.py')]:
    assert row(log,'run.py SHA256 ')[2]==digest(f)
    assert 'default timeout 600 s' in lines(log)[2]
assert runpy.run_path(str(v/'bound.py'))['build'](new)==(v.parent/'interval/run.py').read_text()
assert json.loads((v.parent/'interval/claim.json').read_text())=={'interval':['48','49']}
assert any('did not finish within 600 s' in s for s in lines('runner'))
assert any('certified:' in s and '[48, 49]' in s for s in lines('bound'))
finished('runner','Exit 1')
finished('bound','Exit 3')
print('Candidate SHA256',digest(new))
print('Full search timed out. Reduced interval 48 to 49 reproduced in',row('bound','Wall ')[1],'seconds. Review required.')
for k in ('repack','spans','split','witness','square','controls'):
    assert row(k,'SHA256 ')[1]==digest(new)
finished('controls','All integrated controls passed')
finished('spans','Translated segments 736412 including exterior excursions 83424 lost 0')
finished('repack','Packing matched on all 332000 boards')
finished('witness','Retained position domains 2439582')
finished('split','65568 options exceeded the split threshold. All 2049 layouts retained.')
for k in ('stages','compare'):
    assert row(k,'Previous SHA256 ')[2]==digest(old)
    assert row(k,'Revised SHA256 ')[2]==digest(new)
assert sum(int(s.split()[3]) for s in lines('compare') if s.startswith('positive '))==20572
for i,k in enumerate(('square','narrow')):
    assert row('stages',k+' ')[-1]==row('compare',k+' ')[-1]
    a,b=[row('stages',t+' packed ',i) for t in ('Previous','Revised')]
    assert a[3]==b[3] and int(a[7])>=int(b[7])
    for tag,r in [('Previous',a),('Revised',b)]:
        assert row('compare',tag+' packed ',i)[-1]==r[-1]
    d=row('compare','Direct placement rejected ',i)
    assert int(a[-1])-int(b[-1])==int(d[3])-int(d[7])
    print(k,'sweep admissions',a[7],b[7],'reduction percent',improvement(int(a[7]),int(b[7])))
for t in ('group-prior','group-revised','dense','benchmark','dense-reverse','benchmark-reverse'):
    assert row(t,'s100a-lookup ')[2]==digest(old)
    assert row(t,'s100a-classes ')[2]==digest(new)
for t in ('dense','benchmark'):
    rev=t+'-reverse'
    for k in (t,rev):finished(k,'Comparison of samples only.')
    times=[]
    for i in (0,1):
        for tag,n in [('narrow done ',5),('narrow after branching ',4),('Raw pairs ',6),('Nonempty families ',6)]:
            assert row(t,tag,i)[:n]==row(rev,tag,1-i)[:n]
        times.append((float(row(t,'Raw pairs ',i)[7])+float(row(rev,'Raw pairs ',1-i)[7]))/2)
    assert row(t,'Raw pairs ',0)[:6]==row(t,'Raw pairs ',1)[:6]
    assert row(t,'narrow done ',0)[2]==row(t,'narrow done ',1)[2]
    print(t,'raw pairs',row(t,'Raw pairs ')[2],'mean CPU seconds',*(round(x,4) for x in times),'reduction percent',improvement(*times))
p,q='group-prior','group-revised'
for t in (p,q):finished(t,'Group complete.')
assert row(p,'Group 38 ')==row(q,'Group 38 ')
for mode in ('prior','revised'):
    first='group-'+mode
    again='repeat-'+mode
    finished(again,'Group complete.')
    assert row(again,'s100a-lookup ')[2]==digest(old)
    assert row(again,'s100a-classes ')[2]==digest(new)
    assert row(first,'Direct checks ')==row(again,'Direct checks ')
    assert row(first,'Direct checks ')[2]==row(first,'narrow after branching ')[3]==row(again,'narrow after branching ')[3]
    assert row(first,'narrow done ')[:5]==row(again,'narrow done ')[:5]
    seen,pre,passcount=row(first,'narrow done ')[2:5]
    assert row(again,'Phase preliminary ')[3]==(seen if mode=='prior' else '0')
    assert row(again,'Phase word_late ')[3]==pre
    assert row(again,'Phase late ')[3]==passcount
    assert row(again,'Phase place ')[3]==row(first,'Direct checks ')[2]
    assert row(first,mode+' families ')[:9]==row(again,mode+' families ')[:9]
assert row('recheck','Placement SHA256 source ')[3]==digest(old)
finished('recheck','Both final multisets match their first-run hashes.')
common=int(row('recheck','Common ')[3])
for label,check in [('removed',p),('added',q)]:
    result=row('recheck',label+' occurrences ')
    assert common+int(result[2])==int(row(check,'Direct checks ')[2])
    assert result[-3:]==['successful','placements','0']
a,b=row(p,'prior families '),row(q,'revised families ')
assert a[1:9]==b[1:9] and b[8]=='79276891'
before,after=float(a[10]),float(b[10])
print('Group 38 19 9 with 1763851224 raw pairs, CPU seconds',before,after,'reduction percent',improvement(before,after))
print('Final placement counts',row(p,'Direct checks ')[2],row(q,'Direct checks ')[2],'common',common)
aa=float(row('repeat-prior','prior families ')[10])
bb=float(row('repeat-revised','revised families ')[10])
print('Group repeat CPU seconds',aa,bb,'two-run mean reduction percent',improvement(before+aa,after+bb))
assert row('square','square done ')[2:4]==['209637697']*2
assert row('square-diff','Compared ')[1]=='209637697' and row('square-diff','Removed ')[-1]=='0'
assert row('square-diff','Packed survivors ')[-1]==row('square','square done ')[4]
print('Standalone disconnected cases, witness, square and first revised group sum to',round(float(row('square','Wall ')[3])+after,3),'CPU seconds')
assert row('runner-progress','square done ')[:5]==row('square','square done ')[:5]
print('Timed square phase plus the separate first revised group sum to',round(float(row('runner-progress','square done ')[6])+after,3),'CPU seconds')
assert row('audit','Combined full narrow groups ',-1)[4:] == ['180','of','245']
assert row('audit','Combined raw pairs ',-1)[3:] == ['53999671232','of','145036294074']
print('The partial audits leave 65 complete groups outstanding. No global exact Python interval.')
