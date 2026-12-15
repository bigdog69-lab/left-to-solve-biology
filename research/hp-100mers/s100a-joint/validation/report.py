"""Check saved logs against their programs and print comparable timings."""
from pathlib import Path
from hashlib import sha256
import runpy
import json

if not __debug__:raise RuntimeError('Keep assertions enabled')
v=Path(__file__).resolve().parent
old=v.parents[1]/'s100a-halves/candidate/run.py'
new=v.parent/'candidate/run.py'
def digest(p):return sha256(p.read_bytes()).hexdigest()
a,b=old.read_text(),new.read_text()
def unchanged(s):
    return (s[:s.index('def score(')],s[s.index('# Charges in local colors'):s.index('def _checkerboard_screen')],s[s.index('def word_late('):])
assert unchanged(a)==unchanged(b)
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
for k in ('halltest','local_rules','witness','differences','branches','controls','anchor'):
    assert row(k,'SHA256 ')[1]==digest(new)
finished('halltest','Verified both deficiencies for 299593 domain triples.')
finished('controls','All integrated controls passed')
finished('anchor','Partner counts passed')
finished('local_rules','Local rule checks passed.')
finished('witness','Retained position domains 2439582')
finished('differences','No differing pair yielded a counterexample.')
assert row('differences','Prior SHA256 ')[2]==digest(old)
prior,revised=[row('differences',label+' raw ') for label in ('prior','revised')]
assert prior[2]==revised[2]=='84454645'
assert int(prior[4])-int(revised[4])==int(row('differences','removed packed ')[4])-int(row('differences','added packed ')[4])
assert int(prior[-1])-int(revised[-1])==int(row('differences','Half entries ')[3])-int(row('differences','Half entries ')[5])
for side in ('removed','added'):
    n=row('differences',side+' assembled ')[2]
    assert n==row('differences',side+' done ')[2]==row('direct',side+' directly ')[3]
    assert row('direct',side+' directly ')[-1]=='0'
assert row('direct','Prior SHA256 ')[2]==digest(old)
finished('direct','All canonical differences checked')
print('Direct placement checked',row('direct','Total direct checks ')[3],'changed canonical boards with multiplicity.')
for t in ('group-prior','group-revised','dense','benchmark','dense-reverse','benchmark-reverse'):
    assert row(t,'s100a-halves ')[2]==digest(old)
    assert row(t,'s100a-joint ')[2]==digest(new)
assert row('branches','Nonempty families ')==row('dense','Nonempty families ',1)
for t in ('dense','benchmark'):
    rev=t+'-reverse'
    for k in (t,rev):finished(k,'Comparison of samples only.')
    times=[]
    for i in (0,1):
        for tag,n in [('narrow done ',5),('narrow after branching ',4),('Raw pairs ',6),('Nonempty families ',6)]:
            assert row(t,tag,i)[:n]==row(rev,tag,1-i)[:n]
        times.append((float(row(t,'Raw pairs ',i)[7])+float(row(rev,'Raw pairs ',1-i)[7]))/2)
    assert row(t,'Raw pairs ',0)[:3]==row(t,'Raw pairs ',1)[:3]
    assert int(row(t,'narrow done ',0)[2])>int(row(t,'narrow done ',1)[2])
    print(t,'raw pairs',row(t,'Raw pairs ')[2],'mean CPU seconds',*(round(x,4) for x in times),'reduction percent',improvement(*times))
for t in ('dense','benchmark'):
    times=[[],[]]
    for prefix in ('','repeat-'):
        for suffix in ('','-reverse'):
            sample=prefix+t+suffix
            finished(sample,'Comparison of samples only.')
            assert row(sample,'s100a-halves ')[2]==digest(old)
            assert row(sample,'s100a-joint ')[2]==digest(new)
            for i in (0,1):
                j=(1-i) if suffix else i
                for tag,n in [('narrow done ',5),('narrow after branching ',4),('Raw pairs ',6),('Nonempty families ',6)]:
                    assert row(t,tag,i)[:n]==row(sample,tag,j)[:n]
                times[i].append(float(row(sample,'Raw pairs ',j)[7]))
    print(t,'four-run means',*(round(sum(y)/4,5) for y in times),'reduction percent',improvement(*map(sum,times)))
assert lines('square-diff-2')[:2]==lines('repeat-square-diff-2')[:2]
assert lines('square-diff-2')[-3:-1]==lines('repeat-square-diff-2')[-3:-1]
assert lines('square-diff-2')[-1].split()[:-1]==lines('repeat-square-diff-2')[-1].split()[:-1]
finished('profile-dense','Comparison of samples only.')
for tag,n in [('s100a-halves ',3),('s100a-joint ',3),('narrow done ',5),('narrow after branching ',4),('Raw pairs ',6),('Nonempty families ',6)]:
    for i in ((0,) if tag.startswith('s100a-') else (0,1)):
        assert row('dense',tag,i)[:n]==row('profile-dense',tag,i)[:n]
for i in (0,1):
    times=[float(x.split('=')[1]) for x in row('profile-dense','CPU by phase ',i)[3:]]
    assert min(times)>0 and abs(sum(times)-float(row('profile-dense','Raw pairs ',i)[7]))<0.005
p,q='group-prior','group-revised'
for t in (p,q):
    finished(t,'Group complete.')
    label='prior' if t==p else 'revised'
    assert row(t,'Group 38 ')==row(p,'Group 38 ')
    assert row(t,'Direct checks ')[2]==row(t,'narrow after branching ')[3]
    assert row(t,label+' families ')[8]==row(t,'narrow done ')[2]
previous='../../s100a-halves/validation/group-revised'
assert row(previous,'s100a-halves ')[2]==digest(old)
assert row(previous,'revised families ')[1:9]==row(p,'prior families ')[1:9]
assert row(previous,'Direct checks ')==row(p,'Direct checks ')
assert row('recheck','Placement SHA256 source ')[3]==digest(old)
finished('recheck','Both final multisets match their first-run hashes.')
common=int(row('recheck','Common ')[3])
for label,check in [('removed',p),('added',q)]:
    result=row('recheck',label+' occurrences ')
    assert common+int(result[2])==int(row(check,'Direct checks ')[2])
    assert result[-3:]==['successful','placements','0']
a,b=row(p,'prior families '),row(q,'revised families ')
assert a[8]=='66580320'
for i in (2,4,6,8):
    print(a[i-1],a[i],b[i],'reduction percent',improvement(int(a[i]),int(b[i])))
print('Final placement counts',row(p,'Direct checks ')[2],row(q,'Direct checks ')[2],'common',common)
x,y=float(a[10]),float(b[10])
print('Group 38 19 9 with 1763851224 raw pairs, CPU seconds',x,y,'reduction percent',improvement(x,y))
for k in ('stages','compare','allocations'):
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
finished('allocations','Repeated counts agree.')
assert 'All true local subsets retained.' in lines('allocations')
assert row('allocations','Alternative SHA256 ')[2]==row('allocations','SHA256 ')[1]
for name in ('Previous','Alternative','Revised'):
    x,y=[row('allocations',name+' families ',i) for i in range(2)]
    assert x[:-1]==y[:-1] and x[8]==row('allocations','Previous families ')[8]
    print(name,'allocation experiment, assembled',x[10],'mean CPU seconds',round((float(x[-1])+float(y[-1]))/2,4))
finished('largest','Repeated counts agree.')
assert 'All true local subsets retained.' in lines('largest')
assert row('largest','Group ')[:6]==['Group','31','16','12','stride','8']
for name in ('Previous','Alternative','Revised'):
    assert row('allocations',name+' SHA256 ')==row('largest',name+' SHA256 ')
    x,y=[row('largest',name+' families ',i) for i in range(2)]
    assert x[:-1]==y[:-1] and x[8]==row('largest','Previous families ')[8]
    print(name,'largest sample, assembled',x[10],'mean CPU seconds',round((float(x[-1])+float(y[-1]))/2,4))
assert row('outstanding','Remaining ')==['Remaining','41','raw','pairs','59881596265']
assert row('outstanding','Group ')[:4]==['Group','31','16','12']
sq=row('runner-progress','square done ')
assert sq[:4]==['square','done','209637697','209637697']
assert row('runner-progress','square after branching ')[3]=='0'
assert row('square-diff','Compared ')[1]==sq[2] and row('square-diff','Removed ')[-1]=='0'
assert row('square-diff','Packed survivors ')[-1]==sq[4]
print('Timed square phase CPU seconds',sq[6])
assert row('audit','Combined full narrow groups ',-1)[4:] == ['204','of','245']
assert row('audit','Combined raw pairs ',-1)[3:] == ['85154697809','of','145036294074']
print('The partial audits leave 41 complete groups outstanding. No global exact Python interval.')
