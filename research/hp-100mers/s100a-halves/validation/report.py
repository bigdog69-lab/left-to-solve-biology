"""Check saved logs against their programs and print comparable timings."""
from pathlib import Path
from hashlib import sha256
import runpy
import json

if not __debug__:raise RuntimeError('Keep assertions enabled')
v=Path(__file__).resolve().parent
old=v.parents[1]/'s100a-classes/candidate/run.py'
new=v.parent/'candidate/run.py'
def digest(p):return sha256(p.read_bytes()).hexdigest()
a,b=old.read_text(),new.read_text()
def outside_score(s):
    return s[:s.index('def score(')],s[s.index('# Charges in local colors'):]
assert outside_score(a)==outside_score(b)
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
for k in ('local_rules','witness','differences','branches','controls','anchor'):
    assert row(k,'SHA256 ')[1]==digest(new)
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
for t in ('group-prior','group-revised','group-repeat','dense','benchmark','dense-reverse','benchmark-reverse'):
    assert row(t,'s100a-classes ')[2]==digest(old)
    assert row(t,'s100a-halves ')[2]==digest(new)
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
finished('profile-dense','Comparison of samples only.')
for tag,n in [('s100a-classes ',3),('s100a-halves ',3),('narrow done ',5),('narrow after branching ',4),('Raw pairs ',6),('Nonempty families ',6)]:
    for i in ((0,) if tag.startswith('s100a-') else (0,1)):
        assert row('dense',tag,i)[:n]==row('profile-dense',tag,i)[:n]
for i in (0,1):
    times=[float(x.split('=')[1]) for x in row('profile-dense','CPU by phase ',i)[3:]]
    assert min(times)>0 and abs(sum(times)-float(row('profile-dense','Raw pairs ',i)[7]))<0.005
p,q,r='group-prior','group-revised','group-repeat'
for t in (p,q,r):
    finished(t,'Group complete.')
    label='prior' if t==p else 'revised'
    assert row(t,'Group 38 ')==row(p,'Group 38 ')
    assert row(t,'Direct checks ')[2]==row(t,'narrow after branching ')[3]
    assert row(t,label+' families ')[8]==row(t,'narrow done ')[2]
assert row(q,'Direct checks ')==row(r,'Direct checks ')
assert row(q,'narrow done ')[:5]==row(r,'narrow done ')[:5]
assert row(q,'revised families ')[:9]==row(r,'revised families ')[:9]
previous='../../s100a-classes/validation/group-revised'
assert row(previous,'s100a-classes ')[2]==digest(old)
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
assert a[8]=='79276891' and b[8]=='66580320'
for i in (2,4,6,8):
    print(a[i-1],a[i],b[i],'reduction percent',improvement(int(a[i]),int(b[i])))
print('Final placement counts',row(p,'Direct checks ')[2],row(q,'Direct checks ')[2],'common',common)
x,y,z=float(a[10]),float(b[10]),float(row(r,'revised families ')[10])
print('Group 38 19 9 with 1763851224 raw pairs, earlier revised run CPU seconds',y)
print('Paired prior and repeat CPU seconds',x,z,'reduction percent',improvement(x,z))
assert row('runner-progress','square done ')[:5]==['square','done','209637697','209637697','185061']
assert row('runner-progress','square after branching ')[3]=='0'
print('Timed square phase CPU seconds',row('runner-progress','square done ')[6])
assert row('audit','Combined full narrow groups ',-1)[4:] == ['192','of','245']
assert row('audit','Combined raw pairs ',-1)[3:] == ['68645609398','of','145036294074']
print('The partial audits leave 53 complete groups outstanding. No global exact Python interval.')
