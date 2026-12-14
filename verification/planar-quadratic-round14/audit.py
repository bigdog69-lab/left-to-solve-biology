"""Independent parser. No imports of the generators or project checks."""
from fractions import Fraction as Q
import re
from pathlib import Path
eps=Q(1,10**42)
monom=[(2,0),(1,1),(0,2),(1,0),(0,1),(0,0)]
def numbers(line):return list(map(Q,re.findall(r'-?\d+(?:/\d+)?',line)))
def check(name,rates,field,centers,signs,powers,cap):
 f=name+('' if name=='TinyFive' else 'Nests')+'.lean'
 text=(Path(__file__).resolve().parent/'lean'/f).read_text()
 records=[(s,(int(x),int(y)),Q(k)) for s,x,y,k in re.findall(r'⟨\.(\w+),\((\d+),(\d+)\),\(?([\d/]+)\)?,by norm_num⟩',text)]
 assert records==rates
 assert max(sum(d) for _,d,_ in records)==cap
 assert len({(s,d) for s,d,_ in records})==len(records)
 m=[[Q(0)]*6 for _ in range(2)]
 for s,d,k in records:
  a=(0,0) if s=='empty' else (s.count('x'),s.count('y'))
  assert k>0 and a!=d
  for i in range(2):m[i][monom.index(a)]+=(d[i]-a[i])*k
 assert m==field
 assert m==[numbers(s) for s in text.split('def system : FourCycles.Field :=\n')[1].splitlines()[:2]]
 blocks=text.split('def center : Plane := ')[1:]
 assert len(blocks)==2 and centers[1][0]-centers[0][0]>Q(1,50)
 for j,bl in enumerate(blocks):
  x,y=centers[j]
  assert [x,y]==numbers(bl.splitlines()[0]) and min(x,y)>Q(1,100)
  assert all(sum(co*x**u*y**v for co,(u,v) in zip(row,monom))==0 for row in m)
  (a,b),(c,d)=[(2*p*x+q*y+u,q*x+2*r*y+v) for p,q,r,u,v,w in m]
  tr=a+d; det=a*d-b*c
  assert det>0 and tr*tr<4*det and tr*signs[j]>0
  cp=bl.split('apply trapped data system center basis ')[1].split(' valid')[0]
  clock,box,sig,_,power,_,outer=numbers(cp)
  assert clock>0 and box==Q(1,100) and sig==signs[j] and power==powers[j] and outer==14
  def read(k):return int(re.search(r'^  '+k+r' := (-?\d+)',bl,re.M)[1])
  D,nu,J,S=map(read,['D','nu','J','S'])
  assert tr==2*clock*nu/D and S==10**90 and S<=J<=4*S
  section=bl.split('  c := fun')[1].split('theorem valid')[0]
  def rows(z):return {int(k):Q(int(v),S) for k,v in re.findall(r'\| (\d+) => (-?\d+)',z)}
  C,E=map(rows,section.split('  E := fun'))
  if name=='Seven':
   assert tr==sig*Q(21,50)*eps and clock==Q(1,16)
   assert C[1]*sig==Q(672,100)*eps and Q(105,100)<-C[2]*sig<Q(106,100)
   assert E[2]<=Q(1,10**90) and E[3]<=200*eps and E[4]<=300*eps and E[5]<=153
  for n,s in [(int(power),sig),(14,-sig)]:
   lo=Q(99,100*10**n); hi=Q(101,100*10**n)
   assert sum(min(s*C[k]*lo**(2*k),s*C[k]*hi**(2*k)) for k in C)>sum(E[k]*hi**k for k in E)
  print(name,j,'trace',float(tr),'det',float(det),'sign',int(sig),'powers',int(power),int(outer))
 if name=='Seven':
  x,y=[(u+v)/2 for u,v in zip(*centers)]
  assert all(2*p*x+q*y+u==q*x+2*r*y+v==0 for p,q,r,u,v,w in m)
s=Q(5,42)+eps
check('Seven',[('xx',(3,0),1),('xy',(0,0),s),('yy',(1,2),s*s/2),('x',(0,1),1),('empty',(1,0),Q(387,800)),('y',(0,0),27*s/25),('yy',(0,3),26*s*s/25)],
 [[1,-s,s*s/2,-1,0,Q(387,800)],[0,-s,26*s*s/25,1,-27*s/25,0]],[(Q(9,10),3/(4*s)),(Q(11,10),5/(4*s))],[-1,1],[21,21],3)
r=1-eps
check('Five',[('xx',(80,77),r/162),('yy',(46,49),1/(90*r)),('xy',(0,0),1),('y',(1,0),Q(1,135)),('empty',(0,1),4*r/405)],
 [[13*r/27,-1,23/(45*r),0,Q(1,135),0],[77*r/162,-1,47/(90*r),0,-Q(1,135),4*r/405]],[(1,r),(5,13*r/3)],[1,-1],[21,20],157)
s=Q(392123372007461733086148881,6627930633837991818165032); t=12
a=t/(s+t); c=s/(s+t); g=2*a/3; i=3*c
k=(g*(s*s-1)+i*(t*t-1)-s*t+1)/(t-1);l=1+k-g-i;r=(1-2*a)/(2*i-1-k)-eps
check('TinyFive',[('xx',(5,2),a/(3*r)),('yy',(1,5),c*r),('xy',(0,0),1),('y',(0,0),k),('empty',(0,1),l/r)],
 [[a/r,-1,c*r,0,0,0],[g/r,-1,i*r,0,-k,l/r]],[(1,1/r),(s,t/r)],[-1,1],[22,21],7)
t=Q(3,53)+eps; C=Q(106,333); e=Q(205004,187701); l=Q(1895148030,3914629489)
X=Q(3869,1691);U=Q(6168,1691);b=Q(5313,1691);a=53*b/111
check('Six',[('xx',(3,0),1),('xy',(0,0),t),('yy',(1,4),C*t*t),('x',(0,1),1),('empty',(1,0),l),('y',(0,0),e*t)],
 [[1,-t,C*t*t,-1,0,l],[0,-t,2*C*t*t,1,-e*t,0]],[(X+j*a,(U+j*b)/t) for j in [-1,1]],[-1,1],[21,21],5)
for x,y,tr,disc in [(1,6,Q(-79,25),Q(-1913,4375)),(6,12,Q(6,25),Q(-14148,4375))]:
 a=Q(72,25)*x-y+Q(24,25);b=-x+Q(y,5);c=Q(132,35)*x-y;d=-x
 assert a+d==tr and tr*tr-4*(a*d-b*c)==disc
print('All four final witnesses and SharpSix traces/discriminants match documentation.')
