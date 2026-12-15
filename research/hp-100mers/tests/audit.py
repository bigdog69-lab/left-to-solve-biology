import pathlib,re,ast
f=pathlib.Path('../ref/a06/place.h').read_text()
orig=next(ast.literal_eval(n.value) for n in ast.parse(pathlib.Path('../verify_splits.py').read_text()).body if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None)=='seqs')
for a in 'AB':
 s=re.search(f'seq{a}\\[\\]="([^"]+)"',f).group(1)+' '
 assert s==' '+orig['AB'.index(a)]+' '
 t=''.join(('Q' if i>=2 and i<100 and s[i-1:i+2]=='HPH' else x)for i,x in enumerate(s))
 roles={}
 for i in range(1,101):
  if t[i]=='Q':
   l=i>3 and t[i-3]=='Q' and t[i-2]=='H'
   r=i<98 and t[i+3]=='Q' and t[i+2]=='H'
   role='MiddleQ' if l and r else 'PairQ' if l or r else 'Q'
  elif t[i]=='P':
   role='P'
  else:
   q=t[i-1]=='Q' or t[i+1]=='Q'
   p=t[i-1]=='P' or t[i+1]=='P'
   pair=q and (t[i-1]=='Q' and t[i+1:i+3]=='HQ' or t[i+1]=='Q' and t[i-2:i]=='QH')
   role='End' if i==100 else 'Solo' if p and q else 'Regular' if p else 'PairFlank' if pair else 'Flank' if q else 'Plain'
  roles[i]=role
 print(a,t)
 for r in ['End','Solo','Plain','Regular','Flank','PairFlank','Q','PairQ','MiddleQ','P']:
  z=[i for i in roles if roles[i]==r];print(r,z,sum(i%2 for i in z),len(z)-sum(i%2 for i in z))
 order=[int(x) for x in re.search(f'order{a}\\[\\]=\\{{([^}}]*)',f).group(1).split(',')]
 assert len(order)==len(set(order))==(68 if a=='A' else 74)
 seen=set()
 for i in order:
  if i-1 not in seen and i+1 not in seen:
   print('start',i,roles[i]);assert roles[i] in ['Solo','Regular','MiddleQ','Q','PairQ']
  seen.add(i)
  if t[i]=='P': assert any(i+delta in order and t[i+delta]=='H' for delta in (-1,1))
 absent=[i for i in roles if i not in seen]; assert all(t[i]=='P' for i in absent); print('absent',absent)
 print('QHQ:',t.count('QHQ'))
