# Verify all 94 indices in each of the three tables against the benchmark sequence.
import re
s=open("../verify_splits.py").read().split("seqs = [")[1].split('"')[1]
h=open("extend.h").read()
t="  "+s+"  "
roles={}
for i in range(7,101):
 j=i+1
 if t[j]=="P":
  roles[i]="Q" if t[j-1]==t[j+1]=="H" else "f"
 elif (t[j-2:j]=="HP" or t[j+1:j+3]=="PH"):roles[i]="N"
 elif t[j-1]=="P" or t[j+1]=="P":roles[i]="R"
 else:roles[i]="U"
for role in 'QNRUf':
 print(role,[i for i in roles if roles[i]==role])
print("Nontrivial U",[(i,roles[i-1],roles.get(i+1)) for i in roles if roles[i]=="U" and (roles[i-1]!= "U" or roles.get(i+1)!="U")])
arcs=dict((int(a),(b,c)) for a,b,c in re.findall(r'd\[(\d+)\]&=~\(\(([^)]*)\)\|\(([^)]*)\)\);',h))
children=dict((int(a),((b,c),(d,e))) for a,b,c,d,e in re.findall(r'child\[(\d+)\]=d\[\d+\]&\(\(\(([^)]*)\)&([OE])\)\|\(\(([^)]*)\)&([OE])\)\);',h))
domain=dict((int(a),((b,c),(d,e))) for a,b,c,d,e in re.findall(r'dom\[(\d+)\]=\(\(([^)]*)\)&([OE])\)\|\(\(([^)]*)\)&([OE])\);',h))
for i in range(7,101):
 j=(i-7)%47+7
 k=int(i>53)
 a=roles[i]
 phase="O" if i%2 else "E"
 expected={"f":"req","U":"notU","R":"mustN","Q":"Z","N":"Z"}[a]
 assert arcs.get(j,("Z&"+phase,"Z&"+phase))[k]==expected+"&"+phase,(i,arcs.get(j))
 expected={"f":"~X","U":"~mustN","R":"~mustN","Q":"X","N":"toN"}[a]
 assert children[j][k]==(expected,phase),(i,children.get(j))
 expected={"f":"free","U":"center" if roles.get(i+1)==roles.get(i-1)=='U' else 'U' if i==100 else ('H%d&U'%i if i in [17,89] else 'end'),"R":"RU&~ban" if i in [65,77] else "H%d&~ban"%i,"Q":"Q%d"%i,"N":"H%d"%(i if i!=45 else 43)}[a]
 assert domain[j][k]==(expected,phase),(i,domain.get(j))
print("All 282 direct mappings passed")
