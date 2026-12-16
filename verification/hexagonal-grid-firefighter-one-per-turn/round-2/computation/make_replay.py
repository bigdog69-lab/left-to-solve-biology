"""Generate a replay with alternative indexing and counting. Run beside slowdown.cpp."""
from pathlib import Path
s=Path("slowdown.cpp").read_text()
def swap(x,y):
    global s
    assert s.count(x)==1
    s=s.replace(x,y)
swap("uint64_t best=~uint64_t(0);","uint64_t best=0;")
swap("if(v<best)","if(v>=best)")
swap("for(int S=63^J;S;S=(S-1)&(63^J))v=max(v,base[S]+a[J|S]);", """for(int T=J; ;T=(T+1)|J){
        v=max(v,a[T]+base[T^J]);
        if(T==63)break;
      }""")
swap("for(int S=R;;S=(S-1)&R){", "for(int J=R;;J=(J-1)&R){")
swap("(*child)[inv[step.r][R^S]]-step.base[S]", "(*child)[inv[step.r][J]]-step.base[R^J]")
swap("if(!S)break;", "if(!J)break;")
swap("  int hist[64]{},sum[64]{};","  int count[64]{},sum[64]{};")
swap("hist[s]++;","for(int S=0;S<64;S++)count[S]+=bool(S&s);")
swap("""  int all=burning.size();
  for(int i=0;i<6;i++)for(int S=0;S<64;S++)if(S>>i&1)hist[S]+=hist[S^(1<<i)];""","")
swap("all-hist[63^S]","count[S]")
swap("  for(int w:burning)state[w]=fire;","  reverse(choices.begin(),choices.end());\n  for(int w:burning)state[w]=fire;")
swap("        if(q[i]>=a)return false;", """        int room=2+l+r-w[i]-(i%2?-p:p)-(l%2!=p)-(r%2!=p);
        if(room%2 || q[i]!=a-room/2)throw logic_error("inexact rounding");
        if(room<2)return false;""")
Path("replay.cpp").write_text(s)
