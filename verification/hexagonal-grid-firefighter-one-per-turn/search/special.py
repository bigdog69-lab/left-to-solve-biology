from pathlib import Path
s=Path('branch.c').read_text()
s=s.replace('static long long visits[DEP]', 'static long long comp[DEP],secondary[DEP]; static int prior[DEP];\nstatic long long visits[DEP]')
s=s.replace('static int fitdp(', '''// If any deadline exceeds the ordinary budget, all guards are spent.
// Each remaining family must then add no further distinct guard.
static int done_exception(const Frame *f,int m,int d,int width,int cap) {
    if(width>cap)return 0;
    int rem=((1<<f->count)-1)^m;
    for(int z=rem;z;z&=z-1){
        Fan a=f->fan[__builtin_ctz(z)];
        int dw=mx(0,(d-a.split)/2-a.slack);
        width+=dw;
        if(width>cap || 2*(a.sides+dw+1)>cap ||
             a.base+(d+a.split)/2>__builtin_popcount((unsigned)a.share))return 0;
    }
    while(rem){
        int old=rem;
        for(int z=rem;z;z&=z-1){
            int j=__builtin_ctz(z);
            Fan a=f->fan[j];
            if(a.base+(d+a.split)/2<=__builtin_popcount((unsigned)(a.share & ~rem)))
                rem &= ~(1<<j);
        }
        if(old==rem)return 0;
    }
    return 1;
}
static int fitdp(''')
s=s.replace('    mincost[0]=','    int exceptional=0;\n    mincost[0]=')
s=s.replace('            int depth=mx(mindepth[prev],2*(L-t)-1+a.split);','''            int d0=2*(L-t)-1+a.split;
            if(!exceptional && d0>mindepth[prev] && t+d0-1<=cap){
                for(int d=mx(d0-2,mindepth[prev]);d<d0;d++){
                    int K=t+d+1;
                    if(K>cap || mincost[prev]>K)continue;
                    int add=mx(0,(d-a.split)/2-a.slack);
                    if(2*(a.sides+1+add)>K)continue;
                    if(done_exception(f,mask,d,minwidth[prev]+add,K))exceptional=2;
                }
            }
            int depth=mx(mindepth[prev],d0);''')
s=s.replace('    return mincost[M-1]<=cap;', '    return (mincost[M-1]<=cap)|exceptional;')
i=s.index('    if(!fits(f,t,bound,mode))')
j=s.index('    f->pool.n=',i)
s=s[:i]+'''    int ok=fits(f,t,bound,mode);
    if(prior[t])comp[t]+=mult;
    if(!ok)return;
    kept[t]+=mult;
    prior[t+1]=prior[t] && (ok&1);
    if(prior[t+1])secondary[t]+=mult;
    if(f->width<=t+2 && fitdp(f,t,t+2,mode)){
        printf("unresolved exceptional turn at %d\\n",t);
        exit(3);
    }
'''+s[j:]
s=s.replace('    search(0);','    prior[0]=1; search(0);')
s=s.replace('        printf("%d %lld %lld %lld\\n",t,visits[t],kept[t],rejected[t]);','''        printf("%d %lld %lld %lld %lld\\n",t,visits[t],kept[t],comp[t],secondary[t]);''')
s=s.replace('    assert(extra==0);','    assert(extra==-1 && mode==1);')
Path('both.c').write_text(s)
