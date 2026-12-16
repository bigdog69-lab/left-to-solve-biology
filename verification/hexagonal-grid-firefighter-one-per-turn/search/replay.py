"""Apply the subset recurrence to the C block of npnelson's pinned note."""
from pathlib import Path
from hashlib import sha256
s=Path("np.md").read_text(encoding="utf-8").split("\n~~~c\n")[1].split("\n~~~")[0]+"\n"
assert sha256(s.encode()).hexdigest()=="e43dab96e3477c21582b2c159994b9f0f1274f932953b74094797e9ccbbc9149"
s=s.replace("DEP=66, SIDE=160","DEP=101, SIDE=224")
s=s.replace("int coord[CELLS][3], assigned[CELLS], mark[CELLS], tick;",
    "int coord[CELLS][3], assigned[CELLS]; static unsigned int mark[CELLS], tick;")
s=s.replace("assert(tick<INT32_MAX);",
    "if(tick == UINT32_MAX){ memset(mark,0,sizeof(mark)); tick=0; }")
s=s.replace("int base, split, slack, share;","int base, split, slack, share, sides;")
s=s.replace("f->lo[j]-top[j],0};","f->lo[j]-top[j],0,f->lo[j]+f->lo[(j+3)%6]};")
s=s[:s.index("// At an exceptional")]+r"""
static int jobs,job;
static long long serial;
static int mincost[64], mindepth[64], minwidth[64];
static int fitdp(const Frame *f,int t,int cap,int width_mode){
    if(f->width>cap || f->guards.n>cap)return 0;
    const int M=1<<f->count;
    mincost[0]=f->guards.n;
    mindepth[0]=1;
    minwidth[0]=f->width;
    for(int mask=1;mask<M;++mask){
        int dmin=100000,cmin=100000,wmin=100000;
        for(int rem=mask;rem;rem&=rem-1){
            int j=__builtin_ctz(rem), prev=mask^(1<<j);
            if(mincost[prev]>cap)continue;
            Fan a=f->fan[j];
            int L=mincost[prev]+a.base-__builtin_popcount((unsigned)(a.share&prev));
            int depth=mx(mindepth[prev],2*(L-t)-1+a.split);
            int cost=mx(mincost[prev], L+(depth+a.split)/2);
            int dw=mx(0,(depth-a.split)/2-a.slack);
            int width=minwidth[prev]+dw;
            if(cost>cap || (width_mode && (width>cap || 2*(a.sides+dw+1)>cap)))continue;
            if(depth<dmin)dmin=depth;
            if(cost<cmin)cmin=cost;
            if(width<wmin)wmin=width;
        }
        mincost[mask]=cmin; mindepth[mask]=dmin; minwidth[mask]=wmin;
    }
    return mincost[M-1]<=cap;
}
typedef struct {int t,g,w,n,result; Fan a[6];} Record;
#define NCACHE (1u<<17)
static Record cache[NCACHE];
static int fits(const Frame *f,int t,int cap,int width_mode){
    unsigned int h=314159u+f->count+37u*f->guards.n+139u*f->width;
    for(int j=0;j<f->count;j++){
        Fan a=f->fan[j];
        h=65599u*h+a.base+101u*a.split+202u*a.slack+1009u*a.sides+7919u*a.share;
    }
    h=h*2654435761u;
    Record *r=cache+(h>>(32-17));
    if(r->w==f->width && r->g==f->guards.n && r->n==f->count && r->t==t+1 &&
        !memcmp(r->a,f->fan,f->count*sizeof(Fan)))return r->result;
    r->w=f->width; r->g=f->guards.n; r->n=f->count; r->t=t+1;
    memcpy(r->a,f->fan,f->count*sizeof(Fan));
    return r->result=fitdp(f,t,cap,width_mode);
}

"""+s[s.index("static void fans("):]
s=s.replace("    int mult=6/", "    if(t==10 && serial++%jobs!=job)return;\n    int mult=6/")
s=s.replace("    symmetry=argc==5;", """    symmetry=argc==5;
    jobs=getenv("JOBS")?atoi(getenv("JOBS")):1; job=getenv("JOB")?atoi(getenv("JOB")):0;
    assert(job>=0 && job<jobs);""")
s=s.replace("assert(10<=bound","assert(extra==0);assert(10<=bound")
s=s.replace('printf("closed budget',
    'printf("job %d of %d prefixes %lld ",job,jobs,serial); printf("closed budget')
assert sha256(s.encode()).hexdigest()=="d4bcf81f41eafc88f5aae4f5109cc47a6f2b3721002f52693ba64111ce8bb96d"
Path("branch.c").write_bytes(s.encode())
