"""Square-lattice S100a exact search in Python 3.12 and NumPy.

Runs the entire calculation locally without auxiliary files. All positions
including ordinary P are required in a successful final placement. The final interval refers to the maximum number of contacts.
This is a development version. Only an exhaustive successful run can give that interval.
The original benchmark walk is credited to mrcoven94 in the Left to Solve
biology repository, PRs #472 and #564.
"""
import itertools
import json
import time
from functools import cache
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

S100A = "PPPPPPHPHHPPPPPHHHPHHHHHPHHPPPPHHPPHHPHHHHHPHHHHHHHHHHPHHPHHHHHHHPPPPPPPPPPPHHHHHHHPPHPHHHPPPPPPHPHH"
WALK48 = "UUUUURURDDLDRRUUUURDDRRULUURRDRRURDDRDLLULLDRDRRDLLDDLULLURRULLLDDLDRRDDRRURRUURDDDRURULURRURULLDLU"

def walk(s, steps):
    assert len(s) == 100 and len(steps) == 99
    pos = [0j]
    for c in steps:
        pos.append(pos[-1]+dict(U=1j, D=-1j, L=-1, R=1)[c])
    assert len(set(pos)) == 100
    h = [i for i in range(100) if s[i] == 'H']
    return sum(j > i+1 and pos[j]-pos[i] in {1, -1, 1j, -1j}
               for i, j in itertools.combinations(h, 2))


def splits(s):
    # Entries of a summary count H, singleton P (Q), and H requiring P.
    def summary(ids):
        return (sum(s[i]=='H' for i in ids), sum(s[i]=='P' for i in ids),
                sum(s[i]=='H' and 'P' in s[max(0,i-1):i+2] for i in ids))
    def marked(i):
        return s[i]=='H' or 0<i<99 and s[i-1:i+2]=='HPH'
    blocks = [list(g) for k, g in itertools.groupby(range(100), marked) if k]
    assert min(map(len, blocks))==2 and 'HPHPH' not in s
    assert sum(map(len,blocks)) == 64
    whole = summary(list(itertools.chain(*blocks)))
    pairs = set()
    for k in range(1,len(blocks)):
        for subset in itertools.combinations(blocks,k):
            first = summary(list(itertools.chain(*subset)))
            pairs.add((first, tuple(a-b for a,b in zip(whole,first))))
    return pairs

def strip(width, budget):
    # A frontier holds the last H row x and a single pending mask t.
    # Track minimal additional interiors for each demand 0..9, using 64 as infinity.
    cap = 1 << width
    by_size = [[0] * (budget+1) for _ in range(width+1)]
    for k, col in enumerate(by_size):
        for d in range(budget+1):
            col[d] = max(j*min(width,k+d-j) for j in range(d+1))
    rev = [int(bin(x+cap)[3:][::-1], 2) for x in range(cap)]
    @cache
    def outgoing(x):
        choices = []
        for y in range(0 if x else 1,cap):
            cost = (y & ~(y>>1)).bit_count() + (y & ~x).bit_count()
            l, r = (y*2) % cap, y//2
            now = ~y & ((l&r) | (x&(l|r)))
            later = (x&y&l&r) | (~(y|now) & (l|r|x))
            choices.append((cost,y,y.bit_count(),now.bit_count(),later))
        return sorted(choices)

    @cache
    def feasible(x,n,d):
        out = []
        for delta,y,m,ready,later in outgoing(x):
            if delta>d or width+by_size[width][d-delta]<n:
                break
            if m<=n and n-m<=by_size[m][d-delta]:
                out.append((y,later,n-m,d-delta,ready))
        return out

    def row(x,t,n,d):
        if rev[x]<x:
            return costs(rev[x],rev[t],n,d)
        return costs(x,t,n,d)

    @cache
    def costs(x,t,n,d):
        if n==0:
            return (0,)+(64,)*9
        best = [64]*10
        for y,u,m,b,z in feasible(x,n,d):
            rest = row(y,u,m,b)
            add = (x&t&y).bit_count()
            got = z + (t&y&~x).bit_count()
            for i in range(10):
                v = add + rest[max(0,i-got)]
                if v<best[i]:
                    best[i]=v
        return tuple(best)

    @cache
    def branches(x,t,n,d,need,allow):
        out = []
        for y,u,m,b,z in feasible(x,n,d):
            a = allow - (x&t&y).bit_count()
            q = max(0,need-z-(t&y&~x).bit_count())
            if row(y,u,m,b)[q] <= a:
                out.append((y,u,m,b,q,a))
        return out

    def layouts(n,q,allow):
        # Two unused columns separate rows. Only H and its candidate sites
        # (all inside the strip) may be the centers of a local test.
        def visit(state,h,shift):
            if state[2] == 0:
                yield h
            else:
                for child in branches(*state):
                    yield from visit(child,h|(child[0]<<shift),shift+width+2)
        yield from visit((0,0,n,budget,q,allow),0,0)

    def clear():
        for f in (outgoing,feasible,costs,branches):
            f.cache_clear()
    return row,layouts,clear

def neighborhood(h, stride):
    left,right,above,below=h*2,h//2,h<<stride,h>>stride
    opp,vert=left&right,above&below
    x,y=left|right,above|below
    return opp|vert|(x&y),(opp&y)|(vert&x),opp&vert

def recheck(layouts, width, n, q, b):
    seen = conflicts = triple = 0
    for h in layouts(n,q,n-b):
        seen += 1
        two,three,four=neighborhood(h,width+2)
        x=two&~h
        force=x&~three
        assert h.bit_count()==n and x.bit_count()>=q and (h&four).bit_count()<=n-b
        if (neighborhood(force,width+2)[0]&h).bit_count()>2*(x.bit_count()-q):
            conflicts+=1
            continue
        # Each H with exactly three H neighbors has one non-H neighbor.
        # Three of these H cannot all have chain bonds to the same cell.
        # Count a fourth such H as one additional forced exception.
        r=h&three&~four
        _,three_r,four_r=neighborhood(r,width+2)
        needed=(three_r&~h).bit_count()+(four_r&~h).bit_count()
        if needed+(h&four).bit_count()>n-b:
            triple+=1
            continue
        raise AssertionError(('unexcluded layout',h))
    return (seen,conflicts,triple)


def check_disconnected():
    # p(H)=71-C. For a 49-contact improvement the budget is at most 22.
    s = S100A
    assert s.count('H')==55 and sum(s[i:i+2]=='HH' for i in range(99))==39
    assert walk(s, WALK48)==48
    print("S100a witness", WALK48, "contacts 48", flush=True)
    pairs = splits(s)
    residual = {}
    total = 0
    for d in range(3, 12):
        t = 22-d
        cases = [(a,b) for a,b in sorted(pairs)
                 if sum(a[:2])<=d*d//4 and sum(b[:2])<=t*t//4]
        if not cases:
            continue
        total += len(cases)
        row,layouts,clear=strip(t//2,t)
        for small,(n,q,b) in cases:
            if row(0,0,n,t)[q] <= n-b:
                counts=recheck(layouts,t//2,n,q,b)
                residual[t,n,q,b]=counts
        clear()
    assert residual == {(19,53,9,26):(1234316,1213310,21006), (18,52,8,25):(1576,1576,0)}
    print("S100a disconnected cases", total, residual, flush=True)




def _make_preliminary():
    import numpy as np
    _E=np.array([0x5555,0xaaaa]*10,np.uint16)[:,None]
    def _near(x):
        y=(x<<1)|(x>>1)
        y[1:]|=x[:-1]
        y[:-1]|=x[1:]
        return y
    def _ct(a):
        return np.bitwise_count(a).sum(axis=0,dtype=np.int8)
    def _deg(h):
        r=np.empty((len(h)+2,h.shape[1]),np.uint16)
        r[1:-1]=h;r[0]=r[-1]=0
        a,b,c,d=h<<1,h>>1,r[2:],r[:-2]
        z,t=a&b,c&d
        s,u=a|b,c|d
        return z|t|(s&u),(z&u)|(t&s),z&t
    def _two(h):
        r=np.empty((len(h)+2,h.shape[1]),np.uint16)
        r[1:-1]=h;r[0]=r[-1]=0
        a,b,c,d=h<<1,h>>1,r[2:],r[:-2]
        return (a&b)|(c&d)|((a|b)&(c|d))
    def screen(h):
        x,y,i=_deg(h)
        x&=~h
        i&=h
        e=_E[:len(h)]
        o=e^((_ct(h&e)==27)*np.uint16(65535))
        e=~o
        # Each degree-two X used as Q needs both its H neighbors.
        # One omission repairs conflicts at at most two H sites.
        f=x&~y
        cf=h&_two(f)
        xo,xe=_ct(x&o)-4,_ct(x&e)-5
        co,ce=2*xo-_ct(cf&e),2*xe-_ct(cf&o)
        isolated=cf&~_near(f&_two(cf))
        ok=(co>=_ct(isolated&e))&(ce>=_ct(isolated&o))
        req=x&((o*(xo==0))|(e*(xe==0)))
        must=h&_near(req&f)
        n=h&_near(x)
        no,ne=_ct(n&o),_ct(n&e)
        ok&=(no>=10)&(ne>=8)
        r=h&~(i|must|(y&_near(req)))
        # Plain odd H17 and H89 each touch one R and one N along the walk.
        nn=_near(n)
        nr=_near(r)
        mid=(h&o)&~must&nn&nr
        ok&=(_ct(mid)>=2)&(_ct((i&o)&~mid)<=11)
        ok&=(_ct(r&o)>=5)&(_ct(r&e)>=5)
        return np.flatnonzero(ok)

    def preliminary(rows):
        """Keep each layout satisfying necessary geometric conditions."""
        result=[]
        for j in range(0,rows.shape[1],3072):
            h=rows[:,j:j+3072]
            tail=len(h)
            while tail>11 and not h[tail-1].any():tail-=1
            result.append(j+screen(h[:tail]))
        return np.concatenate(result) if result else np.empty(0,np.intp)
    return preliminary

preliminary = _make_preliminary()


def _make_late():
    """Necessary conditions for a walk on an S100a board. Input is an 18 by B uint16 matrix."""
    import numpy as np

    def _lf_up(a):
        z = np.empty_like(a)
        z[1:] = a[:-1]
        z[0] = a[-1]
        return z

    def _lf_down(a):
        z = np.empty_like(a)
        z[:-1] = a[1:]
        z[-1] = a[0]
        return z

    def _lf_near(a):
        y=(a<<1)|(a>>1)
        y[1:] |= a[:-1]
        y[:-1] |= a[1:]
        y[0] |= a[-1]
        y[-1] |= a[0]
        return y

    def _lf_two(a):
        u, d, l, r = _lf_up(a), _lf_down(a), a << 1, a >> 1
        return (u & d) | (l & r) | ((u | d) & (l | r))

    def _lf_degree(a):
        u, d, l, r = _lf_up(a), _lf_down(a), a << 1, a >> 1
        ud, lr, U, L = u & d, l & r, u | d, l | r
        return ud | lr | (U & L), (ud & L) | (lr & U), ud & lr

    def _lf_pair(a, b):
        return _lf_near(a) & _lf_near(b) & _lf_two(a | b)

    def _lf_step(a, b):
        near = _lf_near
        return near(b & near(b & near(a)))

    def _lf_count(a):
        return np.bitwise_count(a).sum(axis=0, dtype=np.int16)

    def _lf_any(a):
        return np.bitwise_or.reduce(a, axis=0) != 0

    def _lf_roles(rows):
        h=rows.shape[0]
        t=h+4-(h&1)
        def count(x):return np.bitwise_count(x).sum(0,dtype=np.int8)
        def near(x):
            y=(x<<1)|(x>>1)
            y[1:] |= x[:-1]
            y[:-1] |= x[1:]
            return y
        def exterior(x):
            y=np.empty((t,x.shape[1]),np.uint16)
            y[:h]=(x<<1)|(x>>1)
            y[1:h]|=x[:-1]
            y[:h-1]|=x[1:]
            y[h]=x[-1]
            y[h+1:-1]=0
            y[-1]=x[0]
            return y
        def two(a):
            p=np.empty((h+2,a.shape[1]),np.uint16)
            p[0]=p[-1]=0
            p[1:-1]=a
            u,d,l,r=p[2:],p[:-2],a<<1,a>>1
            return (u & d) | (l & r) | ((u | d) & (l | r))
        def degree(a):
            p=np.empty((h+2,a.shape[1]),np.uint16)
            p[0]=p[-1]=0
            p[1:-1]=a
            u,d,l,r=p[2:],p[:-2],a<<1,a>>1
            ud, lr, U, L = u & d, l & r, u | d, l | r
            return ud | lr | (U & L), (ud & L) | (lr & U), ud & lr
        def pair(a,b):
            return near(a)&near(b)&two(a|b)
        def step(a,b):
            return _lf_near(b&_lf_near(b&exterior(a)))[:h]
        H=rows<<2
        pat=np.array([0x5555,0xaaaa]*(t//2),np.uint16)[:,None]
        Oall=pat^((count(H&pat[:h])==27)*np.uint16(65535))
        O=Oall[:h]
        E=~O
        X,Y,I=degree(H)
        X&=~H
        I&=H
        R3=(H&Y)&~I
        double,tr,quad=degree(R3)
        tr&=~H
        quad&=~H
        so,se=13-count(I&O),14-count(I&E)
        ao,ae=so-count(tr&E)-count(quad&E),se-count(tr&O)-count(quad&O)
        sat=(~Oall*(ao==0))|(Oall*(ae==0))
        forced=double&sat[:h]&~H
        xo,xe=count(X&O)-4,count(X&E)-5
        F=X&~Y
        cf=two(F)&H
        do,de=2*xo-count(cf&E),2*xe-count(cf&O)
        ok=(ao>=0)&(ae>=0)&(do>=0)&(de>=0)
        may=(O*(do>=2))|(E*(de>=2))
        may|=F&near(cf)&((O*(do==1))|(E*(de==1)))
        may|=F&two(cf)
        req=forced|(X&~may)|(X&((O*(xo==0))|(E*(xe==0))))
        must=H&near(req&~Y)
        ok&=~_lf_any(H&two(req&~Y))
        X&=~(F&~req&near(must))
        xo,xe=count(X&O)-4,count(X&E)-5
        ok&=(xo>=0)&(xe>=0)
        req|=X&((O*(xo==0))|(E*(xe==0)))
        must|=H&near(req&~Y)

        # At saturation, groups of two or more rigid sites need the shared
        # vacancy as Q. A lower-degree H cannot use that Q.
        N=H&((Y&near(X))|near(X&~forced))
        no,ne=count(N&O),count(N&E)
        ok&=(no>=10)&(ne>=8)
        must|=N&((O*(no==10))|(E*(ne==8)))
        free=np.full((t,H.shape[1]),65535,np.uint16)
        free[:h]=~(H|req)
        pf=free&_lf_near(free)
        pl=_lf_near(pf&~(sat&exterior(R3)))[:h]
        S=N&~Y&pl
        R=H&~must&_lf_near(pf)[:h]&(Y|pl)
        U=H&~must&(I|(O*(ao>0))|(E*(ae>0))|(R3&near(tr)))
        ok&=(count(S&O)>=2)&_lf_any(S&E)&(count(R&O)>=5)&(count(R&E)>=5)

        nR,nN=near(R),near(N)
        mid=U&O&nR&nN&two(R|N)
        center=U&two(U)
        end=U&pair(center,N|(R&O))
        last=U&E&nN
        ok&=(count(mid)>=2)&(count(mid&I)>=2-so)
        ok&=(count(center&O)>=8)&(count(center&E)>=6)&(count(end&O)>=3)&(count(end&E)>=7)
        ok&=~_lf_any(I&~(center|end|mid|last))

        nend,nmid=near(end),near(mid)
        DR,DU,DM,DD=N&nR,N&nend,N&nmid,N&nN
        RU,RM,RR=R&nend,R&nmid,R&nR
        H86=S&E&step(RU&O,pf)
        H36=R&E&nN&step(RR&O,pf)
        Q87=X&O&pair(DM,H86)
        Q19=X&O&pair(DM,DU)
        Q8=X&E&pair(DR,S)
        Q98=X&E&pair(N&near(last),S)
        Q25=X&O&pair(DR,DU)
        Q44=X&E&two(DU)
        Q38=X&E&pair(N&near(H36),DU)
        common=X&pair(DD,DU)
        Q58,Q55=common&E,common&O
        Qo,Qe=Q19|Q25|Q55|Q87,Q8|Q38|Q44|Q58|Q98
        q=Qo|Qe
        co,ce=count(Qo)-4,count(Qe)-5
        cf=H&two(q&~Y)
        ok&=(count(cf&O)<=2*ce)&(count(cf&E)<=2*co)&~_lf_any(req&~q)
        ok&=_lf_any(Q8)&_lf_any(Q19)&_lf_any(Q25)&_lf_any(Q38)&_lf_any(Q44)
        ok&=_lf_any(Q55)&_lf_any(Q58)&_lf_any(Q87)&_lf_any(Q98)
        req|=(Qo*(co==0))|(Qe*(ce==0))

        # Refine the four classes involved in adjacent HH pairs.
        P=R&near(DR)
        DR&=near(P)
        DD&=near(Q55|Q58)
        DD&=near(DD)
        DM&=near(Q19|Q87)
        DU&=near(Q19|Q25|Q38|Q44|Q55|Q58)
        S&=near(Q8|Q87|Q98)
        H86&=near(Q87)
        H36&=near(DR&near(Q38))
        H33=RR&O&step(H36,pf)
        H32=RR&E&near(H33)
        H83=RU&O&step(H86,pf)
        H99=N&O&near(last)&near(Q98)
        H7=S&O&near(Q8)
        H97=S&O&near(Q98)
        H9=DR&O&near(Q8)
        H10=P&E&near(H9)
        H26=DR&E&near(Q25)
        H27=P&O&near(H26)
        H37=DR&O&near(Q38)&near(H36)
        rn=H7|H9|H26|H37|H86|H97|H99|DD|DM|DU
        rr=H10|H27|H32|H33|H36|RM|(RU&O)
        ok&=~_lf_any((must&~rn)|(H&~(rn|rr|center|end|mid|last)))
        ok&=(count(rn&O)>=10)&(count(rn&E)>=8)
        ok&=(count((rr|rn)&O)>=15)&(count((rr|rn)&E)>=13)
        ok&=_lf_any(H83)&_lf_any(H33)&_lf_any(H36)&_lf_any(H86)
        k=np.flatnonzero(ok)
        masks=(H,Oall,req,free,pf,H7,Q8,H9,H10,RM,mid,DM,Q19,DU,end,center,Q25,H26,H27,H32,H33,H36,H37,Q38,Q44,Q55,DD,Q58,RU,H83,H86,Q87,H97,Q98,H99,last)
        def retain(x):
            if len(x)==t:return x.take(k,axis=1)
            y=np.empty((t,len(k)),np.uint16)
            y[:h]=x.take(k,axis=1)
            y[h:]=0
            return y
        return k,tuple(retain(x) for x in masks)

    def _lf_domains(masks):
        H,O,req,free,pf,H7,Q8,H9,H10,RM,mid,DM,Q19,DU,end,center,Q25,H26,H27,H32,H33,H36,H37,Q38,Q44,Q55,DD,Q58,RU,H83,H86,Q87,H97,Q98,H99,last=masks
        a=[None]*101
        a[7:11]=H7,Q8,H9,H10
        a[16:28]=RM,mid,DM,Q19,DU,end,center,end,DU,Q25,H26,H27
        a[32:60]=H32,H33,pf,pf,H36,H37,Q38,DU,end,center,end,DU,Q44,DU,end,center,center,center,center,center,center,end,DU,Q55,DD,DD,Q58,DU
        a[60:66]=end,center,center,center,end,RU
        a[77:91]=RU,end,center,center,center,end,H83,pf,pf,H86,Q87,DM,mid,RM
        a[97:101]=H97,Q98,H99,last
        for i in (*range(11,16),*range(28,32),*range(66,77),*range(91,97)):
            a[i]=free
        # The sites at i and i+47 have opposite parity. Pack both into one mask.
        E=~O
        dom=[None]*7
        for i in range(7,54):
            x,y=a[i],a[i+47]
            if i%2==0:x,y=y,x
            dom.append((x&O)|(y&E))
        return dom

    # Incoming directions can be discarded at ordinary P on extended gaps.
    _extended=(*range(11,16),*range(28,32),*range(66,77),*range(91,97))
    _n=(7,9,18,20,24,26,37,39,43,45,54,56,57,59,86,88,97,99)
    _r=(10,16,27,32,33,36,65,77,83,90)
    _q=(8,19,25,38,44,55,58,87,98)
    _reverse=(8, 11, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52)
    _reset=(13, 14, 68, 69, 70, 72, 93, 94, 95)
    def _lf_sweep(dom,start,end,O,E):
        x=dom[start]
        step=1 if start<end else -1
        for i in range(start+step,end+step,step):
            y=dom[i]
            if i-step in _reverse:
                v=l|r
                w=u|d
                l,r=((l|w)<<1)&y,((r|w)>>1)&y
                u,d=_lf_up(u|v)&y,_lf_down(d|v)&y
            elif i in _reverse:
                l,r,u,d=(x<<1)&y,(x>>1)&y,_lf_up(x)&y,_lf_down(x)&y
            else:
                dom[i]=x=_lf_near(x)&y
                continue
            dom[i]=x=l|r|u|d
            if i in _reset or i+47 in _reset:
                t=i if i in _reset else i+47
                z=x&(O if t%2 else E)
                l,r,u,d=l|z,r|z,u|z,d|z

    def _lf_union(dom,idx):
        result=dom[idx[0]].copy()
        for i in idx[1:]:
            result|=dom[i]
        return result

    def _lf_pass(dom,H,O,req):
        E=~O
        _lf_sweep(dom,7,53,O,E)
        dom[7]&=O|_lf_near(dom[53]&O)
        dom[53]&=E|_lf_near(dom[7]&E)
        _lf_sweep(dom,53,7,O,E)
        dom[53]&=E|_lf_near(dom[7]&E)
        count=_lf_count
        ok=_lf_any(dom[7]&O)&_lf_any(dom[7]&E)
        qo=O&_lf_union(dom,(19,25,8,40))
        qe=E&_lf_union(dom,(8,38,44,11,51))
        no=O&_lf_union(dom,(7,9,37,39,43,45,10,12,50,52))
        ne=E&_lf_union(dom,(18,20,24,26,7,9,39,41))
        ro=O&_lf_union(dom,(27,33,18,30,36))
        re=E&_lf_union(dom,(10,16,32,36,43))
        cq,ct=count(qo),count(qe)
        cn,cp=count(no),count(ne)
        rt,ru=ro|no,re|ne
        cr,cs=count(rt),count(ru)
        ok&=(cq>=4)&(ct>=5)&~_lf_any(req&~(qo|qe))
        ok&=(cn>=10)&(cp>=8)&(cr>=15)&(cs>=13)
        seen=np.zeros_like(H)
        for i in range(7,54):seen|=dom[i]
        ok&=~_lf_any(H&~seen)
        req=req|(qo*(cq==4))|(qe*(ct==5))
        N=(no*(cn==10))|(ne*(cp==8))
        ban=N|(rt*(cr==15))|(ru*(cs==13))
        return ok,req,N,ban

    def _lf_unique(dom,H,O,req,N,ban):
        E=~O
        used=np.zeros_like(H)
        twice=np.zeros_like(H)
        for i in range(7,54):
            z=dom[i]
            def role(j):
                if j in _r:return N
                if j in _n or j in _q:return None
                if j in _extended or j in (34,35,84,85):return req
                return ban
            a,b=role(i),role(i+47)
            if i%2==0:a,b=b,a
            if a is not None:z&=~(a&O)
            if b is not None:z&=~(b&E)
            twice|=used&z
            used|=z
        ok=~_lf_any((H|req)&~used)
        only=(H|req)&~twice
        used=np.zeros_like(H)
        keep=[]
        for i in range(7,54):
            z=dom[i]
            w=z&only
            z=w|(z&((O*~_lf_any(w&O))|(E*~_lf_any(w&E))))
            dom[i]=z
            a,b=_lf_count(z&O),_lf_count(z&E)
            one=z&((O*(a==1))|(E*(b==1)))&(H|req)
            ok&=(a>0)&(b>0)&~_lf_any(used&one)
            used|=one
            keep.append(one)
        for i in range(7,54):
            dom[i]&=~used|keep[i-7]
        return ok

    def _lf_propagate(dom,H,O,req,ids,rounds,remaining):
        for iteration in range(rounds):
            ok,req,N,ban=_lf_pass(dom,H,O,req)
            k=np.flatnonzero(ok)
            if not len(k):return ids[k]
            ids=ids[k]
            H,O,req,N,ban=(x.take(k,axis=1) for x in (H,O,req,N,ban))
            dom=[None]*7+[x.take(k,axis=1) for x in dom[7:]]
            more=_lf_unique(dom,H,O,req,N,ban)
            if iteration+1==rounds and not remaining:return ids[more]
            if not more.all():
                k=np.flatnonzero(more)
                if not len(k):return ids[k]
                ids=ids[k]
                H,O,req=(x.take(k,axis=1) for x in (H,O,req))
                dom=[None]*7+[x.take(k,axis=1) for x in dom[7:]]
        return _lf_split(dom,H,O,req,ids,remaining)

    def _lf_split(dom,H,O,req,ids,stages):
        """Branch over all locations for one Q and combine the surviving boards."""
        pos,rounds=stages[0]
        slot=7+(pos-7)%47
        phase=O if pos%2 else ~O
        opts=np.ascontiguousarray((dom[slot]&phase).T,dtype="<u2")
        boards,sites=np.nonzero(np.unpackbits(opts.view(np.uint8),axis=1,bitorder="little"))
        result=[]
        for j in range(0,len(boards),8192):
            z=boards[j:j+8192]
            loc=sites[j:j+8192]
            h,o,r=(a.take(z,axis=1) for a in (H,O,req))
            fix=np.zeros_like(h)
            fix[loc>>4,np.arange(len(loc))]=1<<(loc&15)
            # A fixed Q is interior and unavailable to every other index.
            other=~fix
            d=[None]*7+[x.take(z,axis=1)&other for x in dom[7:]]
            d[slot]=(d[slot]&(~o if pos%2 else o))|fix
            result.append(_lf_propagate(d,h,o,r|fix,ids[z],rounds,stages[1:]))
        return np.unique(np.concatenate(result)) if result else np.empty(0,np.intp)

    def _lf_arc(masks,refine=False):
        H,O,req=masks[:3]
        ids=np.arange(H.shape[1])
        dom=_lf_domains(masks)
        if refine:
            return _lf_split(dom,H,O,req,ids,((25,2),(38,2),(19,2),(87,3)))
        return _lf_propagate(dom,H,O,req,ids,3,())

    def _lf_blocks(rows,refine=False):
        """Indices of boards requiring further checking. One height group at a time."""
        kept = []
        width=8192 if refine else 131072
        for start in range(0, rows.shape[1], width):
            indices, batches = [], []
            for j in range(start, min(rows.shape[1], start+width), 8192):
                ids, masks = _lf_roles(rows[:, j:j+8192])
                if ids.size:
                    indices.append(j+ids)
                    batches.append(masks)
            if indices:
                positions = np.concatenate(indices)
                block = batches[0] if len(batches)==1 else tuple(np.concatenate(x, axis=1) for x in zip(*batches))
                batches.clear()
                for j in range(0, len(positions), 8192):
                    part = tuple(x[:, j:j+8192] for x in block)
                    keep = _lf_arc(part,refine)
                    kept.append(positions[j+keep])
                    del part
                del block
        return np.concatenate(kept) if kept else np.empty(0, dtype=np.intp)

    def late(rows,refine=False):
        """Use cyclic rectangles and at least three extra rows for projecting ordinary P."""
        result=[]
        test=np.ones(rows.shape[1],bool)
        for h in (11,13,15,18):
            shorter=np.bitwise_or.reduce(rows[h:],axis=0)==0
            ids=np.flatnonzero(test&shorter)
            if len(ids):
                keep=_lf_blocks(np.take(rows[:h],ids,axis=1),refine)
                result.append(ids[keep])
            test&=~shorter
        return np.sort(np.concatenate(result)) if result else np.empty(0,np.intp)
    return late

late = _make_late()

def _make_place():
    """Exact S100a placement on a fixed set of H cells. Python 3.10+, stdlib only.

    place(rows) returns 99 unit steps or None. Rows are unshifted integer masks
    with bit zero on the left. The board has at most 18 rows by 12 columns.
    A positive result covers the given H cells up to translation. Use this final search on the boards
    remaining after the faster necessary conditions.
    """
    from operator import index

    SEQUENCE = S100A
    _S = " " + SEQUENCE + " "
    _Q = tuple(i for i in range(2, 100) if _S[i-1:i+2] == "HPH")
    _H = tuple(i for i in range(1, 101) if _S[i] == "H")
    _PLAIN = tuple(i for i in _H if _S[i-1] != "P" and _S[i+1] != "P")
    assert len(_S) == 102 and len(_H) == 55 and len(_Q) == 9 and len(_PLAIN) == 27

    # Six blank rows and columns on each side. With both endpoints fixed, a
    # run of 11 P is within six steps of some endpoint. The prefix has 6 P.
    _D = 25
    _N = 30 * _D
    _OFFSET = 6 * _D + 6
    _E = ((1 << _N) - 1) // 3
    _O = _E << 1
    _DIR = {1: 'R', -1: 'L', _D: 'U', -_D: 'D'}
    _BIT = tuple(1 << i for i in range(_N))
    _NEAR = tuple(sum(1 << (j + delta) for delta in _DIR
                      if 0 <= j + delta < _N and
                      (abs(delta) == _D or j // _D == (j + delta) // _D))
                  for j in range(_N))


    # A diamond restricted to the required parity. Used for two-ended gaps.
    def _ball(r):
        return sum(1 << ((r + y) * _D + r + x) for y in range(-r, r + 1)
                   for x in range(abs(y) - r, r - abs(y) + 1, 2))

    def _table(r):
        m, offset = _ball(r), r * (_D + 1)
        return tuple(m << (j - offset) if j >= offset else m >> (offset - j)
                     for j in range(_N))


    _BALL = tuple(_table(r) for r in range(13))


    def _near(a):
        return (a << 1) | (a >> 1) | (a << _D) | (a >> _D)


    def _two(a):
        l, r, u, d = a << 1, a >> 1, a << _D, a >> _D
        return (l & r) | (u & d) | ((l | r) & (u | d))


    def _order():
        # Place the 64 H and Q and the four ordinary P in two-P bridges.
        order = (86, 87, 88, 89, 90, 85, 84, 83,
                 19, 18, 17, 16, 20, 21, 22, 23, 24, 25, 26, 27,
                 7, 8, 9, 10,
                 55, 56, 57, 58, 54, 59,
                 38, 37, 36, 35, 34, 33, 32, 39, 40, 41, 42, 43, 44, 45,
                 97, 98, 99, 100,
                 53, 52, 51, 50, 49, 48, 47, 46,
                 60, 61, 62, 63, 64, 65,
                 77, 78, 79, 80, 81, 82,)
        seen = set()
        plan = []
        for i in order:
            assert i not in seen
            prev = i - 1 if i - 1 in seen else i + 1 if i + 1 in seen else 0
            other = min((a for a in seen if not prev or (a-i)*(prev-i)<0),
                        key=lambda a: abs(i-a), default=0)
            if abs(i-other)>12:
                other = 0
            plan.append((i, prev, other, _BALL[abs(i-other)] if other else None,
                         i in _PLAIN))
            seen.add(i)
        assert len(seen) == 68 and seen.issuperset(_H + _Q)
        gaps = ((97,90), (77,65), (32,27), (16,10), (7,0))
        for a, b in gaps:
            assert a in seen and (not b or b in seen)
            for i in range(min(a, b)+1, max(a, b)):
                assert i not in seen and _S[i] == 'P'
                seen.add(i)
        assert len(seen) == 100
        return tuple(plan), gaps


    _PLAN, _GAPS = _order()
    _LEFT = {}
    for k in (8,20,24,30,44,48):
        remaining = {entry[0] for entry in _PLAN[k:]}
        qs = [i for i in _Q if i in remaining]
        assert all((i in remaining) == (i-1 in remaining) == (i+1 in remaining) for i in _Q)
        _LEFT[k] = (sum(i%2==0 for i in qs),sum(i%2 for i in qs))



    def _finish(at, used):
        # Complete the long gaps exactly, in order of least slack in distance.
        todo = []
        for a, b in _GAPS:
            start = at[a]
            if b:
                end = at[b]
                dist = abs(start % _D - end % _D) + abs(start // _D - end // _D)
                if dist > abs(a-b):
                    return False
                todo.append((abs(a-b)-dist, a, b))
            else:
                todo.append((20, a, b))
        todo.sort()
        plan = []
        for _, a, b in todo:
            step = 1 if b>a else -1
            for i in range(a+step, b, step):
                plan.append((i, i-step, _BALL[abs(i-b)][at[b]] if b else -1))

        def fill(k, used):
            if k == len(plan):
                return True
            i, prev, limit = plan[k]
            options = _NEAR[at[prev]] & limit & ~used
            while options:
                bit = options & -options
                options ^= bit
                at[i] = bit.bit_length()-1
                if fill(k+1, used | bit):
                    return True
            return False

        return fill(0, used)


    def _check(at, H):
        if len(set(at[1:])) != 100 or sum(_BIT[at[i]] for i in _H) != H:
            raise AssertionError("inconsistent placement")
        if any(not (_NEAR[at[i-1]] & _BIT[at[i]]) for i in range(2, 101)):
            raise AssertionError("disconnected placement")
        return ''.join(_DIR[at[i]-at[i-1]] for i in range(2, 101))


    def place(rows):
        """Return an exact S100a walk on the prescribed H sites or None."""
        H = 0
        for y, row in enumerate(rows):
            x = index(row)
            if not 0 <= x < 4096 or y >= 18:
                raise ValueError('rows must fit within 18 rows and 12 columns')
            H |= x << (_OFFSET + y*_D)
        if H.bit_count() != 55:
            return None
        # The 28-H checkerboard color has to carry the odd sequence indices.
        phase = (H & _E).bit_count()
        if phase == 28:
            odd, even = _E, _O
        elif phase == 27:
            odd, even = _O, _E
        else:
            return None
        colors = even, odd
        l, r, u, d = H << 1, H >> 1, H << _D, H >> _D
        two = (l & r) | (u & d) | ((l | r) & (u | d))
        three = (l & r & (u | d)) | (u & d & (l | r))
        interior = l & r & u & d & H
        X = two & ~H
        xe, xo = (X & even).bit_count(), (X & odd).bit_count()
        se, so = 14-(interior & even).bit_count(), 13-(interior & odd).bit_count()
        if xe < 5 or xo < 4 or se < 0 or so < 0:
            return None
        req = X & ((even if xe == 5 else 0) | (odd if xo == 4 else 0))
        forced = req & ~three
        if H & _two(forced):
            return None
        locked = H & _near(forced)
        free = ~(H | req)
        bridge = free & (l | r | u | d) & _near(free)
        accessible = _near(bridge)
        edge = H & _near(X)
        solo = edge & ~three & accessible
        if (solo & odd).bit_count() < 2 or not (solo & even):
            return None
        edge &= l | r | u | d
        regular = H & ~locked & accessible & (l | r | u | d)
        end = H & ~locked & (interior | (even if se else 0))
        plain = two & H & ~locked & (interior | (even if se else 0) | (odd if so else 0))
        double = plain & _near(plain)
        along = double & _two(plain)
        mixed = plain & odd & _near(edge) & _near(regular) & _two(edge|regular)
        if mixed.bit_count()<2:
            return None
        flank = edge & _near(mixed)
        outer = edge & _near(double)
        pair = edge & _near(edge)
        unit = edge & _near(regular)
        back = edge & _near(end)
        entry = regular & _near(mixed)
        side = regular & _near(double)
        corner = regular & _near(edge)
        tail = regular & _near(regular)
        if H & ~(solo|edge|regular|plain|end):
            return None
        dom = [0]*101
        for i in (7,86,97):
            dom[i] = solo
        for i in (9,26,37):
            dom[i] = unit
        for i in (10,27,36):
            dom[i] = corner
        for i in (20,24,39,43,45,54,59):
            dom[i] = outer
        for i in (21,23,40,42,46,53,60,64,78,82):
            dom[i] = double
        for i in (22,41,47,48,49,50,51,52,61,62,63,79,80,81):
            dom[i] = along
        dom[16] = dom[90] = entry
        dom[17] = dom[89] = mixed
        dom[18] = dom[88] = flank
        dom[32] = dom[33] = tail
        dom[35] = bridge & _near(corner)
        dom[34] = bridge & _near(tail)
        dom[85] = bridge & _near(solo)
        dom[84] = bridge & _near(side)
        dom[56] = dom[57] = pair
        dom[65] = dom[77] = dom[83] = side
        dom[99] = back
        dom[100] = end
        small = X & _near(solo)
        large = X & _near(outer)
        dom[8] = small & _near(unit) & _two(unit|solo)
        dom[19] = large & _near(flank) & _two(flank|outer)
        dom[25] = dom[38] = large & _near(unit) & _two(unit|outer)
        dom[44] = X & _two(outer)
        dom[55] = dom[58] = large & _near(pair) & _two(pair|outer)
        dom[87] = small & _near(flank) & _two(flank|solo)
        dom[98] = small & _near(back) & _two(back|solo)
        # Consecutive sites have neighboring domains in both directions.
        for a,b in ((11,16),(28,32),(66,77),(91,97)):
            dom[a:b] = [free]*(b-a)
        dom[7] &= odd
        for i in range(8,101):
            dom[i] &= _near(dom[i-1])
        if not dom[100]:
            return None
        for i in range(99,6,-1):
            dom[i] &= _near(dom[i+1])
        if not dom[7]:
            return None
        # At each cut, every unused H and every unused required Q must
        # have a role in a later block. Record the unions of those domains.
        hq = H|req
        covered = 0
        qsites = 0
        cuts = [None]*69
        for k in range(67,-1,-1):
            i = _PLAN[k][0]
            if i in _Q:
                qsites |= dom[i]
                covered |= dom[i]
            elif i in _H:
                covered |= dom[i]
            if k in (8,20,24,30,44,48):
                a,b = _LEFT[k]
                cuts[k] = (hq & ~covered, qsites, a,b)
        if hq & ~covered or (qsites & odd).bit_count()<4 or (qsites & even).bit_count()<5:
            return None

        at = [0]*101
        slip = [se,so] if even == _E else [so,se]

        def dfs(k, used):
            cut = cuts[k]
            if cut is not None:
                passed, qsites, a,b = cut
                if passed & ~used:
                    return False
                rem = H & ~used
                av = rem | _BIT[at[83]]
                if k>=30:
                    av |= _BIT[at[54]]|_BIT[at[59]]
                    if k>=44:
                        av |= _BIT[at[45]]
                if k<48:
                    openQ = qsites & ~used & _two(rem)
                    if req & ~used & ~openQ or (openQ & even).bit_count()<a or (openQ & odd).bit_count()<b:
                        return False
                    available = rem & _near(openQ)
                    if (available & odd).bit_count()<2*a or (available & even).bit_count()<2*b:
                        return False
                    no = rem & interior & ~_two(av)
                    if no and (no & odd or no & (no-1)):
                        return False
                    if rem & ~(_near(av)|solo):
                        return False
                elif rem & ~(_two(av)|regular) or rem & ~_near(av):
                    return False
            if k == 68:
                return _finish(at, used)
            i, prev, other, limit, charge = _PLAN[k]
            opts = dom[i] & ~used
            if prev:
                opts &= _NEAR[at[prev]]
            else:
                opts &= colors[i&1]
            if other:
                opts &= limit[at[other]]
            while opts:
                bit = opts & -opts
                opts ^= bit
                site = at[i] = bit.bit_length()-1
                if charge and not bit & interior:
                    c = site & 1
                    if not slip[c]:
                        continue
                    slip[c] -= 1
                    if dfs(k+1, used|bit):
                        return True
                    slip[c] += 1
                elif dfs(k+1, used|bit):
                    return True
            return False

        if dfs(0,0):
            return _check(at,H)
        return None
    return place

place = _make_place()


def check_walk():
    assert walk(S100A,WALK48) == 48
    x = y = 0
    sites=[]
    for i,letter in enumerate(S100A):
        if letter=='H':
            sites.append((x,y))
        if i < 99:
            c = WALK48[i]
            x += (c=='R')-(c=='L')
            y += (c=='U')-(c=='D')
    for t in range(8):
        board=np.zeros((18,1),np.uint16)
        a,b=zip(*[(u*(1-2*(t&1)),v*(1-(t&2))) for u,v in sites])
        if t&4:a,b=b,a
        for x,y in zip(a,b):
            board[y-min(b),0]|=1<<(x-min(a))
        if max(a)-min(a)<11:
            assert preliminary(board).tolist()==[0]
            assert late(board).tolist()==[0]
        answer=place(board[:,0].tolist())
        assert answer and walk(S100A,answer)==48
    print('Witness passed all eight orientations',flush=True)


def _make_square_boards():
    import numpy as np


    def square_boards(batch=8192):
        """Generate the S100a square cases as (18,B) uint16 row batches, B <= batch.

        Column zero is the low bit. Rows 11 through 17 are zero padding for the
        common narrow-board filters. Exhaust the generator to run the count checks.
        """
        assert batch > 0

        def interval(l, r):
            return (2 << r) - (1 << l)

        def delta(x):
            return (x & 0x555).bit_count() - (x & 0xaaa).bit_count()

        def grid(straight):
            # Also track the family of H endpoint masks attained by optimal
            # matchings of Q sites on the previous transitions.
            # Profile = [l,r], two bits for reached sides, one for the completed
            # blank crossing, and H with H neighbors above, left and right.
            # A pending blank retains the prior interval and has p = -1.
            index, states, edges = {}, [], []

            def add(l, r, sides, above, front=(0,)):
                row = interval(l, r)
                sides |= int(l == 0) | 2 * int(r == 10)
                # If the next step can only widen the interval, just the
                # two endpoints can participate in a future crossing.
                use = row if (sides&3 and l<r) or (straight and sides<4) else (
                    (0 if sides&1 else 1<<l) | (0 if sides&2 else 1<<r))
                if any(t&use==0 for t in front):front=(0,)
                profile = (l, r, sides, above & row & (row << 1) & (row >> 1), front)
                i = index.setdefault(profile, len(states))
                if i == len(states):
                    states.append(profile)
                return i

            from functools import cache
            @cache
            def match(front, x, y, blank=False):
                if blank:
                    a=x&y
                    pairs=[(a,a,bool(a&0x555))]
                else:
                    # X: an empty in x that touches a side in x and faces H on y, or vice versa
                    pairs=[]
                    for dx in (1,-1):
                        z=(((x<<1) if dx==1 else (x>>1)) & y & ~x)
                        if z:pairs.append(((z>>1 if dx==1 else z<<1),z,bool(z&0x555)))
                        z=(((y<<1) if dx==1 else (y>>1)) & x & ~y)
                        if z:pairs.append((z,(z>>1 if dx==1 else z<<1),bool(z&0xaaa)))
                assert len(pairs)<=2,pairs
                pairs=[t for t in pairs if any(m&t[0]==0 for m in front)]
                if not pairs:return 0,0,(0,)
                if len(pairs)==2:
                    (a,b,v),(c,d,w)=pairs
                    if a!=c and b!=d and any(m&(a|c)==0 for m in front):
                        return int(v+w),int(2-v-w),(b|d,)
                    assert v==w
                    return int(v),int(not v),tuple(sorted(set((b,d))))
                a,b,v=pairs[0]
                return int(v),int(not v),(b,)
            for l in range(11):
                for r in range(l, 11):
                    add(l, r, 0, 0)
            # Iterating the growing list reaches every successor of every seed.
            for i, (l, r, sides, p, front) in enumerate(states):
                blank = p == -1
                if straight and sides < 4 and not blank and (sides != 0 or l == r):
                    key = (l, r, sides, -1, front)
                    a = index.setdefault(key, len(states))
                    if a == len(states):
                        states.append(key)
                    edges.append((i,a,0,0,0,0,0,0))
                if not straight:
                    if sides == 1:
                        # The next interval lies strictly to the right.
                        for R in range(r + 1, 11):
                            y = interval(r+1, R)
                            t,tt,f=match(front,interval(l,r),y)
                            a = add(r+1, R, sides, 0,f)
                            edges.append((i,a,y.bit_count(),delta(y),0,0,t,tt))
                    if sides == 2:
                        for L in range(l):
                            y = interval(L, l-1)
                            t,tt,f=match(front,interval(l,r),y)
                            a = add(L, l-1, sides, 0,f)
                            edges.append((i,a,y.bit_count(),delta(y),0,0,t,tt))
                left = range(l, r + 1) if sides & 1 else range(l + 1)
                for L in left:
                    right = range(max(l, L), r + 1) if sides & 2 else range(r, 11)
                    for R in right:
                        y = interval(L, R)
                        if blank:
                            common = y & interval(l,r)
                            if common.bit_count() != 1:
                                continue
                            t,tt,f=match(front,interval(l,r),y,True)
                            a = add(L,R,sides|4,0,f)
                            edges.append((i,a,y.bit_count(),delta(y),0,0,t,tt))
                            continue
                        xe,xo,f=match(front,interval(l,r),y)
                        a = add(L, R, sides, interval(l, r),f)
                        edges.append((i, a, y.bit_count(), delta(y),
                                      (p & y & 0x555).bit_count(),
                                      (p & y & 0xaaa).bit_count(), xe, xo))
            assert (len(states),len(edges))==((8669,173354) if straight else (3214,82414))
            seeds = {10: []}

            for phase in range(2):
                for r in range(11):
                    for l in range(min(r, 10 - r) + 1):
                        x = interval(l, r)
                        i = index[l, r, (x & 1) | 2 * (x >> 10), 0, (0,)]
                        n = 55 - x.bit_count()
                        d = delta(x) - (1-2*phase)
                        seeds[10].append(((i, n, d, 13+phase,14-phase,4+phase,5-phase), [x]))
            return np.array([t[:4] for t in states], np.int32).T.copy(), np.array(edges, np.int32).T.copy(), seeds

        def expand(start, count):
            # Flatten adjacent index ranges. Also return the originating range.
            ends = np.cumsum(count, dtype=np.int32)
            p = np.repeat(np.arange(count.size, dtype=np.int32), count)
            q = np.arange(p.size, dtype=np.int32) + (start + count - ends).take(p)
            return p, q

        def pack(s, n, d, ie, io, xe, xo):
            # Up to 14 profile bits, then 6,5,4,4,3,3 bits. Each height is separate.
            return ((np.int64(s) << 25) | (n << 19) | ((d + 11) << 14)
                    | (ie << 10) | (io << 6) | (xe << 3) | xo)

        def unpack(keys):
            low = keys.astype(np.int32)
            return ((keys >> 25).astype(np.int32), (low >> 19) & 63,
                    ((low >> 14) & 31) - 11, (low >> 10) & 15,
                    (low >> 6) & 15, (low >> 3) & 7, low & 7)

        def dag(straight):
            st, edges, seeds = grid(straight)
            s, a, k, change, ie, io, xe, xo = edges
            first = np.searchsorted(s,np.arange(st.shape[1])).astype(np.int32)
            assert len(first) == len(set(first)) and first[-1] < len(s)
            degree = np.diff(first, append=s.size).astype(np.int32)
            assert first.size == st.shape[1]
            # Minimum additional interiors for each height, profile, number of
            # outstanding Q sites and H population. Column 56 is unreachable.
            groups=[]
            for g in range(0,len(first),1500):
                e=min(g+1500,len(first))
                f=first[g]
                end=first[e] if e<len(first) else len(s)
                groups.append((slice(g,e),slice(f,end),first[g:e]-f))
            cost = np.full((11, first.size, 10, 57), 63, np.uint8)
            cost[0, (st[2] == (7 if straight else 3)) & (st[3] != -1), 0, 0] = 0
            for h in range(1,11):
                for out,items,ptr in groups:
                    q=np.maximum(np.arange(10,dtype=np.int32)[None,:]-(xe[items]+xo[items])[:,None],0)
                    offset=57*(10*a[items,None]+q)
                    remaining=np.arange(56,dtype=np.int32)[None,:]-k[items,None]
                    idx=offset[:,:,None]+np.where(remaining<0,56,remaining)[:,None,:]
                    cp=cost[h-1].reshape(-1)[idx]
                    cp+=(ie[items]+io[items])[:,None,None].astype(np.uint8)
                    np.minimum.reduceat(cp,ptr,axis=0,out=cost[h,out,:,:56])
                    del cp,idx
                np.minimum(cost[h],63,out=cost[h])
            # Merge identical continuation states at each height. The color
            # difference and the two pairs of quotas switch reference each row.
            arcs, child = {}, np.array([], np.int64)
            for h in range(10, 0, -1):
                starts = seeds.get(h, [])
                initial = np.array([pack(*t) for t, rows in starts], np.int64)
                values = np.concatenate((initial, child))
                order = np.argsort(values, kind='stable')
                ordered = values[order]
                changed = np.r_[True,ordered[1:]!=ordered[:-1]]
                level = ordered[changed]
                ix = np.empty(len(values),np.int32)
                ix[order] = changed.cumsum(dtype=np.int32)-1
                del values,order,ordered,changed,child
                if starts:
                    seeds[h] = [(int(j), rows) for j, (_, rows) in zip(ix, starts)]
                if h < 10:
                    arcs[h + 1][1] = ix[len(starts):].astype(np.int32)
                profile, n, d, I, J, X, Y = unpack(level)
                ff, cc = first[profile], degree[profile]
                parents, children = [], []
                for lo in range(0, len(level), 30000):
                    j, u = expand(ff[lo:lo+30000], cc[lo:lo+30000])
                    j += lo
                    v = a[u]
                    n1, d1 = n[j] - k[u], change[u] - d[j]
                    i1, j1 = J[j] - io[u], I[j] - ie[u]
                    x1, y1 = np.maximum(Y[j] - xo[u], 0), np.maximum(X[j] - xe[u], 0)
                    ok = ((np.abs(d1) < h) & (n1 >= max(0, h - 1 - straight)) & (i1 >= 0) & (j1 >= 0)
                          & (cost[h-1, v, x1+y1, np.maximum(0, n1)] <= i1 + j1))
                    parents.append(j[ok])
                    children.append(pack(v[ok], n1[ok], d1[ok], i1[ok], j1[ok], x1[ok], y1[ok]))
                child = np.concatenate(children)
                arcs[h] = [np.concatenate(parents), None, level]
                del children,parents
            v, n, d, _, _, x, y = unpack(child)
            assert np.all((n == 0) & (d == 0) & (x + y == 0) & (st[2, v] == (7 if straight else 3)))
            # Every edge into height zero succeeds. Keep its final row separately.
            arcs[1][1] = np.zeros(child.size, np.int32)
            masks = interval(st[0], st[1]).astype(np.uint16)
            masks[st[3]==-1] = 0
            row = {0: masks[v]}
            sides, live = {}, np.ones(1, np.bool_)
            for h in range(1, 11):
                j, k, level = arcs[h]
                p = level >> 25
                row[h] = masks[p]
                sides[h] = st[2, p].astype(np.uint8)
                good = live[k]
                c = np.bincount(j[good], minlength=len(level)).astype(np.int32)
                arcs[h] = (np.cumsum(c, dtype=np.int32) - c, c, k[good])
                live = c > 0
            return seeds, arcs, row, sides


        rev = np.array([int(format(i, '011b')[::-1], 2) for i in range(2048)], np.uint16)
        bits = np.array([i.bit_length() - 1 for i in range(2048)], np.int8)

        def continuations():
            # Concatenate the final three rows for each source state once.
            # These rows are shared by all prefixes reaching that state.
            b, c, _ = arcs[1]
            suffix = [row[0]]
            for h in range(2, 4):
                offset, _, k = arcs[h]
                starts, count = b[k], c[k]
                b = np.r_[np.int32(0), np.cumsum(count, dtype=np.int32)][offset]
                c = np.diff(b, append=count.sum()).astype(np.int32)
                _, q = expand(starts, count)
                suffix = [np.repeat(row[h-1][k], count)] + [v[q] for v in suffix]
                del q, _
            assert int(c.sum()) == (922348 if straight else 6826737)
            left = np.zeros(c.sum(), np.uint16)
            right = left.copy()
            for j, y in enumerate(suffix, 8):
                left |= (y & 1) << j
                right |= (y >> 10) << j
            # Bits 0..10 for the unreflected bottom row. Each
            # extreme column contributes bits 8..10 in its own field.
            packed = suffix[-1].astype(np.uint32)
            packed |= left.astype(np.uint32)<<3
            packed |= right.astype(np.uint32)<<6
            return suffix, b, c, packed



        def products(prefix, state, orient):
            # Take every prefix with every suffix in its continuation list.
            start, count = b.take(state), c.take(state)
            ends = count.cumsum()
            cuts = np.unique(np.r_[0, np.searchsorted(ends, np.arange(100000, ends[-1], 100000)), len(ends)])
            pl = np.zeros(len(state), np.uint16)
            pr = pl.copy()
            for j, y in enumerate(prefix):
                pl |= (y & 1) << j
                pr |= (y >> 10) << j
            begin = prefix[0].astype(np.uint32) | (pl.astype(np.uint32)<<11) | (pr.astype(np.uint32)<<19)
            for i, j in zip(cuts, cuts[1:]):
                p, q = expand(start[i:j], count[i:j])
                p += i
                # Compare the ordered boundary word (top, bottom, left, right)
                # against its square images. The graph with a blank H row
                # uses only the four images preserving a vertical crossing.
                x,y=begin.take(p),ending.take(q)
                t=x&2047
                a=y&2047
                l=((x>>11)&255)|((y>>3)&1792)
                r=(x>>19)|((y>>6)&1792)
                tr=rev.take(t).astype(np.uint32)
                ar=rev.take(a).astype(np.uint32)
                lr=rev.take(l).astype(np.uint32)
                rr=rev.take(r).astype(np.uint32)
                def word(u,v,w,z):
                    return ((u<<11 | v).astype(np.uint64)<<22) | (w<<11 | z)
                top=word(t,a,l,r)
                ok=(top<=word(a,t,lr,rr))&(top<=word(tr,ar,r,l))&(top<=word(ar,tr,rr,lr))
                if orient:
                    ok&=(top<=word(l,r,t,a))&(top<=word(r,l,tr,ar))
                    ok&=(top<=word(lr,rr,a,t))&(top<=word(rr,lr,ar,tr))
                sel=np.flatnonzero(ok)
                p,q=p.take(sel).astype(np.intp),q.take(sel).astype(np.intp)
                for lo in range(0, len(p), batch):
                    P, Q = p[lo:lo+batch], q[lo:lo+batch]
                    z = np.zeros((18, len(P)), np.uint16)
                    for k, x in enumerate(prefix):
                        z[k] = np.take(x,P)
                    for k, x in enumerate(suffix, 8):
                        z[k] = np.take(x,Q)
                    yield z

        def visit(h, prefix, state, orient):
            if orient:
                # If the top row ends in column r, each extreme column must
                # begin by row 10-r and have its final set bit no earlier than r.
                r, y, f = bits[prefix[0]], prefix[-1], sides[h][state]
                ok = (((h > r) | (f == 3))
                      & ((h < 10-r) | (((f & 1 == 0) | (y & 1 != 0))
                                        & ((f & 2 == 0) | (y >> 10 != 0)))))
                sel=np.flatnonzero(ok)
                state = state.take(sel)
                prefix = [x.take(sel) for x in prefix]
            if not state.size:
                return
            if h == 3:
                yield from products(prefix, state, orient)
                return
            first, degree, dest = arcs[h]
            p, ix = expand(first[state], degree[state])
            child = dest.take(ix)
            rows = row[h-1].take(child)
            for lo in range(0, len(p), 100000):
                v = slice(lo, lo + 100000)
                yield from visit(h-1, [x.take(p[v]) for x in prefix] + [rows[v]], child[v], orient)

        for straight in (True, False):
            h = 10
            seeds, arcs, row, sides = dag(straight)
            suffix, b, c, ending = continuations()
            initial, seed_rows = zip(*seeds[h])
            count = 0
            for z in visit(h, list(np.array(seed_rows, np.uint16).T), np.array(initial, np.int32), not straight):
                count += z.shape[1]
                yield z
            assert count == (17562098 if straight else 192075599)
            del suffix,b,c,ending,seeds,arcs,row,sides
    return square_boards

square_boards = _make_square_boards()


def _make_square_preliminary():
    import numpy as np
    def near(x):
        y=x<<1;y|=x>>1
        y[1:]|=x[:-1];y[:-1]|=x[1:]
        return y
    def count(x):return np.bitwise_count(x).sum(0,dtype=np.int8)
    def some(x):return np.bitwise_or.reduce(x,axis=0)!=0
    def two(h):
        r=np.empty((len(h)+2,h.shape[1]),np.uint16)
        r[0]=r[-1]=0;r[1:-1]=h
        a,b,c,d=h<<1,h>>1,r[2:],r[:-2]
        return (a&b)|(c&d)|((a|b)&(c|d))
    def pair(a,b):return near(a)&near(b)&two(a|b)
    P=np.array([0x5555,0xaaaa]*6,np.uint16)[:11,None]
    def square_preliminary(h):
        """Square-only screen, 11 non-wrapping rows, generated H intervals only."""
        r=np.empty((len(h)+2,h.shape[1]),np.uint16)
        r[0]=r[-1]=0;r[1:-1]=h
        b,c,d,e=h<<1,h>>1,r[2:],r[:-2]
        # Every emitted H row is an interval, possibly empty.
        # A vacancy cannot have H neighbors both left and right.
        X=((d&e)|((b|c)&(d|e)))&~h
        I=b&c&d&e&h
        O=P^((count(h&P)==27)*np.uint16(65535))
        E=~O
        xo,xe=count(X&O)-4,count(X&E)-5
        cf=h&two(X)
        # A true Q on a tight square has precisely two H neighbors.
        # Every omitted X can resolve at most two conflicts.
        co,ce=2*xo-count(cf&E),2*xe-count(cf&O)
        ok=(co>=0)&(ce>=0)
        may=(O*(co>=2))|(E*(ce>=2))
        may|=near(cf)&((O*(co==1))|(E*(ce==1)))
        may|=two(cf)
        req=X&~may
        ok&=~some(h&two(req))
        ix=np.flatnonzero(ok)
        if not len(ix):return ix
        h,X,I,O,req=(np.take(v,ix,axis=1) for v in (h,X,I,O,req))
        must=h&near(req)
        N=h&near(X)
        R=h&~(must|I)
        so=13-count(I&O)
        # H17 and H89 each require distinct R and N neighbors.
        mid=h&O&~must&pair(R,N)
        ok=(count(mid)>=2)&(count(mid&I)>=2-so)
        return ix[ok]

    return square_preliminary

square_preliminary = _make_square_preliminary()

def _build_seams(store):
    W=10
    M=1<<W
    N=55
    MAXA=54
    P=22
    Q=9
    options=lens=even=odd=ix=None
    a=np.arange(M,dtype=np.int32)
    rev=np.asarray([int(format(int(i),f'0{W}b')[::-1],2)for i in a],dtype=np.int32)
    pc=np.asarray([int(i).bit_count()for i in a],np.uint8)

    # x is the preceding row, y the new row. Read rows with the low bit on the left.
    # t tracks uncertain sites in y. For H, these have three known H neighbors.
    # For non-H, these have one known H neighbor. Exactly known candidates are ready.
    # A pair (y,t) and its reflection share a state. The low bit of Z records the flip.

    def setup():
        x=a[:,None];y=a[None,:]
        l=(y<<1)&(M-1);r=y>>1
        ready=~y&((l&r)|(x&(l|r)))
        t=(x&y&l&r)|(~y&(l|r|x)&~ready)
        k=y*M+t;r=rev[y]*M+rev[t]
        both=np.minimum(k,r)
        cost=pc[y&~x]+pc[y&~(y<<1)]
        states,where=np.unique(both,return_inverse=True)
        z=where.reshape((M,M)).astype(np.int32)*2+(r<k)
        cost[0,0]=77
        area=np.zeros((W+1,P+1),np.uint8)
        for k in range(W+1):
            for d in range(P+1):area[k,d]=max(j*min(W,k+d-j)for j in range(d+1))
        md=np.asarray([[np.searchsorted(area[k],n)for n in range(N+1)]for k in range(W+1)],np.uint8)
        return states//M,states%M,z.ravel(),ready.astype(np.int32).ravel(),cost,md
    X,T,Z,R,C,D=setup();S=len(X);F=int(np.argmax(X>0))


    # Pre-sort new rows by feasibility threshold, for each x. If j more nonempty
    # rows follow y, the remaining budget d permits at most d-j new vertical runs.
    # D[k,m] is a lower bound on d when k sites in y must accommodate m future H.

    def order(n):
        art=np.where(pc<=n,D[pc,n-pc.astype(np.int32)],77).astype(np.uint8)
        cost=C+art
        idx=np.argsort(cost,kind='stable').astype(np.int32)
        count=np.bincount((a[:,None]*256+cost).ravel(),minlength=M*256).reshape(M,256)[:,:P+1]
        return (idx+a[:,None]*M).ravel(),np.cumsum(count.T,axis=0,dtype=np.int32)

    def arcs(v,idx,L):
        L=L[X[v]]
        v=v[L>0];L=L[L>0]
        if len(v)==0:return
        for k in range(0,len(v),4096):
            b=v[k:k+4096];l=L[k:k+4096]
            offset=l.cumsum(dtype=np.int32)-l
            row=np.repeat(np.arange(len(b),dtype=np.int32),l)
            j=idx[np.arange(len(row),dtype=np.int32)+(X[b]*M-offset)[row]]
            d=C.ravel()[j]
            y=j&(M-1)
            yield b,row,j,d,y,offset

    # Reachability is acyclic. A nonempty y decreases the residual population n.
    # An empty y preserves n but forces the next y to be nonempty. Within each
    # (n,d) bucket, x!=0 is therefore processed first in forward order.

    def reach():
        V=np.zeros((N+1,P+1,S),np.bool_)
        V[N,P,0]=True

        for n in range(N,0,-1):
            ds=np.nonzero(V[n].any(axis=1))[0]
            if len(ds)==0:continue
            oi,ns=order(n)
            for d in ds:
                u=V[n,d]
                for f,t in ((F,S),(0,F)):
                    v=np.flatnonzero(u[f:t]).astype(np.int32)+f
                    for b,row,j,c,y,o in arcs(v,oi,ns[d]):
                        V[n-pc[y].astype(np.int32),d-c.astype(np.int32),Z[j]//2]=True



        return V

    # Uncolored lower bound. Column j gives the minimum number of future H
    # interiors subject to j additional possible Q sites. Values >=63 mean
    # impossible, and 63 + 55 < 256 leaves an exact uint8 bound at every step.

    def costs(V):
        idx=np.zeros(V.shape,np.int32)
        idx[V]=np.arange(V.sum(),dtype=np.int32)+1
        # Each row stores q=0 in columns 0..Q and q=1..Q in columns Q+1..2*Q.
        # Gathering one sliding window gives all child values at max(q-dc,0).
        U=np.full((int(V.sum())+1,2*Q+1),63,np.uint8);U[idx[0][V[0]],:Q+1]=0
        views=np.lib.stride_tricks.sliding_window_view(U.ravel(),Q+1)
        for n in range(1,N+1):
            ds=np.nonzero(V[n].any(axis=1))[0]
            if len(ds)==0:continue
            oi,ns=order(n)
            for d in ds:
                u=V[n,d]
                for f,t in ((0,F),(F,S)):
                    v=np.flatnonzero(u[f:t]).astype(np.int32)+f
                    for b,row,j,c,y,o in arcs(v,oi,ns[d]):
                        assert o[-1]<len(row)
                        ch=idx[n-pc[y].astype(np.int32),d-c.astype(np.int32),Z[j]//2]
                        x=j>>W;t0=T[b][row]&y
                        dc=pc[R[j]]+pc[t0&~x];di=pc[t0&x]
                        ru=views[ch*(2*Q+1)+(Q-np.minimum(dc,Q))]+di[:,None]
                        result=np.minimum.reduceat(ru,o,axis=0)
                        U[idx[n,d,b],:Q]=result[:,:1]
                        U[idx[n,d,b],Q:]=result


        return idx,U[:,Q:].copy()

    def buildtables():
        nonlocal options,lens,even,odd,ix
        area=np.zeros((W+1,23),np.int16)
        for b in range(23):
            for j in range(b+1):area[:,b]=np.maximum(area[:,b],j*np.minimum(W,np.arange(W+1)+b-j))
        area=area[pc]
        c=pc[a]+pc[a&~(a<<1)]
        y=a[None,:]
        C16=C.astype(np.int16)
        options=np.empty((18,M,M),np.int32)
        lens=np.empty((18,M,57),np.uint16)
        for p in range(18):
            need=N-pc.astype(np.int16)-area[y,np.maximum(22-p-C16,0)]
            need=np.where(2*(p+C16)==22+c,np.maximum(need,(N+1-pc.astype(np.int16))//2),need)
            need[2*(p+C16)>22+c]=57
            need=np.maximum(need,0)
            options[p]=np.argsort(need,kind='stable').astype(np.int32)+a[:,None]*M
            lens[p]=np.bincount((need+a[:,None]*64).ravel(),minlength=M*64).reshape(M,64)[:,:57].cumsum(1)
        options=options.ravel();lens=lens.reshape(-1,57)
        even=pc[a&0x555];odd=pc[a&0xaaa]
        ix=np.arange(180_000,dtype=np.int32)


    def children(b,idx,U,start=False):
        # x is previous row at column 7, a and e counts. Orientation is physical.
        A,E,p,q,r,i,j,x=b[:8]
        k=p.astype(np.int32)*M+x
        L=lens[k,A]
        # The base row offset is constant over all children of one parent.
        n=L.cumsum(dtype=np.int32)
        if not n[-1]:return
        prev=b[8]
        l=(x<<1)&(M-1); rr=x>>1
        f0=x&l&rr&prev
        g0=~x&(l^rr^prev)&~(l&rr&prev)
        oddH=A-E
        h=0
        while h<len(n):
            base=0 if h==0 else n[h-1]
            z=np.searchsorted(n,base+len(ix),'right')
            assert z>h
            row=np.repeat(np.arange(h,z,dtype=np.int32),L[h:z])
            args=ix[:len(row)]+(k[h:z]*M-n[h:z]+L[h:z]+base).take(row-h,mode="clip")
            h=z
            t=options.take(args)
            y=(t&(M-1)).astype(np.uint16)
            aa=A.take(row)+pc.take(y)
            ee=oddH.take(row)+even.take(y)
            pp=p.take(row)+C.ravel().take(t)
            f=f0.take(row)&y
            g=g0.take(row)&y
            yq=R.take(t)
            qi=r.take(row)+even.take(yq)+odd.take(g)
            ri=q.take(row)+odd.take(yq)+even.take(g)
            ii=j.take(row)+odd.take(f)
            ji=i.take(row)+even.take(f)
            state=(N-np.minimum(aa,N))*(P+1)+P-pp
            id0=idx.ravel().take(state.astype(np.int32)*S+(Z.take(t)>>1))
            # Color of the local even sites may represent either odd or even chain indices.
            x0=4-np.minimum(qi,4)
            x1=4-np.minimum(ri,4)
            p0=(ee<=28)&(aa-ee<=27)&(ii<=13)&(ji<=14)
            p1=(ee<=27)&(aa-ee<=28)&(ii<=14)&(ji<=13)
            qneed=x0+x1+((~p0|(ri<5))&(~p1|(qi<5)))
            keep=(aa<=MAXA)&(p0|p1)&(U.ravel().take(id0*(Q+1)+qneed)+ii+ji<=27)
            if start:keep&=y<=rev[y]
            ids=np.flatnonzero(keep)
            if not len(ids):continue
            out=np.empty((len(b)+1,len(ids)),np.uint16)
            for u,v in enumerate((aa,ee,pp,qi,ri,ii,ji,y)):out[u]=v[ids]
            out[8:]=b[7:].take(row[ids],axis=1,mode="clip")
            yield out

    def add(n,b):
        assert 1<=n<=10 and len(b)==8+n
        key=(b[0]<<5)|b[1]
        order=np.argsort(key,kind="stable")
        key=key[order]
        rows=b[7:7+n]
        q=rows.take(order,axis=1,mode='clip')
        code=q[min(n,6)-1].astype(np.uint64)
        for j in range(min(n,6)-2,-1,-1):
            code<<=10
            code|=q[j]
        tail=q[6:].copy() if n>6 else None
        # The leading outer row is at index n-1. If it is palindromic
        # both orientations remain in the traversal, so do not mirror again.
        extra=q[-1]!=rev.take(q[-1],mode="clip")
        starts=np.r_[0,np.flatnonzero(key[1:]!=key[:-1])+1,len(key)]
        amounts=np.add.reduceat(extra,starts[:-1],dtype=np.int32)
        for lo,hi,ex in zip(starts,starts[1:],amounts):
            k=int(key[lo]);a,e=k>>5,k&31
            dst=store.part.setdefault((a,e,n),[])
            dst.append((code[lo:hi],tail[:,lo:hi] if tail is not None else None))
            store.num[a,e,0]+=hi-lo
            store.num[a,a-e,1]+=ex

    def visit(n,b):
        add(n,b)
        for child in children(b,idx,U):
            visit(n+1,child)

    assert __debug__ and S<65536 and X[0]==T[0]==0
    V=reach()
    idx,U=costs(V)
    del V
    buildtables()
    store.rev=rev.astype(np.uint16)
    # The extra zero row at the far end represents the empty exterior.
    for child in children(np.zeros((9,1),np.uint16),idx,U,True):
        visit(1,child[:-1])
    del visit  # release the recursive closure and its dynamic-programming tables


class SeamStore:
    """Store halves by (population, seam-local even count).

    load(A,E,top) returns fresh uint16 rows [A,E,p,X0,X1,I0,I1,
    h0,h1,...,h9]. The first board row h0 is adjacent to the join.
    All trailing board rows beyond the outermost occupied row are zero.
    E, X0 and I0 count sites where (row index + bit position) is even.
    With top=True, retain only halves with the reflected outer row no smaller.
    In this variant the outer-row restriction is placed on the lower half.
    """
    def __init__(self):
        self.part={}
        self.num=np.zeros((57,29,2),np.int64)
        _build_seams(self)


    def keys(self):
        a,e=np.nonzero(self.num.sum(2))
        return [(int(x),int(y)) for x,y in zip(a,e)]

    @staticmethod
    def _unpack(rows,out,A,E):
        n=len(rows)
        # A reflected half gets its own parity labels here.
        p=np.zeros(rows.shape[1],np.uint16)
        counts=np.zeros((4,rows.shape[1]),np.uint16)
        for k,x in enumerate(rows):
            above=np.uint16(0) if not k else rows[k-1]
            below=np.uint16(0) if k+1==n else rows[k+1]
            l=x<<1
            r=x>>1
            p+=np.bitwise_count(x&~l)+np.bitwise_count(x&~above)
            q=~x&((l&r)|(above&below)|((l|r)&(above|below)))
            i=x&l&r&above&below
            counts[k&1]+=np.bitwise_count(q&0x155)
            counts[1-(k&1)]+=np.bitwise_count(q&0x2aa)
            counts[2+(k&1)]+=np.bitwise_count(i&0x155)
            counts[3-(k&1)]+=np.bitwise_count(i&0x2aa)
        out[:,0]=A
        out[:,1]=E
        out[:,2]=p
        out[:,3:7]=counts.T
        out[:,7:7+n]=rows.T
        out[:,7+n:]=0

    def load(self,A,E,top=False):
        if not (0<=A<=55 and 0<=E<=28 and 0<=A-E<=28):
            return np.empty((0,17),np.uint16)
        size=int(self.num[A,E,0])+(0 if top else int(self.num[A,E,1]))
        out=np.empty((size,17),np.uint16)
        pos=0
        for mirror in range(1 if top else 2):
            e=A-E if mirror else E
            for n in range(1,11):
                parts=self.part.get((A,e,n))
                if not parts:continue
                code=np.concatenate([p[0] for p in parts])
                tail=np.concatenate([p[1] for p in parts],axis=1) if n>6 else None
                for lo in range(0,len(code),131072):
                    hi=min(len(code),lo+131072)
                    rows=np.empty((n,hi-lo),np.uint16)
                    chunk=code[lo:hi]
                    for k in range(min(n,6)):
                        rows[k]=(chunk>>(10*k))&1023
                    if n>6:rows[6:]=tail[:,lo:hi]
                    if mirror:
                        select=rows[-1]!=self.rev[rows[-1]]
                        rows=self.rev[rows[:,select]].T.copy().T
                    end=pos+rows.shape[1]
                    self._unpack(rows,out[pos:end],A,E)
                    pos=end
        assert pos==size
        return out


def n(mask):
    return np.bitwise_count(mask).sum(0,dtype=np.int8)
def paircount(mask,e):
    return n(mask&e),n(mask&~e)
def neigh(h,opp=0):
    z=(h<<1)|(h>>1)
    z[1:]|=h[:-1];z[:-1]|=h[1:];z[0]|=opp
    return z
def degree(h,opp=0):
    l,r=h<<1,h>>1
    u=np.empty_like(h);d=np.empty_like(h)
    u[0]=opp;u[1:]=h[:-1]
    d[-1]=0;d[:-1]=h[1:]
    a,b=l&r,u&d
    e,f=l|r,u|d
    return a|b|(e&f),(a&f)|(b&e),a&b
def two(h,opp=0):
    l,r=h<<1,h>>1
    u=np.empty_like(h);d=np.empty_like(h)
    u[0]=opp;u[1:]=h[:-1]
    d[-1]=0;d[:-1]=h[1:]
    return (l&r)|(u&d)|((l|r)&(u|d))
def select(e,a,b):
    return a*e|b*~e


def _endpoint_labels(base,n,k):
    # Number the two diagonal residues and assign each pair a distinct
    # k-subset of the n labels. For ordered codes A != B there is a label
    # in A but not B. The two spare rows allow explicit fringe comparisons.
    codes=list(itertools.combinations(range(n),k))
    assert len(codes)>=base*base
    def code(x,y):
        return codes[(((x+y)//2)%base)*base+((x-y)//2)%base]
    return tuple(np.array([sum(1<<x for x in range(16) if j in code(x,y))
                           for y in range(12)],np.uint16)[:,None] for j in range(n))

_diff_colors=_endpoint_labels(3,5,2)
_sep=_endpoint_labels(4,6,3)

# One bit per checkerboard cell in 10 by 10 H half
_rows=np.arange(1024,dtype=np.uint64)
_packrow=np.zeros((2,10,1024),dtype=np.uint64)
_edge=np.zeros(2,dtype=np.uint64)
_all=np.zeros(2,dtype=np.uint64)
_seam=np.zeros(2,dtype=np.uint64)
for y in range(10):
    for x in range(10):
        i=(x+11*y)//2
        k=(x+y)%2
        b=np.uint64(1)<<i
        _packrow[k,y]|=((_rows>>x)&1)*b
        _all[k]|=b
        if x==0 or x==9 or y==9:_edge[k]|=b
        if y==0:_seam[k]|=b
_ext=set((*range(11,16),*range(28,32),*range(66,77),*range(91,97),34,35,84,85))
seq=' '+S100A
_qs=((19,25,55,87),(8,38,44,58,98))
_ns=((7,9,37,39,43,45,57,59,97,99),(18,20,24,26,54,56,86,88))
_rs=((27,33,65,77,83),(10,16,32,36,90))
_us=((17,21,23,41,47,49,51,53,61,63,79,81,89),(22,40,42,46,48,50,52,60,62,64,78,80,82,100))
def _near(x,k):
    if k:return x|(x<<1)|(x<<6)|(x>>5)
    return x|(x>>1)|(x<<5)|(x>>6)
def _two(x,k):
    if k:a,b,c,d=x,x<<1,x<<6,x>>5
    else:a,b,c,d=x,x>>1,x<<5,x>>6
    return a&b|c&d|((a|b)&(c|d))
def _ct(x):return np.bitwise_count(x).astype(np.int8,copy=False)
def _q19_distances():
    # A nonzero anchor index is one plus a packed bit number.
    # Index zero represents all Q19 positions across the seam.
    cells=[(x,y,(x+11*y)//2,(x+y)&1) for x in range(10) for y in range(10)]
    reach=np.zeros((2,20,56),np.uint64)
    leave=np.zeros((2,56),np.uint8)
    for k in range(2):
        for x,y,i,p in cells+[(0,-1,-1,k)]:
            if k!=p:continue
            leave[k,i+1]=y+1
            items=[(abs(u-x)+abs(v-y) if i>=0 else v+1,1<<bit,q) for u,v,bit,q in cells]
            for gap in range(1,20):
                reach[k,gap,i+1]=sum(b for dist,b,c in items if dist<=gap and c==(k^(gap&1)))
    return reach,leave
_q19_reach,_q19_leave=_q19_distances()
def score(h,lo,up,x0,i0,slack,pre,odd,shared=False,hot=None):
    # local color zero is the parity of the low bit of the seam row
    rows=len(h)
    while rows>2 and not h[rows-1].any():rows-=1
    h=h[:rows]<<2
    lo=lo<<2; up=up<<2; x0=x0<<2; i0=i0<<2
    e=np.array([0x5555,0xaaaa]*10,np.uint16)[:len(h),None]
    qe,qo,se,so=slack.astype(np.int8,copy=False)
    xl,y,il=degree(h,lo)
    xl&=~h;il&=h
    x=xl.copy();hi=il.copy();yh=y.copy()
    r=h[0];l=r<<1;v=r>>1;d=h[1];u=up
    x[0]=~r&((l&v)|(d&u)|((l|v)&(d|u)))
    hi[0]=r&l&v&d&u
    yh[0]=(l&v&(d|u))|(d&u&(l|v))
    rigid=h&y&~hi
    tr2,tr,qq=degree(rigid)
    tr&=~h;qq&=~h
    ne,no=paircount(tr,e)
    ce,co=paircount(qq,e)
    be,bo=no+co,ne+ce
    de=se-be;do=so-bo
    ok=(de>=0)&(do>=0)
    conflict=h&two(xl&~yh)
    cf,cg=paircount(conflict,e)
    ok&=(cg<=2*qe)&(cf<=2*qo)
    idx=np.flatnonzero(ok)
    if not len(idx):
        return ok,np.zeros((15,len(ok)),np.int8)
    qe,qo,se,so,be,bo,de,do,up,lo,x0,i0=(a.take(idx)for a in (qe,qo,se,so,be,bo,de,do,up,lo,x0,i0))
    h,x,y,xl,hi,yh,il,tr2,tr,rigid=(a.take(idx,axis=1)for a in (h,x,y,xl,hi,yh,il,tr2,tr,rigid))
    O=e if odd else ~e
    E=~O
    sat=select(e,do<=0,de<=0)
    qs=tr2&~h&sat
    req=(xl&select(e,qe<=0,qo<=0))|qs
    conflict=conflict.take(idx,axis=1)
    pe,po=(2*qe-cg.take(idx)),(2*qo-cf.take(idx))
    req|=xl&((select(e,pe==0,po==0)&~two(conflict))|(select(e,pe<2,po<2)&~(~yh&neigh(conflict))))
    must=h&neigh(req&~yh)
    x&=~(~yh&~req&neigh(must))
    must|=conflict&select(e,qo<=1,qe<=1)
    b=h&~il
    pl=hi|(h&select(e,de>0,do>0))|(rigid&neigh(tr,~lo))
    pl&=~must
    fromH=up&~hi[0]
    fromB=up
    across=fromB&fromH
    nh=lambda a:neigh(a,up)
    nb=lambda a:neigh(a,fromB)
    bn=lambda a:neigh(a,fromH)
    bb=lambda a:neigh(a,across)
    nq=lambda a:neigh(a,x0)
    def nf(a):
        return neigh(a,~lo)
    free=~(h|req)
    prep=free&nf(free)
    prep[-1]=free[-1]
    fringe=~(rigid[-1]&select(e[-1],de<=0,do<=0))
    taken=sat&neigh(rigid)
    safe=prep&~taken
    def enter(a):
        z=prep&nh(a)
        return z&~(taken&neigh(rigid&~a))
    def exit(z):
        return (nf(z&~taken)|rigid&nf(z))
    Q=x&~qs
    N=b&((yh&nq(x))|nq(Q))
    ns=nf(safe)
    ns[-1]|=fringe
    pp=nf(prep)
    pp[-1]=65535
    S=N&~y&ns
    R=b&~must&pp&(yh|ns)
    def pair(a,b):
        return nh(a)&nh(b)&two(a|b,up)
    def bridge(a):
        z=enter(a)
        v=nf(z)
        v[-1]|=a[-1]
        w=exit(prep&v)
        w[-1]|=z[-1]|(a[-1]<<1)|(a[-1]>>1)
        return w
    mid=pl&O&nb(R)&nb(N)&two(R|N,fromB)
    center=pl&two(pl,up)
    end=pl&pair(center,N|(R&O))
    DR=N&bb(R)
    DD=N&bb(N)
    DU=N&bn(end)
    DM=N&bn(mid)
    DT=N&O&bn(pl)
    RU=R&O&bn(end)
    RR=R&bb(R)
    RM=R&E&bn(mid)
    B=S&E&bridge(RU)
    RF=R&E&bridge(RR&O)
    q87=Q&O&pair(DM,B)
    q19=x&O&pair(DM,DU)
    q25=x&O&pair(DR,DU)
    q44=x&E&two(DU,up)
    q38=x&E&pair(DR&bb(RF),DU)
    q8=Q&E&pair(S,DR)
    q98=Q&E&pair(S,DT)
    both=x&pair(DD,DU)
    q55=both&O
    q58=both&E
    D56=DD&E&nq(q55)
    D57=DD&O&nq(q58)
    q55&=nh(D56&bb(D57))
    q58&=nh(D57&bb(D56))
    D7=S&O&nq(q8)
    D97=S&O&nq(q98)
    D86=B&nq(q87)
    D9=DR&O&nq(q8)
    D26=DR&E&nq(q25)
    D37=DR&O&nq(q38)&bb(RF)
    D99=DT&nq(q98)
    D18=DM&E&nq(q19)
    D88=DM&E&nq(q87)
    D20=DU&E&nq(q19)
    D24=DU&E&nq(q25)
    D39=DU&O&nq(q38)
    D43=DU&O&nq(q44)
    D54=DU&E&nq(q55)
    D59=DU&O&nq(q58)
    def reach(a):
        return bn(pl&nh(pl&nh(pl&nb(a))))
    D56&=bb(D57)
    D57&=bb(D56)
    middle=np.vstack((free&~taken,fringe,np.full_like(fringe,65535)))
    blank=np.zeros_like(fringe)
    def link(a,k):
        z=np.vstack((enter(a),a[-1],blank))
        for _ in range(k-2):
            z=middle&nf(z)
        v=nf(z)
        w=exit(prep&v[:-2])
        w[-1]|=v[-2]
        return w
    R10=R&E&bb(D9)
    R27=R&O&bb(D26)
    R16=RM&bn(mid&pair(RM,D18))
    R90=RM&bn(mid&pair(RM,D88))
    R36=RF&bb(D37)
    R33=RR&O&bridge(R36)
    R32=RR&E&bb(R33)
    R32&=link(R27,4)
    R27&=link(R32,4)
    R33&=bb(R32)
    def diff(a,b):
        z=0
        # Orthogonal coordinate labels at distance at most four
        for f in _diff_colors:
            f=f[:len(h)]
            z=z|nh(a&f)&bridge(b&~f)
        return z
    uv=diff(R32|D37,R36|R33)
    R33&=uv
    R36&=uv
    R32&=nh(R33)
    R36&=bridge(R33)
    R16&=link(R10,5)
    # H10 and H16 are distinct even positions six steps apart.
    via10=0
    for f in _sep:
        c=f[:len(h)]
        via10=via10|~c&link(R16&c,5)
    R10&=via10
    R90&=link(D97,6)
    D97&=link(R90,6)
    RM=R16|R90
    RU&=bn(end&pair(RU,center))
    D37&=bb(R36)
    D9&=bb(R10)
    D26&=bb(R27)
    D18&=bn(mid&pair(R16,D18))
    D88&=bn(mid&pair(R90,D88))
    q87&=pair(D86,D88)
    q19&=pair(D18,D20)
    q25&=pair(D24,D26)
    q38&=pair(D37,D39)
    q8&=pair(D7,D9)
    q98&=pair(D97,D99)
    D7&=nq(q8)
    D97&=nq(q98)
    D86&=nq(q87)
    D99&=nq(q98)
    D20&=nq(q19)
    D24&=nq(q25)
    D39&=nq(q38)
    D43&=nq(q44)
    D45=DU&O&nq(q44)
    def sep4(a,b,q,r):
        v=w=0
        for f in _sep:
            c=f[:len(h)]
            i=a&nq(q&c)
            j=b&nq(r&~c)
            u=pl&nh(i)
            t=pl&nh(j)
            z=nh(pl&pair(u,t))
            v=v|i&nh(u&z)
            w=w|j&nh(t&z)
        return v,w
    v,w=sep4(D20|D39,D24|D43,q19|q38,q25|q44)
    D20&=v;D39&=v;D24&=w;D43&=w
    q19&=pair(D18,D20)
    q25&=pair(D24,D26)
    q38&=pair(D37,D39)
    q44&=pair(D43,D45)
    D18&=nq(q19);D26&=nq(q25);D37&=nq(q38)
    R27&=nh(D26)
    R36&=nh(D37)
    R33&=bridge(R36)
    R32&=nh(R33)
    R27&=link(R32,4)
    D26&=nh(R27)
    q25&=pair(D24,D26)
    D24&=nq(q25)
    D20&=reach(D24)
    q19&=pair(D18,D20)
    D18&=nq(q19)
    R16&=nh(mid&pair(R16,D18))
    R10&=link(R16,5)
    D9&=nh(R10)
    q8&=pair(D7,D9);D7&=nq(q8);D9&=nq(q8)
    R10&=nh(D9)
    R16&=link(R10,5)
    D18&=nh(mid&pair(R16,D18))
    q19&=pair(D18,D20)
    D20&=nq(q19)
    D24&=reach(D20)
    q25&=pair(D24,D26)
    D26&=nq(q25)
    R27&=nh(D26)
    R32&=link(R27,4)
    R33&=nh(R32)
    R36&=bridge(R33)
    D37&=nh(R36)
    q38&=pair(D37,D39)
    D39&=nq(q38)
    D43&=reach(D39)
    q44&=pair(D43,D45)
    D43&=nq(q44)
    D45&=nq(q44)
    D37&=nq(q38)
    RM=R16|R90
    mid&=pair(R16,D18)|pair(R90,D88)
    U=mid|end|center|(pl&E&nb(D99))
    q=q19|q25|q55|q87|q8|q38|q44|q58|q98
    d= D7|D86|D97|D56|D57|D9|D26|D37
    j= D18|D88
    k= D20|D24|D39|D43|D45|D54|D59|D99
    possible=(d|j|k)&nq(q)
    q&=~(~yh&neigh(h&~possible))
    denied=xl&~q
    conflict=h&two(q&xl&~yh)
    cf,cg=paircount(conflict,e)
    ce,co=paircount(denied,e)
    lost=conflict&~neigh(two(conflict)&q&xl&~yh)
    le,lg=paircount(lost,e)
    xe=ce+((cg+lg+1)>>1);xo=co+((cf+le+1)>>1)


    # Two different H flanks for each selected guaranteed vacancy.
    active=q&xl
    xa,xb=paircount(xl,e)
    ya,yb=paircount(neigh(active)&possible,e)
    across=active[0]&up
    yb+=np.bitwise_count(across&e[0]).astype(np.int8)
    ya+=np.bitwise_count(across&~e[0]).astype(np.int8)
    xe=np.maximum(xe,xa-(yb>>1))
    xo=np.maximum(xo,xb-(ya>>1))
    # Only Q55 can occupy an odd X site outside these three domains.
    cost=n(xl&O&~((q19|q25|q87)&q))
    if odd:xe=np.maximum(xe,cost-1)
    else:xo=np.maximum(xo,cost-1)
    rr=R10|R27|R32|R33|R36
    roles=rr|RM|RU
    forced=h&~hi&~(roles|possible)
    _,three,four=degree(rigid&~forced)
    three&=~h;four&=~h
    be=n((three&~e)|(forced&e))+n(four&~e)
    bo=n((three&e)|(forced&~e))+n(four&e)
    r0=h&~(hi|possible)
    eo=np.maximum(n(r0&E&~(RM|R32|R36))-1,n(r0&E&~RM)-3)
    oo=np.maximum(n(r0&O&~(RU|R33))-1,n(r0&O&~RU)-2)
    be=np.maximum(be,oo if odd else eo)
    bo=np.maximum(bo,eo if odd else oo)
    valid=~np.bitwise_or.reduce((h&~(roles|possible|U))|(must&~possible)|(req&~q),axis=0).astype(bool)
    valid&=(qe>=xe)&(qo>=xo)&(se>=be)&(so>=bo)
    charge=n(h&E&~(U|RM|possible))
    charge2=n(h&O&~(U|RU|possible))
    valid&=(charge<=3)&(charge2<=2)
    result=np.zeros((15,len(ok)),np.int8)
    # Branch on the local placements of Q19 plus one opposite-half case.
    ss=np.flatnonzero(valid if hot is None else valid&hot[idx])
    if shared:
        xe=2*xe
        xo=2*xo
        # One indicator unit across halves. Only Q55 can pay for it.
        if odd:xe+=(2*cost>xe)
        else:xo+=(2*cost>xo)
        xe[ss]>>=1;xo[ss]>>=1
    if len(ss):
        indexes=(np.arange(rows,dtype=np.uint16)*1024)[:,None]
        table=_packrow.reshape(2,-1)
        def pack(mask,k):
            inp=np.take(mask[:rows],ss,axis=1)
            return np.bitwise_or.reduce(table[k][((inp>>2)&1023)|indexes],axis=0)
        s=int(not odd);t=s^1
        cand=pack(q19&q,s)
        si=np.arange(len(ss))
        options=[si]
        sites=[np.zeros_like(cand)]
        while True:
            si=np.flatnonzero(cand)
            if not len(si):break
            g=cand[si]
            options.append(si)
            sites.append(g&-g)
            cand[si]=g&(g-1)
        at=np.concatenate(options)
        fx=np.concatenate(sites)
        miss=fx==0
        def get(mask,k):return pack(mask,k)[at]
        def head(mask,k):return _packrow[k,0,(mask[ss]>>2)&1023][at]
        ho=head(up,s);he=head(up,t)
        po=head(~lo,s);pe=head(~lo,t)
        xo0=head(x0,s);xe0=head(x0,t)
        A=get(xl,s);B=get(xl,t)
        reqo=get(req,s)|fx;reqe=get(req,t)
        a=get(h,s);b2=get(h,t)
        do=~get(yh,s)
        reserve=_near(fx,s)&b2&(-((fx&do)!=0).astype(np.uint64))
        live=np.ones(len(fx),bool)
        mm=[None]*101
        mm[7:11]=D7,q8,D9,R10
        mm[16:28]=R16,mid,D18,q19,D20,end,center,end,D24,q25,D26,R27
        mm[32:60]=R32,R33,free,free,R36,D37,q38,D39,end,center,end,D43,q44,D45,end,center,center,center,center,center,center,end,D54,q55,D56,D57,q58,D59
        mm[60:66]=end,center,center,center,end,RU
        mm[77:91]=RU,end,center,center,center,end,RU,free,free,D86,q87,D88,mid,R90
        mm[97:101]=D97,q98,D99,pl
        for z in _ext:mm[z]=prep if seq[z-1]=='H' or seq[z+1]=='H' else middle
        # In this half-only sweep a maximal ordinary P excursion
        # may leave the retained rows at the last H height.
        ed=_edge|_packrow[:,len(h)-1,1023]
        masks=[None]*101
        bank={}
        outside=[True]*101
        allowed=[None]*101
        vacant=(po|ed[s],pe|ed[t])
        for z in range(7,101):
            k=s^((z+1)&1)
            key=k,id(mm[z]),z in (18,20)
            if key not in bank:
                mask=get(mm[z],k)
                if z%2:mask&=~fx
                elif z not in (18,20):mask&=~reserve
                bank[key]=mask
            masks[z]=bank[key]
            if z in _ext:allowed[z]=vacant[z%2]
            elif seq[z]=='H':allowed[z]=ho if z%2==0 else he
            else:allowed[z]=xo0 if z%2==0 else xe0
        masks[19]=fx;outside[19]=miss
        # A path leaving the local rectangle carries an outside flag.
        def sweep(start,stop,step):
            x=masks[start];other=outside[start]
            state=False
            for z in range(start+step,stop+step,step):
                k=s^(z&1)
                y=masks[z]
                future=z!=stop and z not in _ext and z+step not in _ext and z-step not in _ext and seq[z-step]==seq[z+step]
                nxt=outside[z]&np.logical_or(other,x&allowed[z])
                if state:
                    v=l|r;w=u|d
                    if k:l,r,u,d=(l|w)<<1,r|w,(u|v)<<6,(d|v)>>5
                    else:l,r,u,d=l|w,(r|w)>>1,(u|v)<<5,(d|v)>>6
                    u|=allowed[z-step]*other
                    if future:
                        l&=y;r&=y;u&=y;d&=y
                        x=l|r|u|d
                    else:x=y&(l|r|u|d)
                elif future:
                    if k:l,r,u,d=(x<<1)&y,x&y,((x<<6)|allowed[z-step]*other)&y,(x>>5)&y
                    else:l,r,u,d=x&y,(x>>1)&y,((x<<5)|allowed[z-step]*other)&y,(x>>6)&y
                    x=l|r|u|d
                else:x=y&(_near(x,k)|allowed[z-step]*other)
                state=future
                masks[z]=x;outside[z]=nxt;other=nxt
            # An empty domain propagates to the endpoint of the sweep.
            live[:]&=(x!=0)|other
        # The 20 target positions are H or isolated P. A target outside
        # the local rectangle has to lie across the seam.
        anchor=_ct(fx-1)+1
        anchor[miss]=0
        distance=_q19_leave[s,anchor]
        for j in (7,8,9,10,16,17,18,20,21,22,23,24,25,26,27,32,33,36,37,38):
            gap=abs(j-19)
            masks[j]=masks[j]&_q19_reach[s,gap,anchor]
            outside[j]=distance<=gap
        sweep(100,7,-1)
        sweep(7,100,1)
        def union(group):
            z=masks[group[0]]
            for j in group[1:]:z=z|masks[j]
            return z
        def support(group):
            used=masks[group[0]]
            multi=np.uint64(0)
            for j in group[1:]:
                z=masks[j]
                multi=multi|(used&z)
                used=used|z
            return used,multi
        de=~get(yh,t)
        nn=get(must,s)
        mm=get(must,t)
        for iteration in range(2):
            if iteration:
                sweep(7,100,1)
                sweep(100,7,-1)
            for k,hh,ff,rr,qid,nid,rid,uid,need,invert in (
                (s,a,A,reqo,_qs[0],_ns[0],_rs[0],_us[0],nn,do),
                (t,b2,B,reqe,_qs[1],_ns[1],_rs[1],_us[1],mm,de)):
                (nd,nm),(rd,rm),(ud,um),(qd,qm)=map(support,(nid,rid,uid,qid))
                omit=(qe if k==0 else qo)[ss][at]
                unpaid=_ct(ff&~qd)
                qsite=rr|((ff&qd)*(unpaid==omit))
                nsite=need|(hh&~(ud|rd))
                rsite=hh&~(ud|nd)
                usite=hh&~(nd|rd)
                live&=(hh&~(ud|nd|rd)==0)&(need&~nd==0)&(rr&~qd==0)&(unpaid<=omit)
                for group,force,multi in ((qid,qsite,qm),(uid,usite,um),(nid,nsite,nm),(rid,rsite,rm)):
                    assigned=np.uint64(0)
                    single=force&~multi
                    size=np.bitwise_count(force)
                    taken=size>=len(group)
                    live&=size<=len(group)
                    legal=force|_all[k]*~taken
                    fixed=[]
                    for j in group:
                        z=masks[j]
                        lone=z&single
                        here=lone!=0
                        live&=np.bitwise_count(lone)<=1
                        outside[j]&=~(here|taken)
                        z=lone|(z&legal)*(~here)
                        live&=(z!=0)|outside[j]
                        chosen=z*((~outside[j])&(np.bitwise_count(z)==1))
                        live&=assigned&chosen==0
                        assigned=assigned|chosen
                        masks[j]=z
                        fixed.append(chosen)

                    if group!=qid:
                        for j in nid+rid+uid:
                            if j not in group:masks[j]=masks[j]&~assigned
                    skip=~assigned
                    for j,chosen in zip(group,fixed):
                        z=masks[j]
                        masks[j]=(z&skip)|chosen
                for j in _ext:
                    if ((j+1)&1)^(s^k)==0:masks[j]&=~qsite
                # Both neighboring H sites of a locked Q must be its flanks.
                lock=qsite&invert
                nb2=_near(lock,k)
                blocked=(b2 if k==s else a)&nb2
                live&=(_two(lock,k)&blocked)==0
                for j in qid:
                    allow=(~blocked)|_near(masks[j]&lock,k)
                    masks[j-1]=masks[j-1]&allow
                    masks[j+1]=masks[j+1]&allow
                if k==s:mm|=blocked
                else:nn|=blocked
        sweep(100,7,-1)
        sweep(7,100,1)
        no=union(_ns[0]);ne=union(_ns[1])
        ro=union(_rs[0]);re=union(_rs[1])
        uo=union(_us[0]);ue=union(_us[1])
        qo1=union(_qs[0]);qe1=union(_qs[1])
        live&=((no|ro|uo)==a)&((ne|re|ue)==b2)
        live&=(reqo&~qo1==0)&(reqe&~qe1==0)
        # Q19 is fixed. For either choice of whether to exclude the Q55
        # domain, find the deficiency for the two remaining labels.
        def deficiency(cells):
            v=cells&masks[25]
            w=cells&masks[87]
            return np.maximum(_ct(cells&~(v|w)),_ct(cells)-(v!=0)-(w!=0))
        ground=A&~fx
        due=deficiency(ground)
        oc=np.maximum(due-1,deficiency(ground&~masks[55]))
        ec=_ct(B&~qe1)
        e3=_ct(a&~(no|ro|get(hi,s)))
        e4=_ct(b2&~(ne|re|get(hi,t)))
        live&=(e3<=(se if odd else so)[ss][at])&(e4<=(so if odd else se)[ss][at])
        cf1=_ct(a&~(uo|no|masks[65]|masks[77]|masks[83]))
        cf2=_ct(b2&~(ue|ne|masks[16]|masks[90]))
        live&=(cf1<=2)&(cf2<=3)
        oc=np.maximum(oc,(xe if odd else xo)[ss][at])
        ec=np.maximum(ec,(xo if odd else xe)[ss][at])
        live&=(oc<=(qe if odd else qo)[ss][at])&(ec<=(qo if odd else qe)[ss][at])
        if shared:
            oc=2*oc+((np.maximum(cost[ss][at],due)>oc)|~outside[55])
            ec=2*ec+miss
        o=np.full(len(ss),100,np.int8)
        f=np.full(len(ss),100,np.int8)
        np.minimum.at(o,at,np.where(live,oc,100))
        np.minimum.at(f,at,np.where(live,ec,100))
        valid[ss]&=o<100
        xe[ss],xo[ss]=(o,f) if odd else (f,o)
    result[:,idx]=np.stack((xe,xo,be,bo,n(possible&O),n(possible&E),n(D86),n(D7|D97),n(RM),np.maximum(3-charge,0),n(q19|q87),np.maximum(2-charge2,0),n(q55),n(q58),n(q38)))
    if len(ss):

        def minimum(cost):
            arr=np.full(len(ss),100,np.int8)
            np.minimum.at(arr,at,np.where(live,cost,100))
            return arr
        def maximum(cost):return -minimum(-cost)
        aa=minimum(e3)
        bb1=minimum(e4)
        if not odd:aa,bb1=bb1,aa
        be[ss]=np.maximum(be[ss],aa)
        bo[ss]=np.maximum(bo[ss],bb1)
        result[2,idx[ss]]=be[ss]
        result[3,idx[ss]]=bo[ss]
        for j,mask in enumerate((no,ne,masks[86],masks[7]|masks[97],masks[16]|masks[90],None,masks[19]|masks[87],None,masks[55],masks[58],masks[38]),4):
            if mask is not None:result[j,idx[ss]]=maximum(_ct(mask))
        result[9,idx[ss]]=3-minimum(cf2)
        result[11,idx[ss]]=2-minimum(cf1)
    ok[idx]=valid
    return ok,result

# Charges in local colors, followed by support counts in sequence order.
_minima=(10,8,1,2,2,3,2,2,1,1,1)
_width=(6,6,6,6,6,6,2,3,3,4,3,3,2,2,2)
assert sum(_width)==60 and len(_width)==4+len(_minima)
_pairmask=np.uint64(sum(1<<(sum(_width[:j+1])-1) for j in range(len(_width))))

def _pack_cost(ch):
    v=ch[-1].astype(np.uint64)
    for k in range(len(ch)-2,-1,-1):
        v<<=_width[k];v|=ch[k].astype(np.uint64)
    return v

def setup_side(group,lower):
    off,count,ids,c=group
    v=c.copy(order='C')
    if lower:v[:4]=v[[1,0,3,2]]
    np.minimum(v[:4],16,out=v[:4])
    m=np.asarray(_minima,np.int8)[:,None]
    v[4:]=m-np.minimum(v[4:],m)
    assert v.min()>=0
    return _pack_cost(v)

def raw_pairs(top,bot,slack,stats,mirror=None,odd=True):
    a,b=top[:2];g,h=bot[:2]
    xe,xo,se,so=slack
    assert (slack>=0).all() and (se+so<=12).all() and np.max(slack)<=15
    base=np.empty((len(_width),len(xe)),np.int8)
    base[:4]=slack
    base[4:]=np.asarray(_minima,np.int8)[:,None]
    mask=_pairmask
    budgets=_pack_cost(base)|mask
    packed=top[3].ndim==1
    if not packed:A=setup_side(top,False);B=setup_side(bot,True)
    else:A=top[3];B=bot[3]
    if mirror is not None:
        # Additional four-bit lane rejects an impossible lower reflection.
        budgets|=np.uint64(13<<60)
        mask|=np.uint64(8<<60)
        if not packed:
            A|=mirror[0][top[2]].astype(np.uint64)<<60
            B|=mirror[1][bot[2]].astype(np.uint64)<<60
    # Each family has a separate product of ragged slices.
    assert not packed or mirror is not None
    k=np.floor(np.log(b)*4).astype(np.int64)
    order=np.argsort((k<<32)-h)
    bins=np.bincount(k)
    ends=bins.cumsum()
    high=np.repeat(ends,bins)
    a,b,g,h,budgets=(x[order] for x in (a,b,g,h,budgets))
    if stats is not None:
        stats[0]+=len(b); stats[1]+=int(b.astype(np.int64)@h)
    mw=150000
    room=np.arange(int(max(b.max(),h.max())),dtype=np.int32)[None,:]
    # Last element is the padding sentinel for all ragged ranges.
    A=np.append(A,np.uint64(16));B=np.append(B,np.uint64(16))
    geom=packed
    if geom:
        assert top[2].max()<2**21 and bot[2].max()<2**21
        At=top[2].astype(np.uint64)
        Bt=bot[2].astype(np.uint64)<<21
        if len(mirror)==4:
            At|=mirror[2].take(top[2]).astype(np.uint64)<<42
            Bt|=mirror[3].take(bot[2]).astype(np.uint64)<<42
        At=np.append(At,np.uint64(0))
        Bt=np.append(Bt,np.uint64(0))
    lo=0
    while lo<len(b):
        # Within a bin of upper lengths the lower lengths are nonincreasing.
        # This changes the grouping only and keeps all products.
        hi=int(high[lo])
        hi=min(hi,lo+max(1,mw//(int(b[lo:hi].max())*int(h[lo]))))
        def rect(start,length):
            n=length[lo:hi]
            off=room[:,:n.max()]
            ok=off<n[:,None]
            ids=start[lo:hi,None]+off
            return np.where(ok,ids,-1)
        li=rect(a,b);ri=rect(g,h)
        left=A.take(li);right=B.take(ri)
        if geom:lt=At.take(li);rt=Bt.take(ri)
        step=max(1,mw//((hi-lo)*right.shape[1]))
        for j in range(0,left.shape[1],step):
            y=(budgets[lo:hi,None]-left[:,j:j+step])[:,:,None]-right[:,None,:]
            y&=mask
            if geom:
                shape=lt[:,j:j+step,None]+rt[:,None,:]
                keep=np.flatnonzero(y==mask)
                if len(keep):
                    word=shape.take(keep)
                    ii=(word&0x1fffff).astype(np.int32)
                    if len(mirror)==4:
                        ii|=_accept.take((word>>42).astype(np.int32)).astype(np.int32)<<21
                    if stats is not None:stats[2]+=len(keep)
                    yield ii,((word>>21)&0x1fffff).astype(np.int32)
                continue
            v=np.flatnonzero(y==mask).astype(np.int32)
            if not len(v):continue
            q=v//y.shape[2];r=v-q*y.shape[2]
            z=q//y.shape[1];t=q-z*y.shape[1];z+=lo

            assert np.all((t+j<np.take(b,z))&(r<np.take(h,z)))
            i=np.take(a,z)+t+j;l=np.take(g,z)+r
            if stats is not None: stats[2]+=len(z)
            yield np.take(top[2],i),np.take(bot[2],l)
        lo=hi

pc=np.bitwise_count
def expand(l):
    assert l.min(initial=0)>=0 and l.sum(dtype=np.int64)<2**31
    ends=l.cumsum(dtype=np.int32)
    rows=np.repeat(np.arange(len(l),dtype=np.int32),l)
    sub=np.arange(len(rows),dtype=np.int32)-(ends-l).take(rows)
    return rows,sub
def prepare(b,top):
    p,q,r,i,j,x,a=b[:,2:9].T
    l=(x<<1)&1023; u=x>>1
    t=(a&l&u&x)|(~x&(a^l^u)&~(a&l&u))
    reached=np.bitwise_or.reduce(b[:,7:],axis=1)&1
    sig=(p.astype(np.uint64)<<1)|reached
    for bits,v in ((10,x),(10,t),(5,q),(5,r),(5,i),(5,j)):
        sig<<=bits;sig|=v
    order=np.argsort(sig,kind='stable').astype(np.int32)
    s=sig[order];del sig
    o=np.r_[0,np.flatnonzero(s[1:]!=s[:-1])+1].astype(np.int32)
    k=np.diff(o,append=len(order)).astype(np.int32)
    s=s[o]
    group,pos,ln=np.unique(s>>30,return_index=True,return_counts=True)
    px=group.astype(np.int32)
    x=px&1023
    p=px>>11;left=(px>>10)&1
    v=s.astype(np.int32)
    t=(v>>20)&1023
    q=(v>>15)&31
    r=(v>>10)&31
    i=(v>>5)&31
    j=v&31
    if not top:q,r,i,j=r,q,j,i
    val=q+(r<<8)+((14-i)<<16)+((14-j)<<24)
    return x,p,pos.astype(np.int32),ln.astype(np.int32),t,val,k,o,order,left
def project(a,b,A,B,parity):
    x,p,o,k,t,v=A[:6]
    row,off=expand(k[a])
    ar=a.take(row)
    index=o.take(ar)+off
    after=B[0].take(b.take(row))&t.take(index)
    xx=x.take(ar)
    g=after&~xx;h=after&xx
    val=v.take(index)+pc(g&parity).astype(np.int32)+(pc(g&(1023-parity)).astype(np.int32)<<8)-(pc(h&parity).astype(np.int32)<<16)-(pc(h&(1023-parity)).astype(np.int32)<<24)
    pos=(val.view(np.uint32)&np.uint32(0x80808080))==0
    keep=np.flatnonzero(pos)
    return row.take(keep),index.take(keep),val.take(keep)

# Partition each adjusted subgroup by the zero pattern of full unused X
# and interior allowances. Both partners store this key in upper colors.
SLOTS=16
class Hist:
    def __init__(self,g):
        n=len(g[5])*SLOTS
        assert n<2**31
        self.masks=np.zeros(n,np.uint64)
        self.slack=np.zeros((4,n),np.uint8)
    def record(self,side,opp,bins,partners,slack,slot,left):
        # entries are (adjusted group, slack class)
        assert SLOTS*len(side[1])<2**31
        key=bins*SLOTS+slot
        width=SLOTS*len(side[1])
        seen=np.zeros(width,np.uint64)
        np.bitwise_or.at(seen,key,opp[6].take(partners))
        weight=np.bincount(key,weights=opp[2].take(partners),minlength=width).astype(np.uint64)
        live=np.flatnonzero(seen).astype(np.int32)
        # All signature members of a live adjusted subgroup participate.
        lengths,base=side[4]
        parent=live//SLOTS
        row,within=expand(lengths[parent])
        sig=side[3].take(base.take(parent).take(row)+within)*SLOTS+(live%SLOTS).take(row)
        np.bitwise_or.at(self.masks,sig,seen.take(live).take(row))
        np.add.at(self.masks,sig,weight.take(live).take(row)<<40)
        for j in range(4):
            cap=np.zeros(width,np.uint8)
            np.maximum.at(cap,key,((slack>>(8*j))&255).astype(np.uint8))
            np.maximum.at(self.slack[j if left else (j^1)],sig,cap.take(live).take(row))
        rename=np.empty(width,np.int32)
        rename[live]=np.arange(len(live),dtype=np.int32)
        return sig,row,len(live),rename.take(key)

def proj(a,b,A,B,parity):
    row,index,v=project(a,b,A,B,parity)
    if len(row)==0:return None
    k=(row.astype(np.uint64)<<32)|v.astype(np.uint32)
    order=np.argsort(k,kind='stable').astype(np.int32)
    k=k.take(order)
    start=np.r_[0,np.flatnonzero(k[1:]!=k[:-1])+1].astype(np.int32)
    u=k.take(start)
    groups=np.bincount((u>>32).astype(np.int32),minlength=len(a)).astype(np.int32)
    length=np.diff(start,append=len(k)).astype(np.int32)
    # Hist.record only needs the run lengths and starts, not an inverse map.
    inv=(length,start)
    idx=index.take(order)
    wt=np.add.reduceat(A[6].take(idx),start,dtype=np.int64)
    labels=row.take(order)
    actual=a.take(labels)
    facing=B[0].take(b.take(labels))
    x=A[0].take(actual).astype(np.uint64)
    t=A[4].take(idx).astype(np.uint64)
    add=facing.astype(np.uint64)&t
    interior=x&add
    possible=~x&(add|((~t)&((x<<1)|(x>>1))))&1023
    fields=x|((1023-x)<<10)|(possible<<20)|(interior<<30)
    flags=np.bitwise_or.reduceat(fields,start)
    return groups,u.astype(np.int32),wt,idx,inv,None,flags

def census(L,R,A,saved,odd):
    # H population determines which color has 28 H, 4 Q, 13 plain H.
    # Each byte sum for plain H is 28 minus the joined interior count.
    target=np.int32(0x0e0f0504 if odd else 0x0f0e0405)
    bias=np.uint32(0x80808080-int(target))
    x,p,o,k,t,v,m=L[:7]
    y,h,u,z,w,j,n=R[:7]
    e=2*p-pc(x)-pc(x&~(x<<1))
    f=2*h-pc(y)-pc(y&~(y<<1))
    G=Hist(L);H=Hist(R)
    work=np.zeros(7,np.int64)
    for offset in range(0,len(x),500):
        cost=p[offset:offset+500,None]+h[None,:]-pc(x[offset:offset+500,None]&y[None,:])
        tt=slice(offset,offset+500)
        ok=(cost<=22)&(e[tt,None]<=cost)&(f[None,:]<cost)
        ok&=(e[tt,None]<cost)|(2*A>=55+pc(x[tt,None]))
        ok&=((L[9][tt,None]|R[9][None,:])!=0)
        a,b=np.where(ok)
        a=a.astype(np.int32)+offset;b=b.astype(np.int32)
        bound=(k[a].astype(np.int64)*z[b]).cumsum()
        stop=0
        while stop<len(a):
            lo=stop
            stop=max(lo+1,int(np.searchsorted(bound,(bound[lo-1] if lo else 0)+1350000,side='right')))
            ar=a[lo:stop];br=b[lo:stop]
            g=proj(ar,br,L,R,0x155);h0=proj(br,ar,R,L,0x2aa)
            if g is None or h0 is None:continue
            l1,b1,w1=g[:3]
            l2,b2,w2=h0[:3]
            products=l1.astype(np.int64)*l2
            assert products.sum() < 2**31 and products.max(initial=0) < 2**31
            row,off=expand(products.astype(np.int32))
            if not len(row):continue
            widths=l2.take(row)
            q=off//widths
            ia=(l1.cumsum(dtype=np.int32)-l1).take(row)+q
            ib=(l2.cumsum(dtype=np.int32)-l2).take(row)+off-q*widths
            total=b1.take(ia)+b2.take(ib)
            keep=np.flatnonzero(((total.view(np.uint32)+bias)&np.uint32(0x80808080))==np.uint32(0x80808080))
            ga=ia.take(keep);gb=ib.take(keep)
            a0=np.bincount(ga,minlength=len(b1))>0;b0=np.bincount(gb,minlength=len(b2))>0
            if not len(ga):
                work[1]+=len(total)
                continue
            slack=total.take(keep)-target

            slot=((slack&255)>0).astype(np.int32)+2*((slack&0xff00)>0)
            slot+=4*((slack&0xff0000)>0)+8*((slack&0x7f000000)>0)
            sg=G.record(g,h0,ga,gb,slack,slot,True)
            sh=H.record(h0,g,gb,ga,slack,slot,False)
            saved.append((sg,sh,slack))
            work += [len(ga),len(total),w1[ga]@w2[gb],w1[ga].sum(),w2[gb].sum(),w1[a0].sum(),w2[b0].sum()]
    return G,H,work


def buckets(a=None,e=None):
    """Yield (A,E,upper,lower) in canonical groups. Rows are [:,7:] nearest to seam first."""
    d=SeamStore()
    for n,k in d.keys():
        if n<28 or a is not None and n!=a or e is not None and k!=e:continue
        upper=None
        for h0 in (28,27):
            lower=d.load(55-n,55-n+k-h0,True)
            if not len(lower):continue
            x=lower[:,7];p=lower[:,2]
            ok=2*p-pc(x)-pc(x&~(x<<1))<22
            if not ok.any():continue
            lower=lower[ok]
            del x,p,ok
            if upper is None:upper=d.load(n,k,False)
            if len(upper):yield n,k,upper,lower
            del lower
        del upper

def _upper_odd(upper,lower):
    h0=int(upper[0,1])+int(lower[0,0])-int(lower[0,1])
    assert h0 in (27,28)
    return h0==28

_threshold=np.array([128<<bits.bit_count() for bits in range(16)],np.int32)
def _groups(S,F,b,score,pre,odd):
    # A signature may occur in more than one class but is scored only
    # once within any class. Row ids reunite each selected occurrence
    # with its original half. Empty groups have zero eligible length.
    keys=np.flatnonzero(F.masks).astype(np.int32)
    if not len(keys):return None
    row,within=expand(S[6][keys//SLOTS])
    source=S[8][(S[7][keys//SLOTS])[row]+within]
    keys=keys[row]
    del row,within
    ids=np.empty(len(keys),np.int32)
    accepted=np.empty(len(keys),np.int32)
    charges=None
    pos=0
    heights=np.zeros(len(b),np.uint8)
    for y in range(10):
        heights[b[:,7+y]!=0]=y+1
    for begin in range(0,len(keys),262144):
        rows=source[begin:begin+262144]
        # The four bits indicate which budgets have positive slack.
        sig=keys[begin:begin+len(rows)]
        heavy=(F.masks[sig]>>40)>=_threshold[sig%SLOTS]
        order=np.argsort(heights[rows]+heavy.astype(np.uint8)*16,kind='stable').astype(np.int32)
        live=np.empty(len(rows),bool)
        temp=None
        for start in range(0,len(rows),16384):
            ix=order[start:start+16384]
            i=rows[ix]
            ss=keys[begin+ix]
            word=F.masks[ss]
            up,empty,x0,i0=(((word>>j)&1023).astype(np.uint16) for j in (0,10,20,30))
            h=b[i,7:].T.copy()
            vals=(h,1023-empty,up,x0,i0,F.slack[:,ss].astype(np.int8),pre,odd)
            if getattr(score,'q19',False):ok,c=score(*vals,heavy[ix])
            else:ok,c=score(*vals)
            assert ok.dtype==np.bool_ and ok.shape==(len(i),)
            assert c.dtype==np.int8 and c.ndim==2 and c.shape[1]==len(i)
            if temp is None:temp=np.empty((len(rows),len(c)),np.int8)
            live[ix]=ok
            temp[ix]=c.T
        if charges is None:charges=np.empty((len(keys),len(c)),np.int8)
        take=np.flatnonzero(live)
        hi=pos+len(take)
        ids[pos:hi]=rows[take]
        charges[pos:hi]=temp[take]
        accepted[pos:hi]=keys[begin+take]
        pos=hi
    if not pos:return None
    lengths=np.bincount(accepted[:pos],minlength=len(F.masks)).astype(np.int32)
    return lengths.cumsum(dtype=np.int32)-lengths,lengths,ids[:pos],charges[:pos]

def _members(s,meta):
    idx,inv,m,ar=s
    off,cnt,ids,charges=meta
    n=cnt[idx]
    total=np.bincount(inv,weights=n,minlength=m).astype(np.int32)
    return total[ar],total.cumsum(dtype=np.int32)[ar]-total[ar],off[idx],n



def testpairs(upper,lower,score,families,stats,mirror):
    def mark(*w):
        stats[3]+=w[2]
        stats[5:]+=w
    odd=_upper_odd(upper,lower)
    for p,s,slack in families(upper,lower,score,mark,mirror):
        yield from raw_pairs(p,s,slack,stats,mirror,odd)



def _emit(v,meta,keep):
    count,offset,o,n=v
    row,off=expand(n)
    ix=o[row]+off
    return offset[keep],count[keep],np.take(meta[2],ix),np.take(meta[3],ix) if meta[3].ndim==1 else meta[3][ix].T


def _family_words(meta):
    # An AND on every cost lane is a componentwise lower bound.
    off,counts,_,word=meta
    live=np.flatnonzero(counts)
    bound=np.full(len(counts),np.uint64(2**64-1))
    bound[live]=np.bitwise_and.reduceat(word,off[live])
    return bound
def _floor(s,words):
    sig,order,num,which=s
    # The signature runs in each adjusted group are contiguous.
    starts=np.r_[0,np.flatnonzero(order[1:]!=order[:-1])+1]
    assert len(starts)==num
    return np.bitwise_and.reduceat(words.take(sig),starts).take(which)

def _family_ok(f,g,slack):
    # Guard bits isolate subtractions in the four quota lanes, the
    # eleven position-count lanes and the top reflection lane.
    cap=np.empty((len(_width),len(f)),np.int8)
    cap[:4]=slack
    cap[4:]=np.array(_minima,np.int8)[:,None]
    mask=_pairmask|np.uint64(8<<60)
    limit=_pack_cost(cap)|mask|np.uint64(5<<60)
    return ((limit-f-g)&mask)==mask

def families(upper,lower,score,log=None,mirror=None):
    """Yield (gt,gb,slack). For each k in range(slack.shape[1]) the
    eligible subgroups on each side have offsets[k],counts[k] into ids and
    charges, where ids refers to rows in upper/lower. Charges are (C,N)
    int8 in local colors, or packed uint64 per index with a mirror table. Slack is (4,K) int8 in upper colors.
    """
    L=prepare(upper,True);R=prepare(lower,False)
    saved=[]
    odd=_upper_odd(upper,lower)
    G,H,work=census(L,R,int(upper[0,0]),saved,odd)
    if log is not None:log(*work)
    if not work[0]:return
    together=mirror is not None and score is _standard_score
    if together:
        def score(*args):
            return _standard_score(*args[:-1],True,args[-1])
        score.q19=True
    gt=_groups(L,G,upper,score,True,odd)
    if gt is None:return
    gb=_groups(R,H,lower,score,False,not odd)
    if gb is None:return
    del L,R,G,H
    if mirror is not None:
        def pack(gr,side):
            v=setup_side((*gr[:3],gr[3].T),side)
            v|=mirror[side][gr[2]].astype(np.uint64)<<60
            return (*gr[:3],v)
        gt=pack(gt,0)
        gb=pack(gb,1)
        floor_t=_family_words(gt)
        floor_b=_family_words(gb)
    for top,bot,sl in saved:
        a=_members(top,gt);b=_members(bot,gb)
        keep=(a[0]>0)&(b[0]>0)
        if not keep.any():continue
        slack=sl[keep].view(np.uint8).reshape(-1,4).T.view(np.int8) if np.little_endian else np.stack([(sl[keep]>>k)&255 for k in (0,8,16,24)]).astype(np.int8)
        if together:
            assert (slack[:2]<=7).all()
            slack[:2]=2*slack[:2]+1
        if mirror is not None:
            t=_floor(top,floor_t)[keep]
            u=_floor(bot,floor_b)[keep]
            prior=_family_ok(t,u,slack)
            keep[keep]=prior
            if not keep.any():continue
            slack=slack[:,prior]
        yield _emit(a,gt,keep),_emit(b,gb,keep),slack






bw=np.array([k.bit_length() for k in range(1024)],np.uint16)
rev10=np.array([int(f'{k:010b}'[::-1],2)for k in range(1024)],np.uint16)
def _row_moments():
    j=np.arange(10,dtype=np.int64)
    y=np.arange(-10,10,dtype=np.int64)[:,None]
    bits=(np.arange(1024,dtype=np.int64)[:,None]>>j)&1
    n=bits.sum(axis=1)
    return ((55*(y*y*n-bits@(j*j)))<<21)+((y*n)<<10)+(bits@j)
_row_stats=_row_moments()

def diagonal(ok,state,ii,jj,mu,mv):
    t=np.flatnonzero(ok&(state==2))
    if len(t):
        a=ii[t];b=jj[t]
        xyz=np.take(mu,a)+np.take(mv,b)
        x=xyz&1023;z=((xyz>>10)&2047)-560
        ok[t]=(xyz>>21)+x*x<=z*z
    return ok

def _orientation_tables():
    # Threshold for each outer mask. 11 denotes that no width is admissible.
    r=np.arange(1024)
    minimum=np.sum(r>(rev10[None,:]>>np.arange(10)[::-1,None]),axis=0,dtype=np.int32)+1
    tie=(minimum<=10)&(r==(rev10>>np.maximum(10-minimum,0)))
    # For each side, group its dimensions and outer row comparison threshold.
    # width w, height h, and threshold m are all stored as one less.
    la=np.arange(1100,dtype=np.uint16)[:,None]
    lb=np.arange(2200,dtype=np.uint16)[None,:]
    width=np.maximum((la//11)%10,(lb//22)%10)
    height=la//110+lb//220+1
    ok=(height>=width)&(height+width<=20)&(lb%22//2<=width)
    ok&=(height<18)&((height+1)*(width+1)>=64)
    ok&=(lb%2==0)|(lb%22//2!=width)|(la%11<=width)
    return minimum-1,2*(minimum-1)+tie, np.where(ok,1+(height==width),0).astype(np.uint8).ravel()
_threshold1,_threshold2,_accept=_orientation_tables()

def board_data(a,lower):
    x=a[:,7:]
    mu=np.zeros(len(a),np.int64)
    if not lower:mu[:]=560<<10
    for j,r in enumerate(x.T):
        mu+=_row_stats[10+j if lower else 9-j].take(r)
    col=np.bitwise_or.reduce(x,axis=1)
    l=np.zeros(len(x),np.uint16)
    for k,r in enumerate(x.T):l[r!=0]=k+1
    assert np.all(l>0)
    end=x[np.arange(len(x)),l-1]
    width=bw[col]
    ix=(l.astype(np.int32)-1)*10+width-1
    ix=ix*22+_threshold2[end] if lower else (ix*11+_threshold1[end])*2200
    A=int(a[0,0])
    compact=(x if lower else x[:,::-1]).copy()
    return compact,width,l,end,mu,A,a[:,2],ix

CW=(1<<60)-1
S0=(1<<10)-1
CSEAM=S0<<20|S0<<30
CEDGE=S0|S0<<50
CLEFT=sum(1<<(10*j) for j in range(6))
CSIDE=(S0<<10|S0<<40)
CMID=CSIDE|CSEAM

def _cap_rows(h,lower,odd):
    # Removing the opposite half can alter X and I only in row 0, N and B
    # only in rows 0 and 1, and the unsupported interiors L in rows 0..2.
    O=np.array(([0x155,0x2aa] if odd else [0x2aa,0x155])*5,np.uint16)[:,None]
    x,y,i=degree(h)
    x&=~h
    i&=h
    N=h&neigh(x)
    B=h&~(i|N)
    a=neigh(N);b=neigh(B)
    L=i&~b
    L|=i&O&~a
    base=n(L[3:]&O[3:])-n(N[2:]&~O[2:])
    base2=n(L[3:]&~O[3:])-n(N[2:]&O[2:])
    k,j,m=(30,40,50) if lower else (20,10,0)
    def bit(v,shift):
        return v.astype(np.uint64)<<shift
    def pack(q):
        return bit(q[0],k)|bit(q[1],j)|bit(q[2],m)
    r=h[0];l=r<<1;v=r>>1;d=h[1]
    # Add these words across the cut. They carry the already-qualified X
    # sites, the facing H row for pending X and I, and two offset charges.
    head=bit(r,50-k)|bit(x[0],k-20)|bit(base+32,40)|bit(base2+32,48)
    i[0]=r&l&v&d
    # Row 2 N and B affect row 1 vertically. Store their masks alongside
    # the pending X sites. Also keep the fixed support for row 2 from
    # horizontal neighbors and row 3, alongside middle-row H and N.
    pending=bit(~r&(l^v^d)&1023,k)|bit(N[2],j)|bit(B[2],m)
    def partial(q,w):
        t=q[2]
        edge=(t<<1|t>>1|q[3])&1023
        return bit(w[0],k)|bit(w[1],j)|bit(edge,m)
    # C from row 2 onward is fixed. Omit rows 0 and 1 when deriving the
    # fixed Y count and let row 2 be incremented by the row-1 conflicts.
    F=x&~y
    C=h&two(F)
    C[:2]=0
    Y=F&two(C)
    Y[:2]=0
    mark=F[2]&~Y[2]&(C[3]|(C[2]<<1)|(C[2]>>1))
    oc=n(C&O)-n(Y&~O)-n(x[1:]&~O[1:])
    ec=n(C&~O)-n(Y&O)-n(x[1:]&O[1:])
    ft=bit(C[2],k)|bit(F[1],j)|bit(F[2],m)
    pay=bit(mark,j)|bit(oc+48,20)|bit(ec+48,28)
    return head,partial(B,h),partial(N,N),pack(i),pending,ft,pay

def _cap(group,lower,odd):
    out=np.empty((7,len(group)),np.uint64)
    for j in range(0,len(group),32768):
        out[:,j:j+32768]=_cap_rows(group[j:j+32768,7:].T.copy(),lower,odd)
    return out

def _cap_setup(u,v,odd):
    o=sum((0x155 if (j%2==0)==odd else 0x2aa)<<(10*j) for j in range(6))
    return _cap(u,False,odd),_cap(v,True,not odd),o

def _cap_near(v):
    return ((v&(CW-(CLEFT<<9)))<<1)|((v&(CW-CLEFT))>>1)|(v<<10)|(v>>10)

def _cap_two(v):
    l=(v&(CW-(CLEFT<<9)))<<1
    r=(v&(CW-CLEFT))>>1
    u=v<<10;d=v>>10
    return (l&r)|(u&d)|((l|r)&(u|d))
def _cap_test(cap,a,b):
    (u,e,n,i,p,r,t),(v,f,m,j,q,s,w),o=cap
    head=u.take(a)+v.take(b)
    E=e.take(a)|f.take(b)
    N=n.take(a)|m.take(b)
    I=(i.take(a)|j.take(b))&(head|(CW-CSEAM))
    P=p.take(a)|q.take(b)
    X=((head<<20)|(head&P))&CSEAM
    h=E&CMID
    z=(N|_cap_near(X))&h
    B=h&~(I|z)
    nn=_cap_near(z)|(N&CEDGE)|(P&CSIDE)
    nb=_cap_near(B)|(E&CEDGE)|((P&S0)<<10)|((P&(S0<<50))>>10)
    L=I&~nb
    # At most 11 odd interiors can lack N or B, plus one exception per
    # surplus even N. At most 11 even interiors can lack B, plus one
    # exception per surplus odd N. Both charges are offset by 2*32.
    A=np.bitwise_count((L|(I&~nn))&o)+(head>>40).astype(np.uint8)<=np.bitwise_count(z&(CW-o))+67
    A&=np.bitwise_count(L&(CW-o))+(head>>48).astype(np.uint8)<=np.bitwise_count(z&o)+65
    T=r.take(a)|s.take(b)
    K=t.take(a)+w.take(b)
    F=(T&(CW-CSEAM))|(X&~((head<<20)&(head|P)))
    C=h&_cap_two(F)
    C2=C|((T&(S0<<20))>>20)|((T&(S0<<30))<<20)
    Y=F&CMID&_cap_two(C2)
    b2=C&K&CSIDE
    Y|=((b2&(S0<<10))>>10)|((b2&(S0<<40))<<10)
    even=CW-o
    A&=np.bitwise_count(C&o)+(K>>20).astype(np.uint8)+5<=np.bitwise_count(Y&even)+np.bitwise_count(X&even)+96
    A&=np.bitwise_count(C&even)+(K>>28).astype(np.uint8)+4<=np.bitwise_count(Y&o)+np.bitwise_count(X&o)+96
    return A

def assemble(u,v,ii,jj,cap=None):
    x,w,h,top,mu,A,cu,aidx=u; y,r,k,bot,mv,_,cv,bidx=v
    state=ii>>21
    ii=ii&0x1fffff
    ok=state>0
    if 28<=A<=32:
        row=x[ii,9]
        cand=np.flatnonzero(ok&(np.bitwise_count(row)==2*A-55))
        a=ii[cand];b=jj[cand]
        t=row[cand]
        d=2*cu[a]-np.bitwise_count(t)-np.bitwise_count(t&~(t<<1))
        tie=cand[d==cu[a]+cv[b]-np.bitwise_count(t&y[b,0])]
        if len(tie):
            a=ii[tie];b=jj[tie]
            z=((mu.take(a)+mv.take(b))>>10&2047)-560
            ok[tie]=2*z<=55*(k[b].astype(np.int32)-h[a]-1)
    ok=diagonal(ok,state,ii,jj,mu,mv)
    if ok.all():
        a,b=ii,jj
    else:
        sel=np.flatnonzero(ok)
        a=ii.take(sel);b=jj.take(sel)
    if len(a)==0:return None
    if cap is not None:
        idx=np.flatnonzero(_cap_test(cap,a,b))
        if not len(idx):return None
        a=a.take(idx);b=b.take(idx)
    uheight=h.take(a)
    assert (uheight+k.take(b)<=18).all()
    z=np.empty((len(a),27),np.uint16);z[:,20:]=0
    z[:,:10]=x.take(a,axis=0,mode="clip")
    z[:,10:20]=y.take(b,axis=0,mode="clip")
    win=np.lib.stride_tricks.sliding_window_view(z,18,axis=1)
    off=10-uheight
    return win[np.arange(len(a)),off].T.copy()

_standard_score=score
def boards(upper,lower,score,families,stats):
    u=board_data(upper,False);v=board_data(lower,True)
    w=v[1];t=v[3]
    r=rev10[t]
    assert np.all(t<=r)
    need=np.zeros_like(t)
    for m in range(5,10):
        need+=t>(r>>(10-m))
    mirror=np.minimum(5,10-u[1]),np.where(t<=(r>>(10-w)),0,need),u[7],v[7]
    A=[];B=[];size=0
    cap=None
    before=stats[4]
    def finish():
        nonlocal cap
        if cap is None and score is _standard_score and stats[4]-before>=2*(len(upper)+len(lower)):
            cap=_cap_setup(upper,lower,_upper_odd(upper,lower))
        return assemble(u,v,np.concatenate(A),np.concatenate(B),cap)
    for i,j in testpairs(upper,lower,score,families,stats,mirror):
        A.append(i);B.append(j);size+=len(i);stats[4]+=len(i)
        if size>=24576:
            t=finish();size=0;A=[];B=[]
            if t is not None:yield t
    if size>0:
        t=finish()
        if t is not None:yield t

def narrow_boards():
    # Count before placing any walk. The first five cumulative counts are
    # group pairs after side selection, scalar comparisons represented,
    # packed passes, raw pairs, and submissions to full geometry.
    stats=np.zeros(12,np.int64)
    for a,e,u,v in buckets():
        yield from boards(u,v,score,families,stats)
        print('cut',a,e,int(v[0,1]),*stats[:5],'cpu',round(time.process_time(),3),flush=True)
        del u,v
    print('perimeter totals',*stats,flush=True)
    assert stats[2]==stats[4] and stats[3]==stats[7]


import numpy as np
def _checkerboard_screen(n,h):
    assert n%2 and n*h<=128
    # Coordinates map to x+n*y. Split parity and pack into 64-bit words.
    t=n//2
    p=np.arange(1<<n,dtype=np.uint16)
    # We pack by odd and even (x+n*y) mod 2.
    a=np.zeros((h,len(p)),np.uint64);b=a.copy()
    for y in range(h):
      for j in range(n):
        pos=y*n+j
        mat=b if pos&1 else a
        mat[y]|=((p>>j)&1).astype(np.uint64)<<(pos//2)
    # One 64-bit lookup per row. Within each stripe of at most 63
    # consecutive sites, the two colors occupy disjoint 32-bit fields.
    stripes=[]
    rows=63//n
    for start in range(0,h,rows):
        stop=min(h,start+rows)
        shift=start*n//2
        table=(a[start:stop]>>shift)|((b[start:stop]>>shift)<<32)
        stripes.append((start,shift,table))
    def split(x):
        o=e=0
        for start,shift,table in stripes:
            z=table[0].take(x[start],mode="clip")
            for j in range(1,len(table)):
                z|=table[j].take(x[start+j],mode="clip")
            o=o|((z&0xffffffff)<<shift)
            e=e|((z>>32)<<shift)
        return o,e
    ct=np.bitwise_count
    def adj(x,k):
        if k:return x,x<<1,x<<(t+1),x>>t
        else:return x,x>>1,x<<t,x>>(t+1)
    # exact neighbors for H, avoid accidental row wraps
    top=[np.uint64(sum(1<<((j*n)//2) for j in range(h) if j%2==k))for k in (0,1)]
    bottom=[x<<t for x in top]
    boundary=[]
    for color in (0,1):
        boundary.append(np.uint64(sum(1<<((x+n*y)//2) for x in range(n) for y in range(h)
            if (x+y)%2==color and (x in (0,n-1) or y in (0,h-1)))))
    def geom(x,y,k):
        a,b,c,d=adj(x,k)
        b&=~(top[0] if k else bottom[1])
        a=a&~(bottom[0] if k else top[1])
        l=a&b;m=c&d;r=a|b;v=c|d
        f=(l|m|(r&v))&~y&np.uint64((1<<((n*h+k)//2))-1)
        return f,(l&v)|(m&r),l&m&y
    def two(x,k):
        a,b,c,d=adj(x,k)
        return a&b|c&d|((a|b)&(c|d))
    def near(x,k):
        if k:return x|(x<<1)|(x<<(t+1))|(x>>t)
        return x|(x>>1)|(x<<t)|(x>>(t+1))
    def safe(x,k):
        a,b,c,d=adj(x,k)
        b&=~(top[0] if k else bottom[1])
        a=a&~(bottom[0] if k else top[1])
        return a|b|c|d
    def crossing(y,x,k,out):
        return y&(safe(x,k)|out), (x|safe(out,1-k))&boundary[k]
    def link(x,k):
        a,b,c,d=adj(x,k)
        b&=~(top[0] if k else bottom[1])
        a=a&~(bottom[0] if k else top[1])
        h=a|b;v=c|d
        return h|v,(a&b)|(c&d)|(h&v)
    def mandatory(X,F,B,d,k):
        a,b,c,e=adj(B,k)
        h=a|b;v=c|e
        return X&~(X*(d>=2)|F&((h|v)*(d==1)|(a&b)|(c&e)|(h&v)))
    def bridge(x,k,y,z):
        a=x&boundary[k]
        b=safe(x,k)&y
        c,d=crossing(z,b,1-k,a)
        return safe(c,k)|d
    def run(a,b,s):
        # x-phase s contains odd positions. phase s^1 carries even ones.
        X,Y,I=geom(b,a,1-s)
        W,Z,J=geom(a,b,s)
        # X,N,U always odd, W,M,V even
        F=X&~Y;G=W&~Z
        xs=ct(X).astype(np.int8)-4;ws=ct(W).astype(np.int8)-5
        def proper(x,k):
            a,b,c,d=adj(x,k)
            b&=~(top[0] if k else bottom[1])
            a=a&~(bottom[0] if k else top[1])
            return a&b|c&d|((a|b)&(c|d))
        A=a&proper(G,1-s);B=b&proper(F,s)
        do=2*xs-ct(B).astype(np.int8)
        de=2*ws-ct(A).astype(np.int8)
        ok=(do>=0)&(de>=0)

        req=mandatory(X,F,B,do,1-s)
        rew=mandatory(W,G,A,de,s)
        force,bad=link(rew&G,1-s)
        second,fail=link(req&F,s)
        ok&=(a&bad==0)&(b&fail==0)
        force&=a;second&=b
        X&=~(F&~req&safe(second,1-s))
        W&=~(G&~rew&safe(force,s))
        N=a&safe(W,1-s);M=b&safe(X,s)
        allx=ct(X)==4;allw=ct(W)==5
        req|=X*allx;rew|=W*allw
        if n==11 and not np.any((X&Y)|(W&Z)):
            lock=force|N*((ct(N)==10)|allw)
            key=second|M*((ct(M)==8)|allx)
            R=a&~(I|lock)
            L=b&~(J|key)
        else:
            lock=(a&safe(rew&G,1-s))|N*(ct(N)==10)
            key=(b&safe(req&F,s))|M*(ct(M)==8)
            R=a&~(I|lock|Y&safe(rew,1-s))
            L=b&~(J|key|Z&safe(req,s))
        U=(I|(a*(ct(I)<13)))&~lock
        V=(J|(b*(ct(J)<14)))&~key
        B=N&~Y
        C=M&~Z
        P=~(a|req);T=~(b|rew)
        # Reuse the same one-step neighborhoods in the initial
        # constraints for H18/H88, H20/H24/H54 and their Q neighbors.
        ln=near(L,1-s);mn=near(M,1-s);nn=near(N,s)
        mid=U&ln&mn&two(L|M,1-s)
        ok&=(ct(mid)>=2)&(ct(I&~mid)<=11)
        length=len(U)
        root=None
        if np.count_nonzero(ok)<0.84*length:
            root=np.flatnonzero(ok)
            if not len(root):return ok
            a,b,F,G,X,W,N,M,U,V,R,L,B,C,P,T,req,rew,ln,mn,nn,mid,I=(v[root] for v in
                (a,b,F,G,X,W,N,M,U,V,R,L,B,C,P,T,req,rew,ln,mn,nn,mid,I))
            ok=np.ones(len(root),bool)
        # Reserve eleven interior sites outside mid for the remaining
        # odd plain positions when that quota is tight. If mid has just
        # two sites, both must go to H17 and H89.
        U&=~((~I|mid)*(ct(I&~mid)==11)|mid*(ct(mid)==2))
        center=U&two(V,1-s)
        centre=V&two(U,s)
        end=U&near(centre,1-s)&mn&two(centre|M,1-s)
        fin=V&near(center,s)&near(N|R,s)&two(center|N|R,s)
        tn=near(mid,s);fn=near(fin,1-s)
        NM=M&tn;NU=N&fn
        MU=M&near(end,s)
        NR=N&ln
        MR=M&near(R,s)
        RU=R&fn;RM=L&tn;RR=R&ln
        C&=bridge(RU,s,T,P)
        Y36=L&nn&bridge(RR,s,T,P)
        Y37=N&near(Y36,1-s)
        last=V&nn
        nm=near(NM,1-s);mu=near(MU,1-s)
        nu=near(NU,s);bn=near(B,s)
        Q87=X&near(C,1-s)&nm&two(C|NM,1-s)
        # H21 and H23 are distinct neighbors of the same H22.
        u20=MU&near(X&nm,s)
        u24=MU&near(X&near(MR,1-s),s)
        x21=end&near(u20,1-s)
        x23=end&near(u24,1-s)
        paired=end&near(centre&two(end,s)&near(x21,s)&near(x23,s),1-s)
        mc=MU&near(paired,s)
        mp=near(mc,1-s)
        Q19=X&nm&mp&two(NM|mc,1-s)
        Q25=X&mp&near(MR,1-s)&two(mc|MR,1-s)
        del u20,u24,x21,x23,paired,mc,mp
        Q8=W&bn&near(NR,s)&two(B|NR,s)
        w98=N&near(last,1-s)
        Q98=W&bn&near(w98,s)&two(B|w98,s)
        Q38=W&near(Y37,s)&nu&two(Y37|NU,s)
        Q44=W&two(NU,s)
        x55=M&nn;w58=N&mn
        Q55=X&near(x55,1-s)&mu&two(x55|MU,1-s)
        Q58=W&near(w58,s)&nu&two(w58|NU,s)
        del ln,mn,nn,tn,fn,nm,mu,nu,bn,w98,x55,w58
        q=Q87|Q19|Q25|Q55;w=Q8|Q98|Q38|Q44|Q58
        hq=a&safe(w,1-s);mq=b&safe(q,s)
        ch=ct(hq);cm=ct(mq)
        ok&=(ch>=10)&(cm>=8)
        ok&=(Q8!=0)&(Q98!=0)&(Q55!=0)&(Q58!=0)&(Q38!=0)&(Q44!=0)&(Q19!=0)&(Q25!=0)
        ok&=(ct(q)>=4)&(ct(w)>=5)&(ct(Q87|Q19)>=2)&(Q87!=0)&(req&~q==0)&(rew&~w==0)
        # Reserve distinct positions inside the four odd Q domains.
        ok&=(ct(Q19|Q25|Q87)>=3)&(ct(Q19|Q25)>=2)
        # Tight Q sites oblige the H flanks to have corresponding supports.
        hy=hq*(ch==10)
        hx=mq*(cm==8)
        RM&=~hx
        RU&=~hy
        ok&=(ct(RM)>=2)&(ct(RU)>=3)
        masks=[None]*101
        masks[7:11]=B,Q8,NR,L
        masks[16:28]=RM,mid,NM,Q19,MU,end,centre,end,MU,Q25,MR,R
        masks[32:60]=L,RR,T,P,Y36,Y37,Q38,NU,fin,center,fin,NU,Q44,NU,fin,center,centre,center,centre,center,centre,end,MU,Q55,M,N,Q58,NU
        masks[60:66]=fin,center,centre,center,fin,RU
        masks[77:91]=RU,fin,center,centre,center,fin,RU,T,P,C,Q87,NM,mid,RM
        masks[97:101]=B,Q98,N,last
        for j in (*range(11,16),*range(28,32),*range(66,77),*range(91,97)):masks[j]=P if j%2 else T
        ids=np.flatnonzero(ok)
        if not len(ids):return np.zeros(length,bool)
        # A witness must fit all 13 even H positions of types R and N.
        # Bound R10 by the ordinary 5-P gap from R16 and R32 by
        # the 4-P gap from R27. Extend R32 through R33 to R36.
        def span(x,k,p,t,n):
            out=x&boundary[k]
            y=t&safe(x,k)
            for i in range(n-1):
                k=1-k
                y,out=crossing(p,y,k,out)
                p,t=t,p
            return safe(y,1-k)|out
        p=P[ids];t0=T[ids];l=L[ids];r=R[ids];rm=RM[ids]
        l&=~hx[ids];r&=~hy[ids]
        r16=rm&safe(mid[ids]&safe(NM[ids]&safe(Q19[ids],s),1-s),s)
        r90=rm&span(B[ids]&safe(Q98[ids],1-s),s,p,t0,6)
        r10=l&safe(NR[ids]&safe(Q8[ids],1-s),s)&span(r16,1-s,t0,p,5)
        r27=r&safe(MR[ids]&safe(Q25[ids],s),1-s)
        r32=l&span(r27,s,p,t0,4)
        r33=r&safe(r32,1-s)
        r36=Y36[ids]&bridge(r33,s,t0,p)
        re=r16|r90|r10|r32|r36
        ids=ids[(ct(re|mq[ids])>=13)&(ct(re)>=5)]
        if not len(ids):return np.zeros(length,bool)
        # Continue with all surviving placements in both directions.
        # Shared input domains are read only in the first sweep.
        # Gather each aliased array only once. Subsequent compaction
        # creates separate arrays before any domain is edited in place.
        pool={id(x):x for x in masks[7:]}
        pool={key:value[ids] for key,value in pool.items()}
        masks=[None]*7+[pool[id(x)] for x in masks[7:]]
        del pool
        a,b=a[ids],b[ids]
        ok=np.ones(len(ids),bool)
        ext=set((*range(11,16),*range(28,32),*range(66,77),*range(91,97),34,35,84,85))
        seq=' PPPPPPHPHHPPPPPHHHPHHHHHPHHPPPPHHPPHHPHHHHHPHHHHHHHHHHPHHPHHHHHHHPPPPPPPPPPPHHHHHHHPPHPHHHPPPPPPHPHH'
        for repeat in range(4):
            # Split at Q19 after two passes. The optional cap only skips
            # splitting, never the next passes or the later full refinement.
            if repeat==2:
                options=masks[19]*ok
                if int(ct(options).sum())<=65536:
                    copies=[];sites=[]
                    while True:
                        selection=np.flatnonzero(options)
                        if not len(selection):break
                        copies.append(selection)
                        group=options[selection]
                        sites.append(group&-group)
                        options[selection]=group&(group-1)
                    if not copies:return np.zeros(length,bool)
                    z=np.concatenate(copies)
                    fixed=np.concatenate(sites)
                    masks=[None]*7+[x[z] for x in masks[7:]]
                    ids=ids[z]
                    a,b=a[z],b[z]
                    ok=np.ones(len(ids),bool)
                    for i in range(7,101,2):masks[i]&=~fixed
                    masks[19]=fixed
                    # H18 and H20 are distinct H neighbors of Q19.
                    pairs=safe(fixed,s)&b
                    free=~(pairs*(ct(pairs)==2))
                    for i in range(8,101,2):
                        masks[i]&=pairs if i in (18,20) else free
            # The packed test relaxes the longest ordinary-P gap.
            # Propagate the two remaining segments independently.
            back=((100,77,-1),(65,7,-1))
            forward=((7,65,1),(77,100,1))
            scans=(back+forward,back,((27,7,-1),)+forward,back)
            for start,stop,step in scans[repeat]:
                x=masks[start]
                state=False
                for j in range(start+step,stop+step,step):
                    k=s^(j&1)
                    y=masks[j]
                    future=j!=stop and j not in ext and j+step not in ext and j-step not in ext and seq[j-step]==seq[j+step] and ((repeat==0 and j in (17,21,22,23,40,41,42,89)) or seq[j]=='P')
                    if state:
                        v=l|r;z=u|d
                        if k:l,r,u,d=(l|z)<<1,r|z,(u|v)<<(t+1),(d|v)>>t
                        else:l,r,u,d=l|z,(r|z)>>1,(u|v)<<t,(d|v)>>(t+1)
                        if future:l&=y;r&=y;u&=y;d&=y
                    elif future:
                        if k:l,r,u,d=(x<<1)&y,x&y,(x<<(t+1))&y,(x>>t)&y
                        else:l,r,u,d=x&y,(x>>1)&y,(x<<t)&y,(x>>(t+1))&y
                    elif j in ext:
                        if j-step in ext:
                            x,out=crossing(y,x,k,out)
                        else:
                            out=x&boundary[k]
                            x=y&safe(x,k)
                    elif j-step in ext:
                        x=y&(safe(x,k)|out)
                    else:x=y&safe(x,k)
                    if state or future:
                        l&=~top[k^1];r&=~bottom[k^1]
                        x=l|r|u|d if future else y&(l|r|u|d)
                    masks[j]=x
                    state=future
            def union(ids):
                z=masks[ids[0]]
                for j in ids[1:]:z=z|masks[j]
                return z
            qo=union((19,25,55,87));qe=union((8,38,44,58,98))
            no=union((7,9,37,39,43,45,57,59,97,99));ne=union((18,20,24,26,54,56,86,88))
            ro=union((27,33,65,77,83));re=union((10,16,32,36,90))
            uo=union((17,21,23,41,47,49,51,53,61,63,79,81,89))
            ue=union((22,40,42,46,48,50,52,60,62,64,78,80,82,100))
            ok&=((no|ro|uo)==a)&((ne|re|ue)==b)
            ok&=(ct(qo)>=4)&(ct(qe)>=5)&(ct(no)>=10)&(ct(ne)>=8)&(ct(ro|no)>=15)&(ct(re|ne)>=13)
            ok&=(ct(ro)>=5)&(ct(re)>=5)&(ct(uo)>=13)&(ct(ue)>=14)&(masks[7]!=0)

            if repeat==0:
                # Four short position sets need distinct sites after propagation.
                ok&=(ct(masks[79]|masks[81])>=2)&(ct(masks[10]|masks[16]|masks[90])>=3)
                ok&=(ct(masks[19]|masks[25]|masks[87])>=3)&(ct(union((16,18,20,24,26,86,88,90)))>=8)
            # Tight Q supports reserve both H neighbors when their degree is two.
            for qq,qn,qg,hh,need,ori in ((qo,4,F,b,8,s),(qe,5,G,a,10,1-s)):
                ok&=(ct(hh&safe(qq,ori))>=need)
                ok&=(ct(hh&proper(qq&qg[ids],ori))<=2*(ct(qq)-qn))
            if repeat==3:break
            subset=np.flatnonzero(ok)
            ids=ids[subset]
            if not len(ids):return np.zeros(length,bool)
            masks=[None]*7+[x[subset] for x in masks[7:]]
            a,b=a[subset],b[subset]
            ok=np.ones(len(ids),bool)
            qo,qe,no,ne,ro,re,uo,ue=(x[subset] for x in (qo,qe,no,ne,ro,re,uo,ue))
            def reserve(x,need):
                return x*(ct(x)==need)
            # Any union of domains of size k for k indices must be used exactly once.
            groups=[((7,9,37,39,43,45,57,59,97,99),no),((27,33,65,77,83),ro),((17,21,23,41,47,49,51,53,61,63,79,81,89),uo),
                  ((18,20,24,26,54,56,86,88),ne),((10,16,32,36,90),re),((22,40,42,46,48,50,52,60,62,64,78,80,82,100),ue)]
            for off in (0,3):
                for k in range(3):
                    js,x=groups[off+k]
                    ia,y=groups[off+(k+1)%3]
                    ib,z=groups[off+(k+2)%3]
                    r=~(reserve(y,len(ia))|reserve(z,len(ib))|reserve(y|z,len(ia)+len(ib)))
                    for j in js:masks[j]&=r
            nonq=(~reserve(qe,5),~reserve(qo,4))
            for j in ext:masks[j]&=nonq[j&1]

            # H and Q are interior, all their placements must be distinct.
            for odd,required,extra in ((1,a,(qo*(ct(qo)==4))),(0,b,(qe*(ct(qe)==5)))):
                forced=required|extra
                which=[i for i in range(7,101) if i%2==odd and i not in ext]
                only=np.array([masks[i] for i in which])
                cum=np.bitwise_or.accumulate(only,axis=0)
                cum[:-1]&=only[1:]
                twice=np.bitwise_or.reduce(cum[:-1],axis=0)
                singleton=forced&~twice
                lone=only&singleton
                only*=lone==0
                only|=lone
                count=ct(only)
                singles=count==1
                one=only*singles
                used=np.bitwise_or.reduce(one,axis=0)
                ok&=(count.min(0)>0)&(ct(used)==singles.sum(0,dtype=np.uint8))
                only&=~used
                only|=one
                for i,row in zip(which,only):masks[i]=row
        result=np.zeros(length,bool)
        result[ids[ok] if root is None else root[ids[ok]]]=True
        return result
    def filt(h):
        a,b=split(h)
        assert ((ct(a)+ct(b))==55).all()
        assert ((ct(a)==28)|(ct(a)==27)).all()
        k=ct(a)==28
        out=np.empty(len(k),bool)
        for phase in (0,1):
            ids=np.flatnonzero(k==(phase==0))
            if len(ids):
                x,y=a[ids],b[ids]
                out[ids]=run(y if phase else x,x if phase else y,phase)
        return out
    return filt


_word_filters=tuple((n,h,_checkerboard_screen(n,h)) for n,h in ((9,14),(11,11),(7,18)))

def word_late(rows,refine=False):
    """Use the packed filter where it fits and the general filter elsewhere."""
    assert rows.dtype==np.uint16 and len(rows)==18
    if refine or rows.shape[1]<4096:
        return late(rows,refine)
    width=rows.max(axis=0)
    pending=np.ones(rows.shape[1],bool)
    keep=pending.copy()
    for n,h,filt in _word_filters:
        select=pending&(width<(1<<n))
        if h<18:select&=~rows[h:].any(axis=0)
        idx=np.flatnonzero(select)
        if len(idx)<2048:continue
        pending[idx]=False
        step=32768 if n==11 else 49152
        for off in range(0,len(idx),step):
            kk=idx[off:off+step]
            keep[kk]=filt(rows[:h].take(kk,axis=1,mode='clip'))
    remain=np.flatnonzero(pending)
    if len(remain):
        keep[remain]=False
        keep[remain[late(rows.take(remain,axis=1))]]=True
    return np.flatnonzero(keep)


def check_boards(boards,label,expected):
    start=time.process_time()
    seen=intermediate=final=queued=0
    pending=[]
    extra=[]
    buffered=0
    attempted=0
    def resolve():
        nonlocal buffered,attempted
        if not buffered:return
        b=np.ascontiguousarray(np.concatenate(extra,axis=1))
        assert b.shape[1]==buffered
        buffered=0
        extra.clear()
        for k in late(b,refine=True):
            board=b[:,k].tolist()
            result=place(board)
            if result:
                raise AssertionError(('Possible counterexample',board,result,walk(S100A,result)))
            attempted+=1
    def finish():
        nonlocal queued,final,buffered
        z=np.ascontiguousarray(np.concatenate(pending,axis=1))
        assert z.shape[1]==queued
        pending.clear()
        queued=0
        ids=word_late(z)
        if len(ids):
            extra.append(np.take(z,ids,axis=1))
            buffered+=len(ids)
        final+=len(ids)
        if buffered>=8192:resolve()
    for block,b in enumerate(boards):
        seen+=b.shape[1]
        if b.shape[1]:
            pending.append(b)
            intermediate+=b.shape[1]
            queued+=b.shape[1]
            if queued>=262144:
                finish()
        if block%100==0:
            print(label,seen,intermediate,final,'cpu',round(time.process_time()-start,3),flush=True)
    if pending:
        finish()
    resolve()
    print(label,'after branching',attempted,flush=True)
    if expected is not None:
        assert seen==expected,(seen,expected)
    print(label,'done',seen,intermediate,final,'cpu',round(time.process_time()-start,3),flush=True)
    return seen,intermediate,final



def main():
    start=time.process_time()
    check_disconnected()
    check_walk()
    check_boards(square_boards(32768),'square',209637697)
    print("elapsed CPU seconds",round(time.process_time()-start,3),flush=True)
    check_boards(narrow_boards(),'narrow',None)
    print("elapsed CPU seconds",round(time.process_time()-start,3),flush=True)
    print(json.dumps({"interval":["48","48"]}))

if __name__=="__main__":
    main()
