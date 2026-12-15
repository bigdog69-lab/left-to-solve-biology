"""S100a test for the 11 by 11 H box. No global interval."""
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
        ok=(co>=0)&(ce>=0)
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
        limit = np.minimum(np.arange(2048, dtype=np.uint16), rev)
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
            # Bits 0..10 for the bottom reflection threshold. Each
            # extreme column contributes bits 8..10 in its own field.
            packed = limit[suffix[-1]].astype(np.uint32)
            packed |= left.astype(np.uint32)<<3
            packed |= right.astype(np.uint32)<<6
            return suffix, b, c, packed



        def products(prefix, state, orient):
            # Take every prefix with every suffix in its continuation list.
            start, count = b.take(state), c.take(state)
            ends = count.cumsum()
            cuts = np.unique(np.r_[0, np.searchsorted(ends, np.arange(100000, ends[-1], 100000)), len(ends)])
            if orient:
                pl = np.zeros(len(state), np.uint16)
                pr = pl.copy()
                for j, y in enumerate(prefix):
                    pl |= (y & 1) << j
                    pr |= (y >> 10) << j
                begin = prefix[0].astype(np.uint32) | (pl.astype(np.uint32)<<11) | (pr.astype(np.uint32)<<19)
            for i, j in zip(cuts, cuts[1:]):
                p, q = expand(start[i:j], count[i:j])
                p += i
                if orient:
                    # The top row must be minimal over the eight square images.
                    x, y = begin.take(p), ending.take(q)
                    t=x&2047
                    ll=((x>>11)&255)|((y>>3)&1792)
                    rr=(x>>19)|((y>>6)&1792)
                    ok=(t <= (y&2047)) & (t <= limit.take(ll)) & (t <= limit.take(rr))
                else:
                    ok = prefix[0].take(p) <= (ending.take(q)&2047)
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
            assert count == (19229638 if straight else 224183142)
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
        ids=late(z)
        if len(ids):
            extra.append(np.take(z,ids,axis=1))
            buffered+=len(ids)
        final+=len(ids)
        if buffered>=8192:resolve()
    for block,b in enumerate(boards):
        seen+=b.shape[1]
        ids=square_preliminary(b[:11])
        if len(ids):
            pending.append(np.take(b,ids,axis=1))
            intermediate+=len(ids)
            queued+=len(ids)
            if queued>=262144:
                finish()
        if block%1000==0:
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
    check_boards(square_boards(8192),'square',243412780)
    print("elapsed CPU seconds",round(time.process_time()-start,3),flush=True)

    print("All connected 11x11 cases exhausted. No global interval.")
if __name__=='__main__':main()
