"""Drop-in helper for ratewitness.build using HHFastExp and HHFastNat."""
from math import factorial as fac

def natural(X, A, S, expN, ecoN, K):
    def ex(v,a,d):
        n=a*X-v
        D=d*X*2**S
        t=A
        c=A
        for j in range(1,expN+1):
            t=abs(n)*t//(j*D)
            c+=-t if n<0 and j%2 else t
        r=2*(expN+1)+t+2
        for _ in range(S):
            c,r=c*c//A,r*(2*abs(c)+r)//A+2
        return c,r
    def em(v,a):
        n=a*X-v
        D=10*X
        E,F=ex(v,a,10)
        c,r=0,max(A,E+F)
        out={}
        for i in range(ecoN,0,-1):
            c,r=max(D*E-n*c,0)//(i*D),(D*F+abs(n)*r)//(i*D)+2
            if i<=K:out[i-1]=(c//fac(i-1),r//fac(i-1)+2)
        return [out[j] for j in range(K)]
    return ex,em
