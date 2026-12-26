"""Degree-five graph exclusion by interpolation over Q(i,sqrt(2)).

The five homogeneous values at the marks have square roots w_j. A mark with
exactly one odd preimage imposes one linear equation on those five weights.
The values at a sixth input impose a binary quadratic on the kernel.
"""
from sympy import QQ,I,sqrt
from itertools import product
from collections import Counter
K=QQ.algebraic_field(I,sqrt(2))
O,U=K.zero,K.one
i=K.from_sympy(I)
rt=K.from_sympy(sqrt(2))

A=[(O,U),(U,U),(i,U),(U+i,U),(U,O)]
B=[(O,U),(U,U),(-i,U),(U-i,U),(U,O)]
labels=range(5)

def br(P,Q):
    return P[0]*Q[1]-P[1]*Q[0]

def L(s,t):
    return br(A[s],A[t])
def R(s,t):
    return br(B[s],B[t])

def ratio(s,t):
    z=L(s,t)*R(s,t)
    assert z in (U,2*U)
    return R(s,t) if z==U else R(s,t)*rt/2

def kernels(dim,rows):
    base=[[U if j==k else O for j in range(dim)] for k in range(dim)]
    for row in rows:
        r=[sum(t*y for t,y in zip(row,v)) for v in base]
        pivot=next((k for k,a in enumerate(r) if a),None)
        if pivot is None: continue
        f=base[pivot]
        base=[[a-b*r[k]/r[pivot] for a,b in zip(v,f)] for k,v in enumerate(base) if k!=pivot]
    return base

def signs(J):
    a,b,c=J
    d,e=[j for j in labels if j not in J]
    free=[(b,d),(b,e),(c,b),(c,d),(c,e)]
    for seq in product((1,-1),repeat=5):
        dic=dict(zip(free,seq))
        yield seq,[{t:ratio(t,j)*dic.get((j,t),1) for t in labels if t!=j} for j in J]

def interp(indices,k,X):
    ans=U
    for j in indices:
        if j!=k: ans=ans*br(X,A[j])/L(k,j)
    return ans

def row(M,X):
    keys=list(M)[:3]
    return [M[k]*interp(keys,k,X) if k in keys else O for k in labels]

def linear(M):
    j=list(M)[3]
    a=row(M,A[j])
    a[j]=-M[j]
    return a

def H(M,j,weights,X):
    z=sum(a*b for a,b in zip(weights,row(M,X)))
    return br(X,A[j])*z*z

def extra(J,Ms,w):
    a,b,c=J
    x=(2*U,U)
    X,Y,Z=(H(M,j,w,x) for j,M in zip(J,Ms))
    return R(c,b)*X+R(a,c)*Y-R(a,b)*Z

def add(u,v):return [x+y for x,y in zip(u,v)]

def analyze(J,seq,Ms):
    base=kernels(5,[linear(M) for M in Ms])
    if any(not any(v[j] for v in base) for j in labels):return 'weight'
    assert len(base)==2
    f,g=base
    a=extra(J,Ms,f)
    c=extra(J,Ms,g)
    b=extra(J,Ms,add(f,g))-a-c
    assert any((a,b,c))
    missing=[]
    for j in labels:
        S,T=g[j],-f[j]
        if not a*S*S+b*S*T+c*T*T:missing.append(j)
    if missing:
        j=missing[0]
        # A homogeneous factor is f[j]*S+g[j]*T.
        if f[j]:
            d=a/f[j]; e=(b-d*g[j])/f[j]
        else:
            d=b/g[j]; e=c/g[j]
        assert d*f[j]==a and d*g[j]+e*f[j]==b and e*g[j]==c
        weights=[v*e-w*d for v,w in zip(f,g)]
        if not all(weights):return 'bothzero'
        return examine(J,seq,Ms,weights)
    raise ArithmeticError("quadratic has no weight factor")


def convolution(f,g):
    out=[O]*(len(f)+len(g)-1)
    for a,x in enumerate(f):
        for b,y in enumerate(g):
            out[a+b]+=x*y
    return out

def evaluate(F,x):
    return sum(c*x[0]**(len(F)-1-k)*x[1]**k for k,c in enumerate(F))
def linear_factor(j):
    return [A[j][1],-A[j][0]]
def quad(M,w):
    a=sum(x*y for x,y in zip(w,row(M,A[4])))
    c=sum(x*y for x,y in zip(w,row(M,A[0])))
    b=sum(x*y for x,y in zip(w,row(M,A[1])))-a-c
    return [a,b,c]
def quotient(F,j):
    if j==4:
        assert not F[0]
        return [-v for v in F[1:]]
    rem=[F[0]]
    for v in F[1:-1]:
        rem.append(v+rem[-1]*A[j][0])
    assert not F[-1]+rem[-1]*A[j][0]
    return rem

def classify(F):
    a,b,c,d,e=F
    ii=12*a*e-3*b*d+c*c
    jj=72*a*c*e+9*b*c*d-27*a*d*d-27*e*b*b-2*c**3
    if 4*ii**3-jj**2:return 5
    if not a:
        if not e:
            assert b or d or c
            return 1 if not (b or d) else 3
        a,b,c,d,e=e,d,c,b,a
    val=4*a*c-b*b
    if 8*a*a*d==b*val and 64*a**3*e==val**2:return 1
    return 3

def examine(J,seq,Ms,weights):
    a,b,c=J
    F,G,T=[quad(M,weights) for M in Ms]
    # Sylvester resultant of two binary quadratic forms
    res=(F[0]*G[2]-F[2]*G[0])**2-(F[0]*G[1]-F[1]*G[0])*(F[1]*G[2]-F[2]*G[1])
    if not res:return 'common'
    P,Q,W=[convolution(linear_factor(j),convolution(f,f)) for j,f in zip(J,(F,G,T))]
    def member(j):
        return [(R(j,b)*x+R(a,j)*y)/R(a,b) for x,y in zip(P,Q)]
    assert member(c)==W
    for j in labels:
        for k in labels:
            assert evaluate(member(j),A[k])==R(k,j)*weights[k]**2
    profile=tuple(sorted(classify(quotient(member(j),j)) for j in labels if j not in J))
    assert profile==(5,5)
    return profile

def main():
    expected=[(4,16,12),(0,16,16),(0,16,16)]
    for J,(weight,both,free) in zip([(0,1,2),(0,1,4),(0,3,4)],expected):
        results=Counter(analyze(J,seq,M) for seq,M in signs(J))
        assert sum(results.values())==32
        assert (results['weight'],results['bothzero'],results[5,5])==(weight,both,free)
        print(J,"zero in the linear kernel, two invalid roots, both remaining fibres simple:",
              weight,both,free)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    main()
