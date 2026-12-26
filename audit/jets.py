"""Exact checks for the explicit geometric Witt-jet argument.

Exact fractions and integer powers check all 83 projection terms.
No large-characteristic simulation enters the proof.
"""
from fractions import Fraction as R
from itertools import product
from math import comb, factorial, prod
from sympy import Matrix, expand, symbols, factor


def flag():
    # Intersection pairing in the basis Fu,Fv,E,B on the modification.
    gram=Matrix([[0,16,0,0],[16,0,0,0],[0,0,-80,0],[0,0,0,-40]])
    u,v,E,B=[Matrix.eye(4).col(i) for i in range(4)]
    H=u+v
    K=H/2
    L=(u-E)/2+B
    D=2*L-K
    mult=lambda x,y: (x.T*gram*y)[0]
    assert [mult(X,X) for X in (K,H,L,K-L,D)]==[8,32,-60,-60,-248]
    assert [mult(X,D) for X in (K,B)]==[0,-80] and mult(L,K-L)==64
    x,y,l=symbols("x y l")
    Q=(x+y)/2*L+(x-y)/2*(K-L)-l*H
    rr=6+mult(Q,Q-K-B)/2
    assert expand(rr-6-(x-4*l)**2+31*y**2+2*(x-4*l)-20*y)==0
    assert expand(mult(K+B-Q,H))==16+32*l-8*x
    t,w=symbols("t w")
    assert Matrix([t*w**2,t]).jacobian([t,w]).det()==-2*t*w
    a,b=symbols("a b")
    assert factor(Matrix([a*a,b*b]).jacobian([a,b]).det())==4*a*b
    assert mult(K+2*H,u)==mult(K+2*H,v)==40
    print("Flag intersections, Jacobians, chi and restriction degree checked.")


def compositions(n,t):
    if n==1:
        yield (t,)
    else:
        for i in range(t+1):
            for tail in compositions(n-1,t-i):
                yield (i,*tail)


def miniatures():
    # Regression tests for both moments, the slack layer and the exact boxes.
    for n,t in product(range(2,7),range(1,10)):
        a=list(compositions(n,t))
        N=comb(t+n-1,n-1)
        assert len(a)==N
        for i in range(2):
            assert n*sum(z[0] for z in a)==N*t
            assert n*(n+1)*sum(z[0]*z[i] for z in a)==N*(t*(t-1)+(i==0)*t*(t+n))
        for s in range(t+1):
            assert t*sum(z[0]<s for z in a)<=s*n*N
    for t in range(1,13):
        weights=(2,2,3,3)
        T=t+sum(weights)
        good={}
        for z in compositions(5,T):
            e=tuple(a//b for a,b in zip(z[1:],weights))
            if sum(i*j for i,j in zip(e,weights))<=t:
                good[e]=good.get(e,0)+1
            else:
                assert z[0]<T-t
        assert set(good.values())=={36}
        assert set(good)=={e for e in product(*(range(t//w+1) for w in weights))
                           if sum(i*j for i,j in zip(e,weights))<=t}
    print("Discrete simplex and box identities passed small exhaustive checks.")


def constants():
    M,T0=10**4,10**10
    m=82
    k=2*m+1
    J=range(1,m+1)
    H=sum(R(1,j) for j in J)
    Q=sum(R(1,j*j) for j in J)
    assert sum(10**6//j for j in J)==4989990
    assert sum(10**6//(j*j)+1 for j in J)==1632861
    assert R(4989,1000)<H<5 and Q<R(1633,1000)
    gap=(4*R(4989,1000)**2-60*R(1633,1000))/(k*(k+1))
    assert gap>R(57,10**6)
    assert (1-R(1,M*T0))*gap-60*Q/(k*M*T0)>R(56,10**6)
    S=R(m*(m+1),M*T0)
    assert S<=R(1,10**10)
    assert 64*S+8*S/M+R(22,M*T0)+R(98,M*M)<R(2,10**6)
    assert k*S<R(1,10**6)
    assert 2*H/k<R(61,1000)
    assert R(56-2-1,10**6)>8*R(61,1000)/M
    print("Moment gap exceeds 57/10^6. First moment, rounding and shell costs checked.")

    # Divide the thresholds, derivative budget and pole orders by t.
    thresholds=[R(1,12500000)*R(5,6)**(m+1-c) for c in range(1,m+2)]
    limit=R(6,12500000)
    assert 0<thresholds[0]<sum(thresholds)<limit
    loss=(m+1)*limit
    assert R(1,M)-R(5,2)*loss==R(1,2500000)
    assert 40*(2+loss)<=81
    terms=[]
    for c,T in enumerate(thresholds,1):
        length_factor=R(factorial(c),factorial(c-1))
        cap=81*c*length_factor//T**c
        direct=81*c*c*(12500000*6**(83-c))**c//(5**(83-c))**c
        assert cap==direct
        terms.append(comb(m,c-1)*cap)
    side=sum(terms)
    assert 14*10**597<side<15*10**597
    assert 2*side+80<=32*10**597
    print("83 thresholds and both slices checked. 2*sum + 80 <= 32*10^597.")


def lattice():
    for weights in [(1,), (1,3), (1,5,25), (1,2,8,32)]:
        c=len(weights)
        for n in range(25):
            for d in (1,2,7):
                monomials=sum(sum(v*w for v,w in zip(values,weights))<=n//d
                              for values in product(*(range(n//(d*w)+1) for w in weights)))
                assert comb(n//d+c,c)<=monomials*prod(weights)
                assert n**c<=factorial(c)*monomials*prod(weights)*d**c
    print("Weighted monomial counts passed small exhaustive checks.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    flag()
    miniatures()
    lattice()
    constants()
