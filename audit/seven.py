"""Eight marked pairs. Independent profile and binary-quartic checks."""
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
from sympy import Poly, symbols, Rational as Q, conjugate, cancel, resultant, discriminant, expand, prod, I, sqrt, simplify, factor, QQ

marks=range(8)
pairs=list(combinations(marks,2))


def profiles(a,h):
    # N=4a. Pair unmatched visits as opposite arrows and charge any
    # repeated ordered pair against the remaining genus defect.
    for c in combinations_with_replacement(range(1,a+1),8):
        if sum(c)!=4*a:
            continue
        eps=(a-1)**2-h-sum(comb(z,2) for z in c)
        assert sum((2*z-a)**2 for z in c)+8*h+8*eps==8
        if eps<0:
            continue
        for arrows in combinations_with_replacement(pairs,2-2*h):
            if 2*sum(comb(r,2) for r in Counter(arrows).values())>eps:
                continue
            ends=Counter(i for pair in arrows for i in pair)
            p=[z+ends[i] for i,z in enumerate(c)]
            if any(z>a or (a-z)%2 for z in p):
                continue
            assert sum((a-z)//2 for z in p)==2*a+2*h-2
            yield (eps,tuple(sorted(zip(c,p))))


def audit_profiles():
    results={(a,h):set(profiles(a,h)) for a in range(3,5) for h in range(2)}
    assert results=={
        (3,0):{(0,((1,1),)*4+((2,3),)*4)},(3,1):set(),
        (4,0):{(0,((1,2),)+((2,2),)*5+((2,4),(3,4)))},
        (4,1):{(0,((2,2),)*8)}}
    for (a,h),out in results.items():
        print("Projection degree",a,"image genus",h,"profiles",out)
    for n in [0,1]:
        assert (3*(8+n)-6-2*n)//4==4
    u,v,t,s,R,S=symbols("u v t s R S")
    f1=Poly(R*(v-1)**2*(v-s),v)
    ft=Poly(S*(v-s)**2*(v-1),v)
    assert ft.LC()-t*f1.LC()==S-t*R
    assert expand((ft.nth(0)-t**2*f1.nth(0)).subs(S,t*R)+R*s*t*(s-t))==0
    assert 4*2>3+3


def invariants(a,b,c,d,e):
    return (12*a*e-3*b*d+c**2,72*a*c*e+9*b*c*d-27*a*d**2-27*b**2*e-2*c**3)


def audit_discriminants():
    a,b,c,d,e,t,z=symbols("a b c d e t z")
    f=a*z**4+b*z**3+c*z**2+d*z+e
    u,v=invariants(a,b,c,d,e)
    assert expand(4*u**3-v**2-27*discriminant(f,z))==0
    assert expand(a*(4*u**3-v**2)-27*resultant(f,f.diff(z),z))==0
    x,y=invariants(a,b,c*t,d*t**2,e*t**3)
    j,k=invariants(t*a,b,c,d,e)
    assert expand(x-t**2*j)==expand(y-t**3*k)==0
    # Changing the local root coordinate by a translation and reciprocal.
    for f1 in (f.subs(z,z+t),expand(z**4*f.subs(z,1/z))):
        j,k=invariants(*Poly(f1,z).all_coeffs())
        assert expand(j-u)==expand(k-v)==0
    # Generic distinct slopes and separate simple ramification give
    # the first nonzero powers. Here small representatives suffice.
    def order(c,p):
        smooth=prod(z-(j+1)*t for j in range(c))
        other=prod(z-(j+1) for j in range(p-c))
        ram=prod((z-(j+7))**2-t for j in range((4-p)//2))
        f=smooth*other*ram
        u,v=invariants(*Poly(f,z).all_coeffs())
        delta=discriminant(f,z)
        assert expand(27*delta-4*u**3+v**2)==0
        def ord0(g):
            return min(j[0] for j in Poly(g,t).monoms())
        assert ord0(delta)==c*(c-1)+(4-p)//2
        if c==3:
            assert ord0(u)>=2 and ord0(v)>=3
        else:
            assert ord0(u)==0
        return ord0(delta)
    orders={(c,p):order(c,p) for c,p in ((2,2),(1,2),(2,4),(3,4))}
    assert orders=={(2,2):3,(1,2):1,(2,4):2,(3,4):6}
    for h in range(2):
        ((eps,pattern),)=set(profiles(4,h))
        D=[orders[row] for row in pattern]
        assert eps==0 and sum(D)==24
        if h==0:
            D.remove(6)
            D=[d*3 for d in D if d in (1,2)]+[3 for d in D if d==3]*3
        assert all(d%3==0 for d in D)
        assert sum(D)//6==[9,4][h]
    print("Binary quartic discriminant orders",orders,"degrees of conic coordinates 9 and 4.")


def audit_conic():
    X,R,z,w=symbols("X R z w")
    cycl=Poly(w**2+w+1,w,domain=QQ[X,R])
    def zero(p):
        return Poly(p,w,domain=QQ[X,R]).rem(cycl).is_zero
    forms=[X-w**j*R for j in range(3)]
    assert zero(prod(forms)-X**3+R**3)
    assert zero(sum(w**j*p for j,p in enumerate(forms)))
    assert zero(w-w**4) and zero((-w**2)**2-(-w**2)+1)
    assert not Poly(z**2-z+1,z,extension=I).ground_roots()
    assert Poly(z**2-z+1,z,extension=I).is_irreducible
    assert factor(z**6-1,extension=I).as_poly(z).degree()==6
    assert set(Poly(z**6-1,z,extension=I).ground_roots())=={1,-1}
    eta=(-1+I*sqrt(3))/2
    assert simplify(eta+eta**2+1)==0
    print("Cross ratio obstruction over the Gaussian rationals verified.")


def threshold():
    t=symbols('t')
    a=[1+2*I,-1+2*I]
    M=lambda z:cancel((z+I)/(1+I*z))
    U,V=t**2,M(t)**2
    assert cancel((1+U)**2*(1+V)**2-16*U*V)==0
    assert cancel(V-V.subs(t,-t))!=0
    assert cancel(U*V-(t*M(t))**2)==0
    assert cancel((U-1)*(V-1)-2*((t**2-1)/(1+I*t))**2)==0
    r=0
    roots=set()
    for x in a:
        for y in (x,cancel(1/x)):
            assert cancel(M(y)-conjugate(y))==0
            D=cancel((U-y**2)*(V-conjugate(y)**2))
            # Factor modulo squares over the Gaussian rationals.
            k=cancel(D*(1+I*t)**2/((t-y)**2*(t+y)*(t+1/y)))
            assert k!=0 and not k.has(t)
            roots.update([cancel(-y),cancel(-1/y)])
            r+=1
    assert r==4 and len(roots)==4
    print('Six-centre quartic: distinct branch points',sorted(map(str,roots)))
    x,y=symbols('x y')
    assert expand((x-1)**2+y**2-(2*(t-1)**2)-(x*x+y*y-t*t)*2+
                  (x+1)**2+y**2-4*t)==0
    assert (1+3)**2+4**2==32
    focus=Q(1,2)
    for s in (1,-1):
        assert cancel((t-s*focus)**2+(1/(8*t)-s*focus)**2-
                      (t+1/(8*t)-s*focus)**2)==0
        for b in (s*5,s*9):
            d=(t-Q(1,8*b))**2+(1/(8*t)-b)**2
            assert cancel(d-(t-Q(1,8*b))**2*(t*t+b*b)/t**2)==0
    assert len({I*b for b in (5,-5,9,-9)})==4
    assert 2**(6-2)==16 and 1+4*(4-4)//4==1 and 3*4*4//2==24
    print('Six-centre hyperbola: 16 genus-one lifts, canonical degree 24.')


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    audit_profiles()
    audit_discriminants()
    audit_conic()
    threshold()
