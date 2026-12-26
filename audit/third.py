"""Square: every fixed image of projection degrees at most three.

All interpolation equations are recomputed from root multiplicities.
The larger two eliminants are certified by integer Sylvester matrices.
"""
from itertools import product
from math import factorial
import flint
from sympy import (I, Matrix, Poly, QQ, Rational, conjugate, discriminant,
                   div, expand, groebner, im, linsolve, re, symbols)

s,t,r,R,z=symbols("s t r R z")
alpha=[-1,-I,I,1,None]
beta=[-1,I,-I,1,None]
one=Rational(1)


def critical():
    P=t*t*((-r-2)*t+2*r+3)-I*(r*t+1)
    G=r**4+(2-8*I)*r**3-36*I*r**2-54*I*r-27*I
    assert expand(discriminant(P,t)-(-4+4*I)*G)==0
    for x,y in product(range(11),repeat=2):
        u,v=expand(G.subs(r,x+I*y)).as_real_imag()
        assert u%11 or v%11
    print("No Gaussian root for the right-triangle critical-value test modulo 11.")


def cubic(w,a):
    return t*(4*w**2*t-3*w**2-2*w+1)**2-a*(4*w*t-(w+1)**2)**2


def minors(a):
    p=Poly(cubic(r,a),t).all_coeffs()
    q=Poly(cubic(R,conjugate(a)),t).all_coeffs()
    # t descending, degree four through zero.
    M=Matrix([[0]+v for v in [p,q]]+[v+[0] for v in [p,q]])
    def data(k):
        det=M.extract(range(4),[i for i in range(5) if i!=k]).det(method="domain-ge")
        D=Poly(det,R,r,extension=I)
        assert D.degree_list()==(8,8)
        return [[(int(re(D.nth(a,b))),int(im(D.nth(a,b)))) for b in reversed(range(9))]
                for a in range(9)]
    return [data(0),data(4)]


def value(data,w):
    out=[]
    for line in data:
        a=b=0
        for x,y in line:
            a=a*w+x
            b=b*w+y
        out.append((a,b))
    return out


def norm(f,g,w):
    # Determinant of the realification of the complex Sylvester matrix.
    rows=[[(0,0)]*j+value(v,w)+[(0,0)]*(7-j) for v in [f,g] for j in range(8)]
    M=[[x for x,y in L]+[-y for x,y in L] for L in rows]
    M+=[[y for x,y in L]+[x for x,y in L] for L in rows]
    return int(flint.fmpz_mat(M).det())


def interp(f,g):
    # Degree at most 2*16*8. Newton differences at consecutive integers.
    vals=[norm(f,g,j) for j in range(257)]
    a=flint.fmpz_poly([0])
    x=flint.fmpz_poly([0,1])
    b=1
    for j in range(257):
        c,rem=divmod(vals[0],factorial(j))
        assert not rem
        a+=b*c
        b*=x-j
        vals=[w-v for v,w in zip(vals,vals[1:])]
    assert norm(f,g,-7)==a(-7)
    return a


def adjacent():
    assert expand(cubic(r,1)-(t-1)*(4*r**2*t-(r+1)**2)**2)==0
    a,b=[interp(f,g) for f,g in zip(minors(-I),minors(1-I))]
    d=a.gcd(b)
    x=flint.fmpz_poly([0,1])
    assert (a.degree(),b.degree())==(256,250)
    assert d//d.content()==x**8*(x*x-1)**8*(3*x*x+1)**2
    for u in (1,-1):
        assert expand(cubic(u,z)-(t-z)*(4*u*t-(u+1)**2)**2)==0
    print("Two double singleton vertices: norm degrees 256, 250, primitive gcd degree 28.")


def form():
    vars_=[]
    F=0
    for i in range(4):
        for j in range(i+1):
            x,y=symbols(f"x{i}{j} y{i}{j}",real=True)
            F+=x*s**i*t**j
            vars_.append(x)
            if i!=j:
                F+=I*y*s**i*t**j+(x-I*y)*s**j*t**i
                vars_.append(y)
    return expand(F),vars_


def ev(F,i):
    return expand(F.subs(s,alpha[i])) if i<4 else expand(F).coeff(s,3)


def cell(F,i,j):
    v=ev(F,i)
    return expand(v.subs(t,beta[j])) if j<4 else v.coeff(t,3)


def parts(f):
    return [expand(p) for p in expand(f).as_real_imag() if p!=0]


def model(m,pairs,singles,scale):
    F,V=form()
    eq=[cell(F,a,b) for a,b in pairs]
    for i,M in enumerate(m):
        for h in range(M):
            for k in range(M-h):
                eq.append(F.diff(s,h).diff(t,k).subs({s:alpha[i],t:beta[i]}))
    if scale!=4:
        eq.append(cell(F,4,4))
    eq.append(cell(F,scale,scale)-1)
    system=[p for e in eq for p in parts(e)]
    val,=linsolve(system,*V)
    sub=dict(zip(V,val))
    assert all(expand(e.xreplace(sub))==0 for e in system)
    free=sorted(set().union(*(p.free_symbols for p in val)),key=str)
    F=expand(F.xreplace(sub))
    other={i:j for a,b in pairs for i,j in ((a,b),(b,a))}
    polys=[]
    for i in range(5):
        g=ev(F,i)
        if i in singles:
            # Evaluate the binary formula, even when degrees drop.
            a,b,c,d=[g.coeff(t,z) for z in [3,2,1,0]]
            delta=18*a*b*c*d-4*b**3*d+b*b*c*c-4*a*c**3-27*a*a*d*d
        else:
            j=other.get(i,i)
            if j==4:
                assert g.coeff(t,3)==0
                Q=g
            else:
                Q,h=div(g,t-beta[j],t)
                assert expand(h)==0
            a,b,c=[expand(Q).coeff(t,z) for z in [2,1,0]]
            delta=b*b-4*a*c
        polys.extend(parts(delta))
    return F,free,polys


cases={
    "A1":((0,2,1,3),[],[0,1],0),
    "A2":((0,2,3,1),[],[0,1],0),
    "B1":((2,2,0,0),[(0,1),(2,3)],[],2),
    "B2":((2,0,2,0),[(0,1),(2,3)],[],1),
    "B3":((2,0,0,2),[(0,1),(2,3)],[],1),
    "C":((2,2,0,0),[(0,3),(1,2)],[],2),
    "D":((2,1,3,0),[(0,3)],[4],4)}


def elimination(case):
    F,vs,p=model(*cases[case])
    def verify(q):
        return groebner(p,*vs,domain=QQ,order="grevlex").reduce(expand(q))[1]==0
    def radical(q):
        assert verify(q**2)
        p.append(q)
    if case=="D":
        assert verify(1)
        return
    if case in ("A1","A2","B1"):
        assert list(map(str,vs))==["x31","x32","y31","y32"]
    else:
        assert list(map(str,vs))==["x32","y30","y31","y32"]
    a,b,c,d=vs
    if case=="C":
        assert verify((256*d**2-32*d-1)*(256*d**2+32*d-1)*(65536*d**4+1536*d**2+1))
        return
    if case=="A1":
        radical(c)
        radical(b+d)
        test=[a,-4*a*a,0,4*a*a]
    if case=="A2":
        radical(b+d)
        radical(c+a)
        test=[a,-4*a*a,-a,4*a*a]
    if case=="B1":
        radical(c)
        test=[a,-2*a*a,0,-2*a*a]
    if case=="B2":
        assert all(verify(w) for w in (a-d,c*c-8*b*d,(16*b-1)*c,
                    (16*b-1)*(16*b-32*d+1),(16*b-1)*d*(32*d-1)))
        # d cannot be zero since a=d. Away from b=1/16 one gets the
        # isolated specialization: its first marked fibre is ramified.
        h=F.subs({a:one/32,b:0,c:0,d:one/32})
        disc=Poly(discriminant(h,t).subs(s,s-1),s)
        assert min(i[0] for i in disc.monoms())==3
        p.append(16*b-1)
        test=[2*c*c,one/16,c,2*c*c]
    if case=="B3":
        test=[2*c*c,-one/8,c,2*c*c]
    assert all(verify(v-w) for v,w in zip(vs,test))
    H=expand(F.subs(dict(zip(vs,test)),simultaneous=True))
    line= s+I*t-1-I if case.startswith("A") else s-I*t
    assert expand(H.subs(s,s-line))==0


def opposite():
    a,b,h=symbols("a b h")
    D=expand(t**2*(t-a)**4+h*(t-b)**4)
    assert [D.coeff(t,j) for j in (6,5,4,3)]==[1,-4*a,6*a*a+h,-4*a**3-4*b*h]


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    critical()
    adjacent()
    opposite()
    for case in cases:
        elimination(case)
        print("Fibre constraints checked",case)
