"""Classify all geometric low-genus images for at least seven rational centres.

The input repeats --centre x y. Coordinates may be integers or fractions.
The default is the nine-centre configuration attaining the two-image bound.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from math import gcd,lcm,isqrt
from re import fullmatch
from sys import argv
from sympy import Rational
from bounds import fibre

INF=None


def sec(P):
    if P is INF:
        return (F(1),F(0),F(0),F(0))
    x,y=P
    return (x*x+y*y,x,y,F(1))


def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-
            a[1]*(b[0]*c[2]-b[2]*c[0])+
            a[2]*(b[0]*c[1]-b[1]*c[0]))


def triple(rows):
    r=[sec(P) for P in rows]
    h=[(-1)**i*det(*(v[:i]+v[i+1:] for v in r)) for i in range(4)]
    assert any(h)
    m=lcm(*(z.denominator for z in h))
    w=[int(m*z) for z in h]
    g=gcd(*w)
    if next(x for x in w if x)<0:
        g=-g
    return tuple(x//g for x in w)


def on(L,P):
    return sum(a*b for a,b in zip(L,sec(P)))==0


def reflect(L,P):
    q,a,b,c=L
    if not q:
        if P is INF:
            return INF
        x,y=P
        r=2*(a*x+b*y+c)/(a*a+b*b)
        return (x-r*a,y-r*b)
    u,v=F(-a,2*q),F(-b,2*q)
    rs=u*u+v*v-F(c,q)
    if P is INF:
        return (u,v)
    if P==(u,v):
        return INF
    x,y=P
    scale=rs/((x-u)**2+(y-v)**2)
    return (u+scale*(x-u),v+scale*(y-v))


def is_square(x):
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator


def classify(centres):
    pts=tuple((F(x),F(y)) for x,y in centres)
    r=len(pts)
    if r<7 or len(set(pts))!=r:
        raise ValueError("Supply at least seven distinct rational centres")
    S=pts+(INF,)
    ids={P:j for j,P in enumerate(S)}
    candidates=set()
    # At most four nonfixed labels. Any seven labels contain a fixed triple.
    for tri in combinations(S[:7],3):
        candidates.add(triple(tri))
    answers=[]
    for L in sorted(candidates):
        fixed=[j for j,P in enumerate(S) if on(L,P)]
        if len(fixed)<r-3:
            continue
        orbits=set()
        for j,P in enumerate(S):
            T=reflect(L,P)
            assert reflect(L,T)==P and (T==P)==(j in fixed)
            if T!=P:
                orbits.add(tuple(sorted({j,ids.get(T,j)})))
        k=len(orbits)
        if k>2:
            continue
        q,a,b,c=L
        ranktuple=(int(k==2),1<<(r-k),k,2*k)
        coeffs=[Rational(v,q or 1) for v in L]
        # Independent projective branch-vector test with the conjugate label list.
        assert fibre([(Rational(x),Rational(y)) for x,y in pts],coeffs)==ranktuple
        answers.append((L,fixed,sorted(orbits),ranktuple))
    assert len(answers)<=2 and (r<10 or len(answers)<=1)
    if r>=8 and len(answers)==2:
        assert set(answers[0][1]+answers[1][1])==set(range(r+1))
    return answers


def square_conditions(pts,L,fixed,orbits):
    q,a,b,c=L
    if not q:
        return is_square(F(a*a+b*b))
    u,v=F(-a,2*q),F(-b,2*q)
    rs=u*u+v*v-F(c,q)
    x0,y0=pts[fixed[0]]
    if not all(is_square(((pts[j][0]-x0)**2+(pts[j][1]-y0)**2)/rs)
               for j in fixed[1:]):
        return False
    for pair in orbits:
        if len(pair)<2:
            continue
        if len(pts) in pair:
            if not is_square(rs):
                return False
        else:
            x,y=pts[pair[0]]
            if not is_square(rs/((x-u)**2+(y-v)**2)):
                return False
    return True


def report(centres,sharp=False):
    r=len(centres)
    results=classify(centres)
    print(f"{r} centres, {(r+1)*2**(r-1)} exceptional rational curves.")
    print("Other low-genus images:",len(results))
    print("Equation order: x^2+y^2, x, y, 1. Labels start at zero. Infinity =",r)
    for L,fixed,orbits,(g,n,k,b) in results:
        print("Coefficients",L,"fixed",fixed,"nonfixed orbits",orbits)
        print(f"  {n} components of genus {g}, rank {k}, {b} branches.")
        pts=[(F(x),F(y)) for x,y in centres]
        if not square_conditions(pts,L,fixed,orbits):
            print("  Constant square test failed. No rational solution away from the centres.")
        elif k<=1:
            print("  Infinitely many rational-coordinate signed points on this image.")
        elif sharp:
            print("  Infinitely many solutions by the recurrence in Cross.lean, starting at t = 2079/520.")
        else:
            print("  Constant square test passed. Genus-one arithmetic is still needed.")
    print("Geometric counts do not assert that components have rational points.")


def cross(a,b):
    return [(i,0) for i in a]+[(0,j) for j in b]


def tests():
    for n in (7,8,9,10,12):
        ans=classify([(i,2*i) for i in range(n)])
        assert len(ans)==1 and ans[0][3]==(0,2**n,0,0)
        assert not classify([(i,i*i) for i in range(n)])
    for a in ((-2,-1,1),(-2,-1,1,2),(-1,0,1,2),(-2,-1,0,1,2)):
        P=cross(a,(-2,-1,1,2))
        ans=classify(P)
        assert len(ans)==2 and all(row[3][0]==1 for row in ans)
    line=[(i,0) for i in range(6)]+[(2,1),(2,-1)]
    assert classify(line)[0][3]==(0,128,1,2)
    circle=[(F(1-j*j,1+j*j),F(2*j,1+j*j)) for j in range(8)]
    assert classify(circle)[0][3]==(0,128,1,2)
    assert classify(circle+[(0,0)])[0][3]==(0,256,1,2)
    assert classify(circle+[(0,0),(0,3),(0,F(1,3))])[0][3]==(1,512,2,4)
    assert not square_conditions(circle,*classify(circle)[0][:3])
    good=[(F(1-j*j,1+j*j),F(2*j,1+j*j)) for k in range(2,10)
          for j in [F(k*k-1,2*k)]]
    assert square_conditions(good,*classify(good)[0][:3])
    for h in [[5],[5,9],[0,5,9]]:
        P=cross([-9,-5,*h],[-9,-5,5,9])
        L=classify(P)
        assert len(L)==2 and all(square_conditions(P,*row[:3]) for row in L)
    p,u,v,q=2079,3329,5121,520
    for n in range(7):
        assert u*u==p*p+25*q*q and v*v==p*p+81*q*q
        assert p%2==u%2==v%2==1 and q%(2**(n+4))==2**(n+3)
        p,u,v,q=(p**4-2025*q**4,p**4+50*p*p*q*q+2025*q**4,
                 p**4+162*p*p*q*q+2025*q**4,2*p*u*v*q)
    for a in range(3,500):
        assert 5*a*(5*a-9)>18*(a-1)**2
    print("Many-centre graph lists, branch ranks and sharp two-image examples checked.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    p=ArgumentParser(description=__doc__)
    p.add_argument("--centre",nargs=2,type=F,action="append")
    p.add_argument("--tests",action="store_true")
    args=p.parse_args([" "+x if fullmatch(r"-[0-9]+/[0-9]+",x) else x for x in argv[1:]])
    if args.tests or not args.centre:
        tests()
    report(args.centre or cross((-9,-5,0,5,9),(-9,-5,5,9)),sharp=not args.centre)
