"""Integer upper bounds for rational points. Huge powers are printed symbolically.

For a pencil, the program checks the geometric genus from the actual marked
points. The small-degree square corollary is applied automatically for --plane.
For the remaining general plane and Chow bounds the genus is an input.
Inputs are integers or fractions. No floating-point arithmetic is used.
"""
from argparse import ArgumentParser
from sys import argv
from re import fullmatch
from math import comb, gcd, isqrt, lcm
from sympy import I, Matrix, Poly, Rational, expand, symbols


def log_up(n):
    if n<1:
        raise ValueError("Positive argument required")
    return int(n-1).bit_length()


def ht(coords):
    den=lcm(*(int(x.q) for x in coords))
    integral=[int(x*den) for x in coords]
    div=gcd(*integral)
    if div==0:
        raise ValueError("Zero projective vector")
    return log_up(max(map(abs,integral))//div)


def rank(vectors):
    piv={}
    for v in vectors:
        while v:
            i=v.bit_length()
            if i not in piv:
                piv[i]=v
                break
            v ^= piv[i]
    return len(piv)


def fibre(points,coeffs):
    """A line ax+by+c=0 or a circle x^2+y^2+ax+by+c=0."""
    q,a,b,c=coeffs
    if q not in (0,1):
        raise ValueError("First coefficient must be zero or one")
    r=len(points)
    if r<4 or len(set(points))!=r:
        raise ValueError("At least four distinct rational centres required")
    M=Matrix([[-a+I*b,-2*c],[2*q,a+I*b]])
    if expand(M.det())==0:
        raise ValueError("Degenerate base curve")
    U=[(x+I*y,1) for x,y in points]+[(1,0)]
    V=[(x-I*y,1) for x,y in points]+[(1,0)]
    masks=[1<<i for i in range(r)]+[(1<<r)-1]
    remaining=set(range(r+1))
    branch=[]
    for i,p in enumerate(U):
        u,v=M*Matrix(p)
        z=masks[i]
        for j,(s,t) in enumerate(V):
            if expand(u*t-v*s)==0:
                z^=masks[j]
                remaining.remove(j)
                break
        if z:
            branch.append(z)
    branch.extend(masks[j] for j in remaining)
    k=rank(branch)
    n=1<<k
    if (n*(len(branch)-4))%4:
        raise ArithmeticError("Riemann-Hurwitz integrality failed")
    return 1+n*(len(branch)-4)//4,1<<(r-k),k,len(branch)


def output(n,eta,tail,multiplier=1):
    print(f"M = {15*n}^2000000000 * {1+eta} + {15*n}^40000000000000000")
    print(f"L = {multiplier} * M + {tail}")
    print("The height is at most L. Every primitive coordinate has |value| <= 3^L.")
    print("Use this symbolic bound under the independent plane-height input [M].")


def pencil(points,coeffs):
    g,c,k,b=fibre(points,coeffs)
    print(f"Geometric components = {c}, rank = {k}, branch count = {b}, genus = {g}")
    if g<2:
        print("No high-genus height bound applies.")
        return
    r=len(points)
    n=(int(coeffs[0])+1)*(1<<r)
    H=ht(coeffs)+sum(ht([x,y,Rational(1)]) for x,y in points)
    eta=n*(H+log_up(1+6*(r+1)*n*n))
    print("For the affine signed-distance points over Q on this pencil member")
    output(n,eta,H+log_up(6))


def conic(coeffs):
    """Explicit bound for all smooth rational conics, for the square only."""
    a,b,c,d,e,f=coeffs
    det=4*a*c*f+b*d*e-a*e*e-c*d*d-b*b*f
    if not det:
        raise ValueError("The homogeneous conic is singular")
    k=next(j for j in (0,1,-1) if a*j*j+b*j+c != 0)
    data=ht(coeffs)+log_up(3)
    n=32
    eta=n*(data+log_up(1+8*5*n*n))
    print(f"Square, nonsingular conic. Use x = t + ({k}) y.")
    print("The low-genus components are excluded by Theorem 2.")
    output(n,eta,data+log_up(8))


def has_square(points):
    """A rational similarity, including rational scale, suffices."""
    pts=set(points)
    for x,y in pts:
        for u,v in pts:
            a,b=u-x,v-y
            if (a or b) and (x-b,y+a) in pts and (u-b,v+a) in pts:
                norm=Rational(a*a+b*b)
                if isqrt(int(norm.p))**2==norm.p and isqrt(int(norm.q))**2==norm.q:
                    return True
    return False


def small_factor(F):
    if F.total_degree()<=5:
        return True
    if F.total_degree()!=6:
        return False
    x,y=F.gens
    s,t=symbols("s t")
    G=Poly(F.as_expr().subs({x:(s+t)/2,y:(s-t)/(2*I)}),s,t,extension=I)
    return max(G.degree_list())<=3


def plane_scope(points,F):
    if has_square(points):
        if small_factor(F) or all(small_factor(g) for g,e in F.factor_list()[1]):
            return "the square and the degrees of the factors"
    if len(points)>=7:
        from fractions import Fraction
        from many import classify, square_conditions
        pts=[(Fraction(x),Fraction(y)) for x,y in points]
        x,y=F.gens
        for L,fixed,orbits,_ in classify(pts):
            q,a,b,c=L
            h=Poly(q*(x*x+y*y)+a*x+b*y+c,x,y,domain="QQ")
            if F.rem(h).is_zero and square_conditions(pts,L,fixed,orbits):
                return None
        return "the classification for seven or more centres"
    return None


def plane(points,coeffs):
    """F in descending degree, then descending x exponent within each degree."""
    r=len(points)
    if r<4 or len(set(points))!=r:
        raise ValueError("At least four distinct rational centres required")
    q=(isqrt(1+8*len(coeffs))-3)//2
    if q<1 or comb(q+2,2)!=len(coeffs) or not any(coeffs[:q+1]):
        raise ValueError("Supply all coefficients from a nonzero top degree down to degree zero")
    x,y=symbols("x y")
    exps=[(i,j-i) for j in range(q,-1,-1) for i in range(j,-1,-1)]
    F=Poly(sum(c*x**a*y**b for c,(a,b) in zip(coeffs,exps)),x,y,domain="QQ")
    reduced=F.sqf_part()
    if F.total_degree()!=reduced.total_degree():
        print("Repeated factors removed before bounding the reduced equation.")
        q=reduced.total_degree()
        coeffs=[reduced.nth(i,j-i) for j in range(q,-1,-1) for i in range(j,-1,-1)]
    certify=plane_scope(points,reduced)
    k=next(j for j in range(q+1) if sum(c*j**(q-i) for i,c in enumerate(coeffs[:q+1])))
    n=q*(1<<r)
    C=2*((q+1)**2+1)
    H=ht(coeffs)+sum(ht([x,y,Rational(1)]) for x,y in points)+log_up(comb(q+2,2)*(q+1)**q)
    eta=n*(H+log_up(1+C*(r+1)*n*n))
    print(f"Degree {q} over {r} centres. Use x = t + ({k}) y.")
    if certify:
        print(f"Applies to every rational-distance point by {certify}.")
    else:
        print("Applies only on geometric components of genus >=2. Genus is an input here.")
    output(n,eta,H+log_up(C))


def chow(m,n,B):
    if m<2 or n<4 or B<1:
        raise ValueError("Require m>=2, D>=4 and B>=1")
    eta=log_up(B)+2*log_up(comb(n+m,m))+n*log_up(n*n+n+1)
    print("Assuming geometric integrality, genus >=2 and the supplied Chow data")
    output(n,eta,m,2*m)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    opt=p.add_mutually_exclusive_group(required=True)
    opt.add_argument("--line",nargs=3,type=Rational,metavar=("a","b","c"))
    opt.add_argument("--circle",nargs=3,type=Rational,metavar=("a","b","c"))
    opt.add_argument("--conic",nargs=6,type=Rational,metavar=("xx","xy","yy","x","y","constant"))
    opt.add_argument("--plane",nargs="+",type=Rational,metavar="coefficient",
                     help="All coefficients, descending total degree then descending x exponent")
    opt.add_argument("--chow",nargs=3,type=int,metavar=("ambient","degree_bound","coefficient_bound"))
    p.add_argument("--centre",nargs=2,type=Rational,action="append",
                   help="Repeat for all distinct rational centres. Defaults to the unit square.")
    # Some argparse versions otherwise take negative fractions for option names.
    args=p.parse_args([" "+v if fullmatch(r"-[0-9]+/[0-9]+",v) else v for v in argv[1:]])
    if args.conic:
        if args.centre:
            p.error("The general conic corollary is specific to the unit square")
        conic(args.conic)
    elif args.chow:
        if args.centre:
            p.error("No centres are needed for a Chow bound")
        chow(*args.chow)
    else:
        points=[tuple(map(Rational,z)) for z in (args.centre or [(0,0),(1,0),(0,1),(1,1)])]
        if args.plane:
            plane(points,args.plane)
        else:
            pencil(points,[Rational(int(bool(args.circle))),*(args.circle or args.line)])
