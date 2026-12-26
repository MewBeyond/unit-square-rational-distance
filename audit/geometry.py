"""Exact characteristic-zero checks. Run with Python 3.11+ and SymPy 1.14."""
from itertools import combinations, permutations, product
from math import comb
from sympy import (QQ, I, Matrix, symbols, expand, groebner, hessian,
                   sqrt, simplify, factor, Rational, series, prod, binomial)

x, y, a, b, c, d, t, h, r, m = symbols("x y a b c d t h r m")
D = (a, b, c, d)
P = ((0, 0), (1, 0), (0, 1), (1, 1))
raw = [z**2 - (x-j*t)**2 - (y-k*t)**2 for z,(j,k) in zip(D,P)]
A, B = a*a-b*b+t*t, a*a-c*c+t*t
G = a*a-b*b-c*c+d*d
F = A*A+B*B-4*t*t*a*a
can = [G, F]
assert expand(raw[0] - raw[1] - A + 2*x*t) == 0
assert expand(raw[0] - raw[2] - B + 2*y*t) == 0
assert expand(raw[0] - raw[1] - raw[2] + raw[3] - G) == 0
assert simplify(raw[0].subs({x:A/(2*t),y:B/(2*t)})*4*t*t+F)==0


def jac_ideal(fs, variables):
    # Take homogeneous Jacobian BEFORE imposing t = 0.
    M = Matrix(fs).jacobian(variables)
    return fs + [M[:,idx].det() for idx in combinations(range(len(variables)),len(fs))]


def chart(ideal, fixed, free):
    eqs = [expand(f.subs(fixed)) for f in ideal]
    if not free:
        assert any(v != 0 for v in eqs)
        return None
    return groebner(eqs, *free, order="grevlex", domain=QQ)


def length(gb):
    """Count standard monomials directly from the initial ideal."""
    assert gb.is_zero_dimensional
    lm = [f.LM(order=gb.order).exponents for f in gb.polys]
    box = [min(v[i] for v in lm if sum(v)==v[i] and v[i]>0)
           for i in range(len(gb.gens))]
    return sum(not any(all(k>=l for k,l in zip(u,v)) for v in lm)
               for u in product(*(range(n) for n in box)))


def cone_hessian(fs, variables, point, expected_rank):
    jac = Matrix(fs).jacobian(variables).subs(point)
    assert jac.rank() == expected_rank == len(fs)-1
    kernel = Matrix.hstack(*jac.nullspace())
    assert kernel.shape[1]==3
    rel, = jac.T.nullspace()
    eq = sum(c0*f for c0,f in zip(rel,fs))
    quad = kernel.T*hessian(eq,variables).subs(point)*kernel
    assert simplify(quad.det()) != 0


def aff_check():
    rawJ = jac_ideal(raw,(x,y,*D,t))
    canJ = jac_ideal(can,(*D,t))
    for name,fs,ideal,coords in (("raw",raw,rawJ,(x,y,*D)),("canon",can,canJ,D)):
        g = chart(ideal,{t:1},coords)
        if name=="raw":
            assert all(g.reduce(poly)[1]==0 for poly in (x*x-x,y*y-y))
        pts=set()
        for j,k in P:
            squares=[(j-v)**2+(k-w)**2 for v,w in P]
            for signs in product(*[{sqrt(z),-sqrt(z)} for z in squares]):
                pt = {x:j,y:k,t:1,**dict(zip(D,signs))}
                assert all(expand(f.subs(pt))==0 for f in fs)
                cone_hessian(fs,coords,pt,len(fs)-1)
                pts.add(tuple(pt[v] for v in coords))
        # Equality with the scheme length rules out every further geometric point.
        assert len(pts)==length(g)
        print(name,"affine: length =",length(g),"; ordinary nodes =",len(pts))
    return rawJ,canJ


def infinity(rawJ,canJ):
    # x = y = t = 0 cannot give a projective raw point.
    assert list(chart(rawJ,{t:0,x:0,y:1},D)) == [1]
    gr = chart(rawJ,{t:0,x:1},(y,*D))
    assert all(gr.reduce(z**3)[1]==0 for z in D)
    assert gr.reduce((1+y**2)**2)[1]==0
    bad=[]
    for e in (I,-I):
        pt={x:1,t:0,y:e,**dict.fromkeys(D,0)}
        assert all(f.subs(pt)==0 for f in rawJ)
        assert Matrix(raw).jacobian((y,*D,t)).subs(pt).rank()==2
        # y and t can be solved for; their deviations start in order two.
        assert Matrix(raw[:2]).jacobian((y,t)).subs(pt).det()!=0
        # Strict transform after eliminating these coordinates.
        # Blow up D = s * Z, y = e+s^2*Y, t=s^2*T.
        s,Y,T=symbols("s Y T")
        scaled={x:1,y:e+s**2*Y,t:s**2*T,**{z:s*z for z in D}}
        eq = [expand(f.subs(scaled)/s**2) for f in raw]
        assert all(f.is_polynomial() for f in eq)
        H = e*(a*a-b*b)-(a*a-c*c)
        elim={T:(a*a-b*b)/2, Y:a*a/(2*e)}
        assert [expand(f.subs(s,0).subs(elim)) for f in eq] == [0,0,H.expand(),(G+H).expand()]
        L = Matrix([[expand(f).coeff(z,2) for z in D] for f in (G,H)])
        assert all(L[:,j].det()!=0 for j in combinations(range(4),2))
        # Thus the two quadrics meet smoothly in P^3, giving a transverse blow-up.
        bad.append(e)
    print("raw infinity: support",bad,"; Jacobian slice length",length(gr),
          "; exceptional (2,2) curves of degree",2*2)
    gc=chart(canJ,{t:0,a:1},(b,c,d))
    assert set(gc)=={z*z-1 for z in (b,c,d)}
    for i in range(1,4):
        sub=chart(canJ,{t:0,**dict.fromkeys(D[:i],0),D[i]:1},D[i+1:])
        assert sub is None or list(sub)==[1]
    pts=[]
    for signs in product((-1,1),repeat=3):
        pt={t:0,a:1,**dict(zip((b,c,d),signs))}
        assert all(f.subs(pt)==0 for f in can)
        cone_hessian(can,(b,c,d,t),pt,1)
        pts.append(signs)
    assert len(pts)==length(gc)
    print("canon infinity: length =",length(gc),"; ordinary nodes =",len(pts))


def automorphisms():
    # Balanced form and translation of the vertex coordinate.
    q=a*a+d*d-b*b-c*c
    norm=a*a+d*d+b*b+c*c
    form=4*t**4-2*t*t*norm+(a*a-d*d)**2+(b*b-c*c)**2
    assert expand(2*F-form-q*(2*t*t+2*(a*a-d*d)+q))==0
    L=symbols("L")
    translated=expand(form.subs(t,t+L))
    assert translated.coeff(t,4)==4 and translated.coeff(t,3)==16*L
    assert translated.coeff(t,2)==24*L*L-2*norm
    # A row whose square is constant on the sign cube has no cross term.
    cube=list(product((1,-1),repeat=4))
    squares=[expand(sum(u*v for u,v in zip(D,h))**2) for h in cube]
    for i,j in combinations(range(4),2):
        assert expand(sum(h[i]*h[j]*s for s,h in zip(squares,cube))-32*D[i]*D[j])==0
    allowed=set()
    for x0 in permutations(D):
        for sign in cube:
            rows=tuple(k*v for k,v in zip(sign,x0))
            sub=dict(zip(D,rows))
            if expand(q.xreplace(sub)) not in (expand(q),-expand(q)):
                continue
            assert expand(form.xreplace(sub)-form)==0
            allowed.add(rows)
    # Generate the group starting only with the two isometries and one flip.
    gens=((c,a,d,b),(a,c,b,d),(-a,b,c,d))
    seen={D}
    work=[D]
    while work:
        s=work.pop()
        for g in gens:
            h=tuple(z.xreplace(dict(zip(D,g))) for z in s)
            if h not in seen:
                seen.add(h)
                work.append(h)
    assert seen==allowed and len(seen)==128
    print("Canonical automorphisms: 128 of 384 signed permutations. Generators verified.")


def classes():
    # Smooth CI Chern numbers. Only the nodal model keeps both on resolution.
    for deg in ((2,)*4,(2,4)):
        n=len(deg)+2
        ch=series((1+h)**(n+1)/prod(1+e*h for e in deg),h,0,3).removeO()
        print(deg,"smooth comparison:",ch,
              "K^2, e =",prod(deg)*ch.coeff(h)**2,prod(deg)*ch.coeff(h,2))
    # CI (2,...,2,4) in P^r, r-3 twos, r >= 4.
    c1=r+1-2*(r-3)-4
    c2=(r+1)*r/2-(r+1)*(2*(r-3)+4)+2*(r-3)*(r-2)+8*(r-3)+16
    n=2**(r-2)
    k=factor(2*c1**2)
    e=factor(2*c2)
    chi=factor((k+e)/12)
    nodes=2*(r+1)
    # Independent cell count on P^1 x P^1 and resolution per 2^(r-2).
    z=r+1
    e_open=4*(2-z)**2
    e_smooth_branches=2*2*z*(2-z)
    e_crossings=z*(z-1)+2*z*2
    assert expand(e-e_open-e_smooth_branches-e_crossings)==0
    assert expand(k-2*(r-3)**2)==0
    print("per 2^(r-2): K^2 =",k,"c2 =",e,"chi =",chi)
    print("Chern sign:",factor(k-e),"; BTVA sign:",factor(9*(k-e)+8*nodes))
    for f,start in ((k-e,9),(9*(k-e)+8*nodes,6)):
        assert all(f.subs(r,i)<=0 for i in range(4,start))
        assert all(expand(f.subs(r,r+start)).coeff(r,j)>0 for j in range(3))
    for i in range(4,11):
        kn,en,xn,ln=[int((n*f).subs(r,i)) for f in (k,e,chi,nodes)]
        pg=sum(comb(i,j)*((j-1)//2)**2 for j in range(1,i+1))
        # Hilbert series for canonical sections on the (2,...,2,4) model.
        hilb=series((1-h**4)*(1-h*h)**(i-3)/(1-h)**(i+1),h,0,i-2)
        assert xn==pg+1 and 12*xn==kn+en and hilb.coeff(h,i-3)==pg
        print(i,"nodes, K^2, c2, chi, pg, q:",ln,kn,en,xn,pg,0)
    # Symmetric differential lower bounds (smooth RR plus 40 local terms).
    rr=((2*m**3-m+1)*8+(-2*m**3-6*m**2-3*m+1)*64)/12
    p=(4*m**3+12*m**2)/27
    for j,tail in enumerate((9*m/27,(9*m+2)/27,(3*m-5)/27)):
        bd=expand(rr+40*(p+tail))
        assert all(expand(bd.subs(m,m+3)).coeff(m,i)<0 for i in range(4))
        print("BTVA (1.1), m mod 3 =",j,":",bd)
    # Upper envelope of (1.2), m>=2. Nonidentity traces have size <=4.
    ref=4*(m**3-m)/6 + m + Rational(90,16)*(m+1)
    lower=(11*m**3+33*m**2-9*m-35)/108
    assert all(expand((40*lower-ref).subs(m,m+2)).coeff(m,i)>0 for i in range(4))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    infinity(*aff_check())
    automorphisms()
    classes()
