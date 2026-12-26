"""Both slots paired on a plane quintic. Work in centred coordinates."""
from itertools import product
from flint import fmpz_mpoly_ctx
from sympy import I, Poly, discriminant, expand, symbols

from quintic_grid import primitive, singular

x,y,a,b,u,v,z=symbols("x y a b u v z")


def check_grid():
    marks=[s+I*t for s,t in product([-1,1],repeat=2)]
    grid=[(s,t) for s,t in product(marks,repeat=2) if s+t!=0]
    assert len(grid)==12
    for s,t in grid:
        X,Y=(s+t)/2,(s-t)/(2*I)
        assert expand(Y*(X**2-Y**2))==0
    S,T=x+I*y,x-I*y
    assert expand(S**4-T**4-8*I*x*y*(x**2-y**2))==0
    assert expand((S**4+T**4)/2-(x**4-6*x*x*y*y+y**4))==0
    # Opposite pairing in the coordinates with unit fourth roots.
    roots=[1,-1,I,-I]
    pairs=[(s,t) for s,t in product(roots,repeat=2) if s*t in (I,-I)]
    assert len(pairs)==8
    for s,t in pairs:
        assert expand(s+t-s*t*(1/s+1/t))==0


def quintic(first):
    h=x**4-6*x*x*y*y+y**4+4
    line=a*(x-1)+b*(y-1)
    U,V=(x*x-y*y,y) if first else (y*(x-y),x+y)
    assert expand(U*V-y*(x*x-y*y))==0
    return expand(2*x*(U*U-V*V*line*line)-h*line)


def projection(first):
    f=quintic(first)
    assert not expand(f.subs(b,-a).subs(x,y))
    g=expand(f.subs({x:1+z*u,y:1+z*v})/z**2)
    c,d=(2,1) if first else (1,2)
    assert expand(g.coeff(z,0)/2 - (c*c*(u-v)**2-d*d*(a*u+b*v)**2
                                  +4*(a*u+b*v)*(u+v)))==0
    if first:
        assert Poly(f.subs({a:2,b:0}),x,y).total_degree()==4
    for pt,count in ([((1,1),10)] if first else [((1,1),10),((0,1),6)]):
        h=Poly(discriminant(g.subs({a:pt[0],b:pt[1],v:1}),z),u)
        assert h and (14-h.degree())%2+sum(F.degree()*(m%2) for F,m in h.sqf_list()[1])==count
    return g


def computation(first):
    ctx=fmpz_mpoly_ctx.get(("z","u","v","x","y"))
    G=ctx.from_dict({k:int(w) for k,w in Poly(projection(first),z,u,v,a,b,domain="ZZ").terms()})
    H=G.discriminant("z")
    _,U,V,A,B=ctx.gens()
    C=U*U+V*V
    L=A*U+B*V
    p=A+B
    q=(A-2)**2+B**2 if first else A**2+(B-1)**2
    r=(A-1)**2+(B-1)**2
    h=A*B if first else 5*A**2+4*A*B+B**2
    T=primitive(H/(C*L))
    assert primitive(T*C*L)==primitive(H)
    assert all(k[1]+k[2]==11 for k,_ in T.terms())
    assert T.degrees()[1]==11
    t=T.subs({"v":1})
    assert primitive(t.resultant(C.subs({"v":1}),"u"))==primitive(q**3*r**3)
    assert primitive(t.resultant(L.subs({"v":1}),"u"))==primitive(p**9*h)
    D=t.discriminant("u")
    fac=D.factor()[1]
    M=next(F for F,j in fac if F.total_degree()==16 and j==1)
    N=next(F for F,j in fac if F.total_degree()==16 and j==3)
    assert primitive(D)==primitive(p**12*q**6*M*N**3)
    assert singular(M)=={(0,0)} and singular(N)==set()
    if first:
        for name in ("x","y"):
            assert M.subs({name:0}).gcd(N.subs({name:0})).is_constant()
    print("Fixed quadratic factor",1 if first else 2,
          "degree 11, two degree-16 factors and rational singularities verified.")


if __name__=="__main__":
    check_grid()
    computation(True)
    computation(False)
