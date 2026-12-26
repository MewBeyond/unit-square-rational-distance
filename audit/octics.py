"""Rational canonical degree eight. Check all parity words, the three
nets of quadrics, and the branch discriminants including infinity.
All reductions are in characteristic zero or a specified prime field."""
from pathlib import Path
from sympy import (Poly, S, discriminant, expand, resultant, sqrt,
                   symbols, Matrix)
from canonical import dot, act, mask, reduce_code
from picard import E, V, representative, coordinates

G=range(16)
I=[(0,0),(-2,0),(0,-2),(-2,2),(-2,-2)]
NETS=[0x3cc30ff000,0x3c3c0f0f00,0x003c5a5a66]
PERM=[[E.index((j,representative(w^g,V[j]))) for j,w in E] for g in G]


def shift(q,g):
    return sum(1<<i for i,k in enumerate(PERM[g]) if q>>k&1)


def swap(q,m):
    # Reflect the square to move the exceptional finite label to the origin.
    w=0
    for i,(j,g) in enumerate(E):
        if q>>i&1:
            k=j^m if j<4 else j
            s=sum(1<<(l^m) for l in range(4) if g>>l&1)
            w|=1<<E.index((k,representative(s,V[k])))
    return w


def parity():
    rows=[list(map(int,v)) for v in coordinates().T.tolist()]
    piv,code=reduce_code(rows)
    plans=set()
    for x,y in I:
        t=[0,0,0,0,x,y]
        tail=[4,4,*t]
        w=0
        for j,(m,p) in enumerate(piv):
            assert tail[j]%p[j]==0
            c=tail[j]//p[j]
            if c%2:
                w^=m
            tail=[a-c*b for a,b in zip(tail,p)]
        assert not any(tail)
        gl=[w^z for z in code if all(((w^z)^shift(w^z,V[3-j]))&(255<<(8*j))==0
                                     for j in range(4))]
        cuts=[(mask(r),4-dot(t,r[42:])) for r in rows[40:64]]
        assert min(b for _,b in cuts)>=0
        first=[q for q in gl if all((m&q).bit_count()<=b for m,b in cuts)]
        last=[]
        for q in first:
            failed=[j for j,v in enumerate(V)
                    if (q&shift(q,v)).bit_count()+dot(t,act(v,t))>2*((q>>(8*j))&255).bit_count()]
            if len(failed)>1:
                continue
            last.append(q)
            assert (x,y)==(0,0)
            if q==0:
                assert not failed
                continue
            j,=failed
            assert shift(q,V[j])==q and q.bit_count()==16
            q=swap(q,j) if j<4 else q
            rep=min(shift(q,g) for g in G)
            assert rep in (NETS[:2] if j<4 else NETS[2:])
            plans.add(rep)
        assert len(gl)==128
        assert (len(first),len(last))=={(0,0):(79,37),(0,-2):(16,0)}.get((x,y),(0,0))
        print("Last two characters",x,y,"word counts",len(gl),len(first),len(last))
    assert plans==set(NETS)


a,b,c,d,T,z,u,r=symbols("a b c d T z u r")
F3=2*T**4-2*T**2*(b**2+c**2)+b**4+c**4-2*d**2*(b**2+c**2)+2*d**4
F=(a**2-b**2+T**2)**2+(a**2-c**2+T**2)**2-4*a**2*T**2
Q=a**2+d**2-b**2-c**2
facets=[
    (d*(b+c)-T*(b-c),2*T*d-b*b+c*c,T*T-b*c-d*d),
    ((T-d)*(b+c),2*T*d-(b+c)**2,T*T-b*b-b*c-c*c+d*d),
    (2*a*d+2*b*c+b*b+c*c,(a+d)*(b+c),2*T*T-b*b-c*c),
]


def node(i):
    j,g=E[i]
    if j<4:
        return [0 if k==j else (-1 if g>>k&1 else 1)*(sqrt(2) if j+k==3 else S.One)
                for k in range(4)]+[1]
    return [(-1 if g>>k&1 else 1) for k in range(4)]+[0]


def sections():
    assert expand(F.subs(a*a,b*b+c*c-d*d)-F3)==0
    for h,(X,Y,Z) in zip(NETS,facets):
        for i in range(40):
            pt=dict(zip((a,b,c,d,T),node(i)))
            assert all(expand(p.subs(pt))==0 for p in (F,Q))
            if h>>i&1:
                assert all(expand(p.subs(pt))==0 for p in (X,Y,Z))
    X,Y,Z=facets[0]
    assert expand(-2*X**2+Y**2+2*Z**2-F3)==0
    X,Y,Z=facets[1]
    assert expand(2*X**2-Y**2+2*Z**2-F3)==0
    X,Y,Z=facets[2]
    assert Poly(X**2-2*Y**2-Z**2+2*F,a,b,c,d,T).rem(Poly(Q,a,b,c,d,T)).is_zero
    A=(a+d)
    C=b+c
    t=2*r
    # t=2*r, with r=(X-Z)/(2Y) on the third net.
    U=A*A+C*C-(r+1/(2*r))*A*C
    assert expand(A**2+C**2-X-b*b-c*c-Q)==0
    assert expand(Z-2*T*T+b*b+c*c)==0
    assert expand(U+(1/t-r)*A*C-(A*A+C*C-2*r*A*C))==0
    ps=[z*z+1-2*r*z,z*z+2-2*(r+1/t)*z,2*z*z+1-2*(r+1/t)*z]
    assert expand(resultant(ps[0],ps[1],z)+(r-1)*(r+1)/r**2)==0
    assert expand(resultant(ps[0],ps[2],z)+(r-1)*(r+1)/r**2)==0
    assert expand(resultant(ps[1],ps[2],z)+(r-1)*(r+1)*(2*r-1)*(2*r+1)/r**2)==0
    assert expand(ps[1]-ps[2])==1-z*z
    for R in ps[1:]:
        assert expand(discriminant(R,z)-(2*r*r-1)**2/r**2)==0


def branch():
    P={b:1-z*z,c:2*z,d:1+z*z}
    X,Y,Z=facets[0]
    L=(1+2*u*u)*Y-4*u*X
    M=(1+2*u*u)*Z-(1-2*u*u)*X
    A,B,C=facets[1]
    L2=2*(1+u*u)*A-(1-2*u-u*u)*B
    M2=2*(1+u*u)*C-(1+2*u-u*u)*B
    residues=[]
    for p,f,g in [(13,L,M),(3,L2,M2)]:
        w=resultant(f.subs(P),g.subs(P),T)
        assert Poly(w,u).degree()==6
        assert Poly(w,z).degree()==8
        at_inf=expand(w).coeff(u,6)
        assert expand(resultant(expand(f).coeff(u,2).subs(P),
                                expand(g).coeff(u,2).subs(P),T)-at_inf)==0
        # Homogeneous discriminant of a binary octic, hence degree 84
        # in the two parameter coordinates.
        disc=discriminant(w,z)
        assert Poly(disc,u).degree()==84
        assert all(int(disc.subs(u,t))%p for t in range(p))
        assert int(discriminant(at_inf,z))%p
        for term,_ in Poly(disc,u).factor_list()[1]:
            residues.append((p,list(map(int,term.all_coeffs()))))
        print("Octic branch discriminant units at every projective residue modulo",p)
    roots=[]
    for j in [1,u]:
        h=2*T+(1+u)*b+(1-u)*c+2*j*d
        w=resultant(h,F3,T).subs(P)
        assert Poly(w,z).degree()==8
        disc=Poly(discriminant(w,z),u)
        for f,k in disc.factor_list()[1]:
            if f.degree()==1:
                roots.append(-f.TC()/f.LC())
            else:
                p=next(p for p in [3,11] if f.LC()%p and all(f.eval(i)%p for i in range(p)))
                residues.append((p,list(map(int,f.all_coeffs()))))
        for t in (1,-1):
            assert all(k%2==0 for _,k in Poly(resultant(h.subs(u,t),F3,T),b,c,d).factor_list()[1])
        if j==u:
            assert sorted((v.degree(),k) for v,k in Poly(w.subs(u,0),z).factor_list()[1])==[(2,2),(4,1)]
    assert sorted(roots)==[-1,-1,0,1,1]
    h=2*b*b+4*b+3
    assert discriminant(h,b)!=0
    f=F3.subs({c:b+2,d:1},simultaneous=True)
    assert expand(2*Poly(f,b).rem(Poly(h,b)).as_expr()-(4*T**4-4*T*T-7))==0
    assert discriminant(4*T**4-4*T*T-7,T)!=0
    infinity=Matrix([node(i)[:4] for i in range(32,40) if E[i][1].bit_count()%2==0])
    assert abs(infinity.det())==16
    print("Hyperplane pencils and their exceptional parameters checked")
    return sorted({(p,tuple(row)) for p,row in residues})


def lean_rows(data):
    return ",\n".join(f"  ({p},["+",".join(map(str,v))+"])" for p,v in data)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    parity()
    sections()
    data=branch()
    dest=Path(__file__).resolve().parents[1]/"D19"/"OcticAlgebra.lean"
    assert lean_rows(data) in dest.read_text(encoding="utf8")
    print(len(data),"nonlinear factor witnesses match the Lean source")
