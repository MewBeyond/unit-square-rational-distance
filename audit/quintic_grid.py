"""Plane quintics of projection degree four, with four sheets.

Recover every sign kernel and use integral discriminants in the
projection from the unique doubled imaginary label. No sampling.
"""
from fractions import Fraction as Rat
from itertools import product

from flint import fmpz_mpoly_ctx, fmpz_poly
from sympy import (I, Matrix, Poly, S, conjugate, discriminant, expand,
                   linear_eq_to_matrix, symbols)

s,t,z,u,v=symbols("s t z u v")
real=(1,-1)
imag=(I,-I)
variables=symbols("V:14",real=True)
L,P,N,Q,W,R,Z=(variables[i]+I*variables[i+1] for i in range(0,14,2))
p={1:P,-1:N}
q={I:Q,-I:W}
r={I:R,-I:Z}


def row(a,y):
    if a in real:
        return L*y+p[a]
    return L*y*y+q[a]*y+r[a]


def matrix(signs):
    eq=[row(I,-I),P+N-Q-W]
    for (a,h),w in zip(product(imag,real),signs):
        eq.append(row(a,h)-w*(1+h*a)*(conjugate(L)*a+conjugate(p[h])))
    for a,w in zip(imag,signs[4:6]):
        eq.append(row(a,-a)-w*I*conjugate(row(a,-a)))
    eq.append(row(I,I)-signs[6]*conjugate(row(-I,-I)))
    return linear_eq_to_matrix([h for F in eq for h in expand(F).as_real_imag()],variables)[0]


def interpolation():
    def basis(a):
        return sum(a**(4-j)*s**j for j in range(4))/4
    F=sum(basis(a)*a*row(a,t)**2*(t*t-1 if a in real else 1) for a in real+imag)
    return expand(F+(s**4-1)*conjugate(L)**2*t)


def binary(F):
    # The third variable is the distance from (i,-i) along (u+iv,u-iv).
    G=expand(16*F.subs({s:I+z*(u+I*v),t:-I+z*(u-I*v)})/z**2)
    assert not G.has(I) and G.is_polynomial() and Poly(G,z).degree()==3
    return G


def odd_count(F):
    H=Poly(discriminant(binary(F).subs(v,1),z),u)
    assert H and H.degree()<=14
    return (14-H.degree())%2+sum(h.degree()*(j%2) for h,j in H.sqf_list()[1])


def enumerate_forms():
    seen=set()
    large={}
    small=0
    F=interpolation()
    for signs in product([1,-1],repeat=7):
        M=matrix(signs).rref()[0]
        if tuple(M) in seen:
            continue
        seen.add(tuple(M))
        ker=M.nullspace()
        if not ker or not any(a[0] or a[1] for a in ker):
            continue
        X=symbols("X:"+str(len(ker)),real=True)
        sub=dict(zip(variables,Matrix.hstack(*ker)*Matrix(X)))
        if not expand(row(-I,I).xreplace(sub)):
            continue
        f=expand(F.xreplace(sub))
        assert not f.coeff(s,3).coeff(t,3)
        assert f==expand(conjugate(f.xreplace({s:conjugate(t),t:conjugate(s)})))
        if any(not expand(f.subs(t,a)) for a in [s,-s,I*s,-I*s,1/s]):
            continue
        if len(X)==1:
            assert odd_count(f.subs(X[0],1))==10
            small+=1
            continue
        assert len(X)==3
        a=expand(row(-I,I).xreplace(sub))
        assert a and not expand(a.subs(X[2],X[0]))
        name="".join("+" if e==1 else "-" for e in signs)
        large[name]=expand(f.subs(X[2],X[0]-1))
    assert small==8 and len(large)==4
    x,y=symbols("X:2",real=True)
    f=large["++--+-+"]
    assert large["++--+--"]==expand(f.xreplace({x:1-y,y:1-x,s:-t,t:-s}))
    assert large["--+++++"]==-expand(f.xreplace({y:-y,s:-t,t:-s}))
    assert large["--++++-"]==-expand(f.xreplace({x:1+y,y:1-x}))
    assert not expand(f.subs(y,x+S(1)/2).subs(t,s))
    print("128 signs. Eight isolated systems of branch count 10 and four equivalent nets.")
    return x,y,f


def rational_roots(F,variable):
    i=F.context().variable_to_index(variable)
    assert F and all(d==0 for j,d in enumerate(F.degrees()) if i!=j)
    p=fmpz_poly()
    for k,b in F.terms():
        p[int(k[i])]=b
    assert p
    return [Rat(-int(q[0]),int(q[1])) for q,_ in p.factor()[1] if q.degree()==1]


def singular(F):
    out=[]
    for a,b in [("x","y"),("y","x")]:
        R=F.resultant(F.derivative(a),a)
        T=F.resultant(F.derivative(b),a)
        out.append(rational_roots(R.gcd(T),b))

    def zero(G,x,y):
        return sum(int(w)*x**int(k[-2])*y**int(k[-1]) for k,w in G.terms())==0

    return {(x,y) for y,x in product(*out)
            if all(zero(G,x,y) for G in [F,F.derivative("x"),F.derivative("y")])}


def primitive(F):
    assert F
    p=F.primitive()[1]
    return p if p.leading_coefficient()>0 else -p


def check():
    a,b,f=enumerate_forms()
    ctx=fmpz_mpoly_ctx.get(("z","u","v","x","y"))
    G=ctx.from_dict({k:int(w) for k,w in Poly(binary(f),z,u,v,a,b,domain="ZZ").terms()})
    H=G.discriminant("z")
    _,U,V,x,y=ctx.gens()
    p=2*x-2*y+1
    q=8*x*x-4*x+1
    r=4*(x-y)**2+(4*x+1)**2
    w=4*(y-x-1)**2+(4*x-1)**2
    A=(2*x+2*y-2)*U+V
    B=(4*x-1)*U+V
    C=U**2+V**2
    T=primitive(H/(A*B*C))
    assert primitive(H)==primitive(T*A*B*C)
    assert all(k[1]+k[2]==10 for k,_ in T.terms())
    aff=T.subs({"v":1})

    def test(h,right):
        left=aff.resultant(h.subs({"v":1}),"u")
        assert primitive(left)==primitive(right)

    test(A,p**6*(4*(x+y-2)**2+1)*((2*x+2*y-3)**2-2)**3)
    test(B,p**6*q**4)
    test(C,p**2*q**4*w)
    delta=aff.discriminant("u")
    factors=delta.factor()[1]
    M=next(h for h,j in factors if h.total_degree()==14 and j==1)
    N=next(h for h,j in factors if h.total_degree()==11 and j==3)
    assert primitive(delta)==primitive(p**30*q**12*r**2*M*N**3)
    assert singular(M)=={(0,Rat(1,2)),(Rat(1,2),1),(Rat(1,4),Rat(5,4))}
    assert singular(N)==set()
    for i,j in [(-1,-1),(1,5)]:
        assert odd_count(f.subs({a:S(i)/4,b:S(j)/4}))==10
    print("Decic residual. Exact discriminant, three resultants and both rational singular loci checked.")


if __name__=="__main__":
    check()
