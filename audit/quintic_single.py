"""The two singleton slots on a plane quintic.

Construct necessary polynomial equations for a binary form to be
linear times a square. Restrict the two-direction model to its conics
and test the actual degree-seven coefficient matrices over Q.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import gcd, lcm

from flint import fmpz_mat, fmpz_mpoly_ctx
from sympy import I, Matrix, Poly, div, expand, linear_eq_to_matrix, symbols

P,Q,T=symbols("P Q T")
bottom=(-I,1-I)
choices=((),(1,),(-1,),(1,-1))


@lru_cache(None)
def quintic_relations():
    A,B,C,U,V=symbols("A B C U V")
    values=Poly((A+B*T+C*T**2)**2*(U+V*T),T).all_coeffs()[::-1]
    terms=[Poly(p,A,B,C,U,V).terms() for p in values]

    @lru_cache(None)
    def value(c):
        if not c:
            return {(0,0,0,0,0):1}
        out=Counter()
        for left,a in terms[c[0]]:
            for right,b in value(c[1:]).items():
                out[tuple(i+j for i,j in zip(left,right))]+=int(a)*b
        return out

    relations=[]
    rank=0
    for w in range(26):
        # Weight is the sum of indices in ascending coefficient order.
        cols=[c for c in combinations_with_replacement(range(6),5) if sum(c)==w]
        expr=[value(c) for c in cols]
        rows=sorted(set().union(*expr))
        M=fmpz_mat([[d.get(r,0) for d in expr] for r in rows])
        N,n=M.nullspace()
        assert (M*N).is_zero()
        rank+=M.rank()
        for j in range(n):
            g=gcd(*(int(N[k,j]) for k in range(len(cols))))
            relations.append({c:int(N[k,j])//g for k,c in enumerate(cols) if N[k,j]})
    assert len(relations)==10 and rank==242
    return relations


def relations(d):
    if d==5:
        return quintic_relations()
    if d==3:
        return [{(0,1,2,3):18,(0,2,2,2):-4,(1,1,2,2):1,
                 (1,1,1,3):-4,(0,0,3,3):-27}]
    assert d==1
    return []


@lru_cache(None)
def source(e):
    variables=[]
    F=0
    for a,b in product(range(3),range(e+1)):
        if (a,b)>(2-a,e-b):
            continue
        x,y=symbols(f"x{a}{b} y{a}{b}",real=True)
        variables.append(x)
        if (a,b)==(2-a,e-b):
            F+=x*P**a*Q**b
        else:
            F+=(x+I*y)*P**a*Q**b+(x-I*y)*P**(2-a)*Q**(e-b)
            variables.append(y)
    return F,variables


def corners(k):
    return {1:[(1,1,1)],2:[(1,1,1),(1,-1,1),(-1,1,1)],
            3:[(1,1,2),(-1,-1,1)]}[k]


def system(k,L,M):
    F,variables=source(1 if k==1 else 2)
    equations=[]
    for a,b,m in corners(k):
        for i in range(m):
            for j in range(m-i):
                equations.append(F.diff(P,i).diff(Q,j).subs({P:a,Q:b}))
    for w in L:
        r=expand(F.subs(P,w*I))
        equations.extend(Poly(div(r,Q**2+I,Q)[1],Q).all_coeffs())
    for w in M:
        r=expand(F.subs(Q,w*I))
        equations.extend(Poly(div(r,P**2-I,P)[1],P).all_coeffs())
    rows=[g for h in equations for g in expand(h).as_real_imag() if g]
    A,_=linear_eq_to_matrix(rows,variables)
    ker=A.nullspace()
    if not ker:
        return None,()
    X=symbols("X:"+str(len(ker)),real=True)
    sub=dict(zip(variables,Matrix.hstack(*ker)*Matrix(X)))
    return expand(F.xreplace(sub)),X


def fibre(k,z,L,F):
    e=1 if k==1 else 2
    D=z+(1-z)*T**2
    W=z+(1-z)*T
    p=expand(D-2*W)
    q=expand(D-2*T*W)
    assert not expand(z*p**2+(1-z)*q**2-D**2)
    base=1
    for a,b,m in corners(k):
        if a==b==1:
            base*=W**m
        if a==-1:
            base*=((2*T+b-1)/2)**m
        # The corner (1,-1) is T=infinity in these affine coordinates.
    for w in L:
        base*=(p if z==-I else q)-w*I*D
    h=expand(sum(c*p**i*q**j*D**(e+2-i-j) for (i,j),c in Poly(F,P,Q).terms()))
    B,remainder=div(h,expand(base),T)
    assert not expand(remainder) and Poly(B,T).degree()<=5-2*len(L)
    return expand(B)


def equations(k,L,M,F,X):
    ctx=fmpz_mpoly_ctx.get(tuple(map(str,X)))

    def cast(h):
        return ctx.from_dict({j:int(c) for j,c in Poly(h,*X,domain="ZZ").terms()})

    out=[]
    for z,J in zip(bottom,[L,M]):
        B=fibre(k,z,J,F)
        d=5-2*len(J)
        coeff=[B.coeff(T,i).as_real_imag() for i in range(d+1)]
        den=lcm(*(int(w.q) for pair in coeff for c in pair for w in Poly(c,*X).coeffs()))
        A=[tuple(cast(c*den) for c in pair) for pair in coeff]

        @lru_cache(None)
        def value(j):
            if not j:
                return ctx.constant(1),ctx.constant(0)
            a,b=A[j[0]]
            c,h=value(j[1:])
            return a*c-b*h,a*h+b*c

        for relation in relations(d):
            for part in range(2):
                p=sum(a*value(j)[part] for j,a in relation.items())
                if p:
                    out.append(p.primitive()[1])
    return out


def monomials(n,d):
    for c in combinations_with_replacement(range(n),d):
        yield tuple(c.count(k) for k in range(n))


def test(k,L,M,F,X):
    n=len(X)
    idx={h:i for i,h in enumerate(monomials(n,7))}
    rows=[]
    for p in equations(k,L,M,F,X):
        terms={tuple(map(int,j)):int(c) for j,c in p.terms()}
        for m in monomials(n,7-int(p.total_degree())):
            row=[0]*len(idx)
            for a,c in terms.items():
                row[idx[tuple(i+j for i,j in zip(m,a))]]=c
            rows.append(row)
    rank=fmpz_mat(rows).rank()
    if k==1 and not L and not M:
        assert (len(rows),len(idx),rank)==(600,330,291)
        extra=expand(F.subs({P:1,Q:-1})/I*F.subs({P:-1,Q:1})**6)
        assert extra
        row=[0]*len(idx)
        for j,c in Poly(extra,*X,domain="ZZ").terms():
            row[idx[j]]=int(c)
        assert fmpz_mat(rows+[row]).rank()==rank
    else:
        assert rank==len(idx)
    return rank


def check():
    counts=Counter()
    for k in (1,2,3):
        for L,M in product([()] if k==1 else choices[1:],choices):
            F,X=system(k,L,M)
            if F is None:
                continue
            if any(not expand(F.subs({P:a,Q:b})) for a,b in product((1,-1),repeat=2)
                   if (a,b) not in [(i,j) for i,j,_ in corners(k)]):
                continue
            counts[k,test(k,L,M,F,X)]+=1
    assert counts=={(1,291):1,(1,36):2,(2,120):2,(2,8):4,(3,36):2,(3,1):5}
    print("Ten independent quintic equations. Sixteen degree-seven systems checked.")
    print("The 600 by 330 matrix and its augmentation both have rational rank 291.")


if __name__=="__main__":
    check()
