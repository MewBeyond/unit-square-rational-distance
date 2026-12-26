"""Degree-two base curves. All ranks and gcds use Q(i), with no floating point."""
from collections import Counter
from itertools import combinations, product
from sympy import I, S, QQ_I, Matrix, Poly, conjugate, expand, symbols, sqrt
from curves import A, B

T = range(4)
t = symbols('t')
U = [S(A[i][0]) for i in T]
V = [conjugate(x) for x in U]


def subsets(s, start):
    for size in range(start,len(s)+1):
        yield from combinations(s,size)


def poly(f):
    return Poly(expand(f),t,domain=QQ_I)


def gcd_list(fs):
    g=poly(0)
    for f in fs:
        g=g.gcd(poly(f))
    return g


def pencil(rows, quadrics, degeneracy):
    """Intersect homogeneous quadrics with the kernel, excluding degeneracy."""
    v=Matrix(rows).nullspace()
    assert len(v)<=2
    if not v:
        return 'empty'
    # The point at infinity of a projective line is tested separately.
    if len(v)==2:
        assert any(expand(y)!=0 for y in quadrics(v[1]))
    w=v[0] if len(v)==1 else v[0]+t*v[1]
    g=gcd_list(quadrics(w))
    if g.is_zero:
        assert expand(degeneracy(w))==0
        return 'degenerate'
    assert g.degree()==0
    return 'no common root'


def graph_cases():
    """Any degree-two map between rulings, including non-polynomial maps."""
    tally=Counter()
    for n in (1,2):
        for tang in combinations(range(5),n):
            choices=[j for j in range(5) if j not in tang]
            for m in (4,5):
                for src in combinations(range(5),m):
                    for dst in product(choices,repeat=m):
                        f=sum(x==y for x,y in zip(src,dst))
                        if f+m<11-2*n or any(dst.count(y)>2 for y in choices):
                            continue
                        rows=[]
                        for i,j in zip(src,dst):
                            x,w=A[i]
                            y,z=B[j]
                            rows.append([z*x*x,z*x*w,z*w*w,-y*x*x,-y*x*w,-y*w*w])

                        def discriminants(v):
                            a,b,c,d,e,h=v
                            for j in tang:
                                y,z=B[j]
                                yield (b*z-e*y)**2-4*(a*z-d*y)*(c*z-h*y)

                        def resultant(v):
                            a,b,c,d,e,h=v
                            return (a*h-c*d)**2-(a*e-b*d)*(b*h-c*e)

                        tally[n,m,pencil(rows,discriminants,resultant)]+=1
    assert sum(tally.values())==320 and tally[1,5,'degenerate']==4
    print('degree-two graphs',sorted(tally.items()))


def ordinary_masks(a,b):
    """All sets of simple-simple grid hits consistent with the branch ceiling."""
    for ca in combinations(T,a):
        for cb in combinations(T,b):
            active=[(i,j) for i,j in product(T,repeat=2) if i not in ca and j not in cb]
            for h in subsets(active,2):
                if 2*(8-a-b)-sum(1+(i==j) for i,j in h)>4:
                    continue
                if any(sum(i==k for i,j in h)>2 or sum(j==k for i,j in h)>2 for k in T):
                    continue
                yield ca,cb,h


def ordinary_cases():
    for a,b in ((0,0),(1,1),(1,2),(2,1)):
        tally=Counter()
        for ca,cb,h in ordinary_masks(a,b):
            rows=[]
            for i,j in h:
                u,v=U[i],V[j]
                rows.append([u*u,u*v,v*v,u,v,S.One])
            if any(expand(Matrix([r[3:] for r in triple]).det())==0
                   for triple in combinations(rows,3)):
                tally['collinear']+=1
                continue

            def discriminants(v):
                A0,B0,C0,D,E,F=v
                for i in ca:
                    u=U[i]
                    yield (B0*u+E)**2-4*C0*(A0*u*u+D*u+F)
                for j in cb:
                    w=V[j]
                    yield (B0*w+D)**2-4*A0*(C0*w*w+E*w+F)

            def determinant(v):
                A0,B0,C0,D,E,F=v
                return 4*A0*C0*F+B0*D*E-A0*E**2-C0*D**2-B0**2*F

            tally[pencil(rows,discriminants,determinant)]+=1
        assert sum(tally.values())=={(0,0):9,(1,1):92,(1,2):48,(2,1):48}[a,b]
        if a+b:
            assert not tally['degenerate']
        print('ordinary masks',a,b,sorted(tally.items()))


def dual_cases():
    # Four tangent lines fix all entries of the dual except one.
    found=set()
    tally=Counter()
    for ca,cb,h in ordinary_masks(2,2):
        a,b=[U[i] for i in ca]
        c,d=[V[i] for i in cb]
        p,q=(a+b)/2,(c+d)/2
        M=Matrix([[a*b,t,p],[t,c*d,q],[p,q,1]])

        def hit(i,j):
            u,v=U[i],V[j]
            return (u-a)*(u-b)*(v-c)*(v-d)-(t-u*q-v*p+u*v)**2

        g=gcd_list(hit(i,j) for i,j in h)
        if g.degree()==0:
            tally['incompatible']+=1
            continue
        assert ca==cb and all(i==j for i,j in h) and len(h)==2
        assert g.degree()==2
        g=g.sqf_part()
        det=poly(M.det())
        valid=g.exquo(g.gcd(det))
        roots=[r for r in (-1,S.One,-1+sqrt(2),-1-sqrt(2),sqrt(2),-sqrt(2))
               if expand(valid.as_expr().subs(t,r))==0]
        assert len(roots)==valid.degree()
        for r in roots:
            # Independently reconstruct the primal quadratic and all active hits.
            mat=M.subs(t,r).adjugate()
            def passes(i,j):
                w=Matrix([U[i],V[j],1])
                return expand((w.T*mat*w)[0])==0
            assert tuple((i,j) for i,j in product(T,repeat=2) if passes(i,j))==h
            found.add((ca,r))
        tally['surviving masks']+=1
    assert len(found)==10
    print('dual masks',sorted(tally.items()))
    for ca,r in sorted(found,key=str):
        print('tangent labels',ca,'dual entry',r)
    print('extra components of genus one',len(found)*4)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    graph_cases()
    ordinary_cases()
    dual_cases()
