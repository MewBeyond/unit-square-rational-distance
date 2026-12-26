"""All low-genus inverse images of graphs of isomorphisms of the two rulings."""
from collections import Counter
from itertools import combinations, permutations
from sympy import I, Matrix, expand, symbols, factor

# The fifth label belongs to both lines at infinity.
A = ((0,1),(1,1),(I,1),(1+I,1),(1,0))
B = tuple((x.conjugate(),y) for x,y in A)
labels=range(5)
inertia=(1,2,4,8,15)


def bracket(p,q):
    return expand(p[0]*q[1]-p[1]*q[0])


def frame(p,q,r):
    """Projective matrix taking p,q,r to 0,1,infinity."""
    x,y=bracket(q,r),bracket(q,p)
    return Matrix([[p[1]*x,-p[0]*x],[r[1]*y,-r[0]*y]])


def graphs():
    maps={}
    for J in combinations(labels,3):
        s=frame(*(A[j] for j in J))
        for K in permutations(labels,3):
            t=frame(*(B[k] for k in K))
            M=(t.adjugate()*s).applyfunc(expand)
            assert expand(M.det())!=0
            image=[M*Matrix(u) for u in A]
            match=tuple(next((j for j,b in enumerate(B) if bracket(v,b)==0),-1)
                        for v in image)
            assert tuple(match[j] for j in J)==K
            # Three ordered hits determine the entire map.
            maps[match]=M
    return maps


def profile(match):
    vecs=[inertia[i]^(inertia[j] if j!=-1 else 0) for i,j in enumerate(match)]
    vecs += [inertia[j] for j in labels if j not in match]
    span={0}
    for v in vecs:
        span |= {w^v for w in span}
    n=len(span)
    m=5-match.count(-1)
    f=sum(i==j for i,j in enumerate(match))
    b=sum(z!=0 for z in vecs)
    assert b==10-m-f
    assert n*(b-4)%4==0
    return m,f,b,n.bit_length()-1,1+n*(b-4)//4,16//n


def equation(M):
    x,y=symbols('x y')
    v=M*Matrix([x+I*y,1])
    eq=expand(v[0]-(x-I*y)*v[1])
    c=next(a for a in (eq.coeff(x,2),eq.coeff(x),eq.coeff(y)) if a!=0)
    return factor(expand(eq/c))


def show():
    all_maps=graphs()
    print("Unique graphs with at least three matches:",len(all_maps))
    low={p:profile(p) for p in all_maps if profile(p)[4]<=1}
    assert sum((0,0,0,1,4,10)[5-p.count(-1)] for p in all_maps)==600
    tabs=Counter(low.values())
    for k in sorted(tabs):
        print("m f b rank genus components :",*k," graphs:",tabs[k])
    assert tabs == {(4,4,2,1,0,8):1,(5,3,2,1,0,8):2,(3,3,4,2,1,4):4,
                    (5,1,4,2,1,4):2,(4,2,4,2,1,4):4,(4,2,4,3,1,2):8}
    print("graph pattern (- means absent), genus, components, affine equation")
    for p in sorted(low):
        print(''.join('-' if j<0 else str(j) for j in p),*low[p][-2:],equation(all_maps[p]))
    for g in (0,1):
        n=sum(row[-1] for row in low.values() if row[-2]==g)
        print("graph components of genus",g,":",n)
    # Lifting a graph with zero hits, one fixed hit or two fixed hits.
    for p in [(-1,)*5,(0,-1,-1,-1,-1),(0,1,-1,-1,-1)]:
        print("profile",p,profile(p))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    show()
