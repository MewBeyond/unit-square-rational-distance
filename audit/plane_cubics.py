"""Arithmetic exclusions for all geometrically integral Q-plane cubics.

The formal proof includes the modulus-three descent for the ramification
obstruction. This check uses an independent exact factorization over Q(i).
"""
from itertools import combinations, combinations_with_replacement, product
from sympy import (I, Poly, QQ_I, S, discriminant, expand, factor, symbols)
from curves import A, B, frame

V = range(4)


def harmonic():
    M = frame(A[0], A[1], A[3])
    a, b = A[2]
    assert expand(M[0, 0]*a+M[0, 1]*b+M[1, 0]*a+M[1, 1]*b) == 0
    c, z = symbols('c z')
    top = z**2*((-c-2)*z+2*c+3)
    bot = c*z+1
    assert expand((top-bot).subs(z, 1)) == 0
    assert expand((top-bot).diff(z).subs(z, 1)) == 0
    p = c**4-6*c**3-36*c**2-54*c-27
    assert expand(discriminant(top+bot, z)-8*p) == 0
    assert Poly(p, c, domain=QQ_I).is_irreducible
    print("Ramification polynomial over Q(i)", p)


def value(i, j, k):
    return expand((A[i][0]-A[k][0])*(B[j][0]-B[k][0]))


def complex_cells():
    for i, j, k in product(V, repeat=3):
        if len({i, j, k}) != 3:
            continue
        z = value(i, j, k)
        assert expand(z*z.conjugate()) == 2 or z in (I, -I)


def line_conflict(e, f, d):
    cells = [e, e[::-1], f, f[::-1]]
    assert len(set(cells)) == 4
    for a, b in (e, f):
        def on_line(i, j):
            return value(i, j, a) == value(i, j, b)
        count = sum(on_line(*p) for p in cells)+sum(d[k] for k in V if on_line(k, k))
        if count > 3:
            return True
    return False


def slots():
    choices = [()]+[(i,) for i in V]+list(combinations(V, 2))
    count = [0]*6
    last = set()
    for e, f in combinations_with_replacement(choices, 2):
        for hits in product((1, 3), repeat=4):
            count[0] += 1
            occ = [(i in e)+(i in f) for i in V]
            d = [hits[i]-occ[i] for i in V]
            if any(z > 2 or z < 0 for z in d) or d.count(2) > 1:
                continue
            count[1] += 1
            if max(hits) == 1:
                continue
            count[2] += 1
            if any(d[i] == 1 and not occ[3-i] for i in V):
                continue
            count[3] += 1
            if any(len(edge) == 2 and not all(occ) for edge in [e, f]):
                continue
            count[4] += 1
            if len(e) == 2 or len(f) == 2:
                assert line_conflict(e, f, d)
                continue
            count[5] += 1
            i, j = d.index(2), d.index(0)
            assert d.count(1) == 2 and {e, f} == {(i,), (j,)}
            assert all(hits[k] == 1 for k in V if k != i)
            last.add((i, j))
    assert last == {(i, j) for i, j in product(V, repeat=2) if i != j and i+j != 3}
    assert count == [1056, 178, 146, 88, 20, 8]
    print('Cubic event counts', count)


def tangencies():
    x, y, a, b, c, d, e, h = symbols('x y a b c d e h', real=True)
    P = a*x**2+b*x*y+c*y**2+e*x**3+d*x*x*y-(a+e+b+d)*x*y*y-c*y**3
    delta = []
    for u in (0, 1):
        restriction = Poly(P.subs({x: u+h, y: 1+I*h}), h)
        assert restriction.nth(0) == 0
        top, mid, bot = [restriction.nth(k) for k in (3, 2, 1)]
        delta.append(expand(mid**2-4*top*bot).as_real_imag())
    (R, _), (T, U) = delta
    assert expand(-R-(T+U)/2-((a+d)**2-2*e**2)) == 0
    assert expand(P.subs({d: -a, e: 0})-(1-y)*(a*x*x+b*x*y+c*y*y)) == 0
    print('Tangency obstruction', factor(-R-(T+U)/2))
    print('Remaining form', factor(P.subs({d: -a, e: S.Zero})))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    harmonic()
    complex_cells()
    slots()
    tangencies()
