"""Complete masks and elimination for integral (2,2) images of the square."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from sympy import (I, Matrix, Poly, QQ_I, S, expand, factor_list, groebner,
                   solve, symbols)
from curves import A, B, bracket
from conics import gcd_list, t
from orbits import orbit

J = range(5)
PAIRS = [(0, 0), (1, 1), (1, 2), (2, 2)]
SIZES = [(45, 8), (505, 54), (480, 33), (1070, 106)]


def active(s):
    return [i for i in J if i not in s]


def supports(a, b):
    """Separate the possible double entry, then choose diagonal and other edges."""
    for x in combinations(J, a):
        for y in combinations(J, b):
            rows, cols = active(x), active(y)
            target = 16-2*(a+b)
            for d in (None, *product(rows, cols)):
                r = [i for i in rows if d is None or i != d[0]]
                c = [i for i in cols if d is None or i != d[1]]
                seen = [] if d is None else [d, d]
                cost = 0 if d is None else 2+2*(d[0] == d[1])
                cap = 2*min(len(r), len(c))
                both = sorted(set(r) & set(c))
                for f in range(max(0, target-cost-cap), len(both)+1):
                    for fixed in combinations(both, f):
                        pool = [(i, j) for i in r for j in c if i != j]
                        for o in range(max(0, target-cost-2*f), cap-f+1):
                            for extra in combinations(pool, o):
                                h = seen+[(i, i) for i in fixed]+list(extra)
                                if max(Counter(i for i, j in h).values()) > 2:
                                    continue
                                if max(Counter(j for i, j in h).values()) > 2:
                                    continue
                                yield x, y, tuple(sorted(h))


def masks(a, b):
    raw = list(supports(a, b))
    if a != b:
        raw.extend(supports(b, a))
    unseen = set(raw)
    assert len(unseen) == len(raw)
    out = []
    while unseen:
        m = min(unseen, key=lambda e: (len(e[0]), e))
        batch = orbit(m, False)
        assert batch <= unseen
        unseen -= batch
        out.append((*m, len(batch)))
    assert (len(raw), len(out)) == SIZES[PAIRS.index((a, b))]
    return out


def dup(h):
    return next((p for p in h if h.count(p) == 2), None)


def mono(p, derivative=False):
    u, v = p
    if derivative:
        return [2*u, 1, 0] if v else [0, 1, 0]
    return [u*u, u*v, v*v]


def hitrow(i, j, direction=0):
    return [S(x)*y for x in mono(A[i], direction == 1)
            for y in mono(B[j], direction == 2)]


def tang(v, i, swap):
    r = mono((B if swap else A)[i])
    a, b, c = [sum(r[j]*v[3*l+j if swap else 3*j+l] for j in range(3))
               for l in range(3)]
    return expand(b*b-4*a*c)


def reason(v):
    """Reducible if the binary quartic is a square, genus one if squarefree."""
    u = symbols('u')
    p, q, r = [sum(v[3*j+i]*u**(2-j) for j in range(3)) for i in range(3)]
    D = expand(q*q-4*p*r)
    a, b, c, d, e = (D.coeff(u, j) for j in (4, 3, 2, 1, 0))
    i = 12*a*e-3*b*d+c*c
    j = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    if expand(4*i**3-j**2):
        return 'squarefree'
    assert D == 0 or all(k % 2 == 0 for _, k in factor_list(D, u, extension=I)[1])
    return 'square'


def first(a, b):
    tally = Counter()
    for x, y, h, n in masks(a, b):
        rows = [hitrow(i, j) for i, j in sorted(set(h))]
        d = dup(h)
        if d:
            rows.extend((hitrow(*d, 1), hitrow(*d, 2)))
        v = Matrix(rows).nullspace()
        assert len(v) <= 2

        def eqs(p):
            return [tang(p, i, False) for i in x]+[tang(p, j, True) for j in y]

        if not v:
            verdict = 'rank'
        elif len(v) == 1:
            verdict = 'tangency' if any(eqs(v[0])) else reason(v[0])
        else:
            assert any(eqs(v[1]))
            g = gcd_list(eqs(v[0]+t*v[1]))
            verdict = 'pencil'
            if g.degree():
                roots = solve(g.as_expr(), t)
                assert len(roots) == g.sqf_part().degree()
                categories = {reason(v[0]+z*v[1]) for z in roots}
                assert len(categories) == 1
                verdict = 'pencil '+categories.pop()
        tally[verdict] += n
    expected = {(0, 0): {'rank': 44, 'square': 1},
                (1, 1): {'rank': 252, 'tangency': 232, 'pencil': 12, 'square': 6,
                         'pencil square': 1, 'pencil squarefree': 2},
                (1, 2): {'pencil': 480}}
    assert tally == expected[a, b]
    print('linear tests', a, b, sorted(tally.items()))


def normalized(P, x, i):
    a, b = x
    return {j: expand(bracket(P[j], P[a])*bracket(P[i], P[b]) /
                      (S(bracket(P[j], P[b]))*bracket(P[i], P[a]))) for j in active(x)}


def relation(u, v, r):
    return (v*(r*u+1)-(u+r))**2-4*r*u*(v-1)**2


def doubled(x, y, h):
    i, j = dup(h)
    X, Y = normalized(A, x, i), normalized(B, y, j)
    g = gcd_list(relation(X[k], Y[l], t) for k, l in h if (k, l) != (i, j))
    assert not g.is_zero
    g = g.sqf_part()
    g = g.exquo(g.gcd(Poly(t*(t-1), t, domain=QQ_I)))
    if g.degree():
        assert x == y and i == j and set(h) == {(k, k) for k in active(x)}
        # Test every grid cell after saturation, including non-hits.
        for k, l in product(active(x), repeat=2):
            q = Poly(relation(X[k], Y[l], t), t, domain=QQ_I)
            assert g.gcd(q).degree() == (g.degree() if k == l else 0)
        u, v, s, k = symbols('u v s k')
        assert expand(relation(s*s, (s+k)**2/(1+k*s)**2, k*k).cancel()) == 0
        # The discriminant as a binary quadratic in v has two simple zeros.
        D = Poly(relation(u, v, t), v).discriminant()
        assert expand(D-16*t*u*(t-1)**2*(u-1)**2) == 0
    return g.monic().as_expr()


def triple(h):
    for i, j in h:
        for v, k in h:
            if v != i or k == j:
                continue
            for l, w in h:
                if w == j and l != i:
                    return i, j, k, l
    raise AssertionError('no L triple')


def simple(x, y, h):
    i, j, k, l = triple(h)
    X, Y = normalized(A, x, i), normalized(B, y, j)
    q, r = symbols('q r')
    F = Matrix([[1, 1, 1, 1], [-r, -1, r, 1], [-q, q, -1, 1]])
    a, b, c, d = [expand((-1)**m*F[:, [z for z in range(4) if z != m]].det())
                  for m in range(4)]
    red = groebner([q*q-X[l], r*r-Y[k]], q, r, domain=QQ_I)
    terms = []
    for p, w in h:
        if (p, w) in ((i, j), (i, k), (l, j)):
            continue
        u, v = X[p], Y[w]
        eq = ((a*a*u+c*c)*v-b*b*u-d*d)**2-4*u*(a*c*v-b*d)**2
        terms.append(red.reduce(expand(eq))[1])
    G = groebner([*red, *terms], q, r, domain=QQ_I)
    assert G.contains(S.One)


def last():
    tally = Counter()
    good = []
    for x, y, h, n in masks(2, 2):
        if dup(h):
            g = doubled(x, y, h)
            if g != 1:
                good.append((x, dup(h)[0], n, g))
                tally['surviving masks'] += n
            else:
                tally['double'] += n
        else:
            simple(x, y, h)
            tally['simple'] += n
    assert good == [((0, 1), 4, 4, t**2+4*t-4), ((0, 3), 4, 2, t-S.Half),
                    ((0, 4), 3, 4, t**2+4*t-4)]
    assert tally == {'simple': 320, 'double': 740, 'surviving masks': 10}
    print('normalized tests', sorted(tally.items()))
    print('surviving orbits', good)


def quartics():
    x, y, z, s, u, v = symbols('x y z s u v')
    H = t*t*(z-1)**2-2*t*((z+1)*s-4*z)+s*s-4*z
    assert expand(H.subs({s: u+v, z: u*v})-relation(u, v, t)) == 0
    X, Y = (x+I*y)/(1+I), (x-I*y)/(1-I)
    assert expand(X+Y-x-y) == expand(X*Y-(x**2+y**2)/2) == 0
    F = 4*(z-1)**2+s**2-4*z
    G = 2*(z-1)**2+(z+1)*s-4*z
    assert expand(H-(F-2*t*G)-(t*t+4*t-4)*(z-1)**2) == 0
    assert expand((z+1)**2*F-((z+1)*s-(2*(z-1)**2-4*z))*G
                  -4*(z-2)*(z-1)**2*(2*z-1)) == 0
    print('8 quartics, 32 more genus-one components, 106+32 =', 106+32)


def lean():
    lines = ['import D19.Higher', '', '/-! Generated by audit/biquadratic.py. -/',
             'namespace D19.Biquadratic', 'open Conics (Mask)', '']
    for a, b in PAIRS:
        rows = masks(a, b)
        lines.append(f'def masks{a}{b} : List (Mask × ℕ) := [')
        for i, (x, y, h, n) in enumerate(rows):
            lines.append(f'  (({list(x)}, {list(y)}, {list(h)}), {n})' +
                         (',' if i+1 < len(rows) else ']'))
        lines.append('')
    lines.append('end D19.Biquadratic')
    return '\n'.join(lines)+'\n'


if __name__ == '__main__':
    import sys
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    dest = Path(__file__).resolve().parents[1]/'D19'/'BiMasks.lean'
    if sys.argv[1:] == ['--write']:
        dest.write_text(lean(), encoding='utf8', newline='\n')
    assert lean() == dest.read_text(encoding='utf8')
    for pair in PAIRS[:-1]:
        first(*pair)
    last()
    quartics()
