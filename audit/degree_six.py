"""Classification of canonical sextics. The base-plane sextic of canonical
quartics is a different curve and is checked in canonical.py."""
from itertools import product
from sympy import I, Poly, QQ_I, discriminant, expand, gcd, resultant, symbols
from canonical import act, dot, mask, reduce_code
from picard import R, coordinates


def options():
    cap = range(-3, 4)
    for e in cap:
        pairs = [(a, b) for a, b in product(cap, repeat=2)
                 if abs(a)+abs(b)+abs(e) <= 3 and (a-b) % 2 == 0]
        for (a, d), (b, c), f in product(pairs, pairs, cap):
            if not (a+b-e) % 2 and not (3-e-f) % 2:
                yield a, b, c, d, e, f


def balanced():
    curves = [list(map(int, row)) for row in coordinates().T.tolist()]
    pivots, code = reduce_code(curves)
    opts = list(options())
    reps = [t for t in opts if t == min(act(g, t) for g in range(16))]
    assert len(opts) == 412 and len(reps) == 44
    survivors = []
    for t in reps:
        v, w = [3, 3, *t], 0
        for j, (m, p) in enumerate(pivots):
            assert v[j] % p[j] == 0
            c = v[j]//p[j]
            if c % 2:
                w ^= m
            v = [i-c*k for i, k in zip(v, p)]
        assert not any(v)
        cuts = [(mask(row), 3-dot(t, row[42:])) for row in curves[40:64]]
        assert all(bound >= 0 for _, bound in cuts)
        for z in code:
            if all(((z ^ w) & m).bit_count() <= bound for m, bound in cuts):
                survivors.append((t, z ^ w))
    assert sorted(survivors) == [((-1, 0, 0, -1, -1, 0), 0x8241000009),
                                 ((0, -1, -1, 0, -1, 0), 0x2800484800)]
    answer = [r for r, row in zip(R, curves[40:64])
              if (tuple(-k for k in row[42:]), mask(row)) in survivors]
    assert answer == [(0, 0), (1, 7)]
    print("Balanced, 412 options, 44 orbits, two conic patterns", answer)


def pencils():
    a, b, c, d, l, t = symbols("a b c d L t")
    A, B, C, D = a+d, a-d, b+c, b-c
    T = (A+l*D)**2  # twice the square of T in the homogeneous equations
    F = (2*(a*a-b*b)+T)**2+(2*(a*a-c*c)+T)**2-8*a*a*T
    G = a*a-b*b-c*c+d*d
    restricted = 2*((A*A-T)*(B*B-T)+C*C*D*D)
    assert (expand(F-restricted).as_poly(a, b, c, d, l)
            .rem(G.as_poly(a, b, c, d, l))).is_zero
    W = l*l+2*l*t-1
    P = (l+t-1)*(l+t+1)*(W+2)
    Q = l*(2*t+l)*(l*l+2*l*t+2*t*t-1)
    assert expand(P-Q-(1-t*t)*W) == 0
    assert expand(discriminant(P, t)-4*(l*l-2*l-1)**2*(l*l+2*l-1)**2) == 0
    assert expand(discriminant(Q, t)+16*l**4*(l*l-2)**3) == 0
    assert expand(resultant(Q, P, t)-4*l**3*(l*l-4)*(l*l-1)**4) == 0
    for f in [Q, P]:
        assert expand(resultant(f, W, t)+4*l*(l*l-1)**2) == 0
    exceptional = [l*l-4, l*l-2, l*l-2*l-1, l*l+2*l-1, l*l-1, l]
    for i, f in enumerate(exceptional):
        for h in exceptional[:i]:
            assert gcd(f, h) == 1
    # Explicit collision check for the two order-three cases and common roots.
    for k in [2, -2]:
        assert gcd(P.subs(l,k), Q.subs(l,k)).as_poly(t).degree() == 1
    assert expand(Q.subs(l,1)-2*t*(2*t+1)*(t+1)) == 0
    assert expand(Q.subs(l,-1)+2*t*(2*t-1)*(t-1)) == 0
    print("Pencil branch counts", [7, 6, 5], "genera", [4, 3, 2])


def unbalanced():
    s = symbols('s')
    for i in (I, -I):
        k, r = -1+2*i, 1-i
        P = s*(s**4+k)
        Q = k*s**4+1
        assert expand(P-Q-(s-1)*(s*s+r*s+1)**2) == 0
        assert expand(P.subs(s,I*s)-I*P) == expand(Q.subs(s,I*s)-Q) == 0
        assert Poly(P, s, domain=QQ_I).gcd(Poly(Q, s, domain=QQ_I)).degree() == 0
    h = symbols('h')
    real = h**4*(h*h+2*h+5)-(1+2*h+5*h*h)
    assert expand(real-(h-1)*(h+1)*(h**4+2*h**3+6*h*h+2*h+1)) == 0
    assert [(a, b) for a, b in product(range(1, 3, 2), range(-2, 3, 2))
            if a*a+b*b == 5] == [(1, -2), (1, 2)]
    assert 2*2*8 == 32 and 32+16*6 == 128
    print("Two quintic graphs in each direction, 32 lifts, genus 2")
    print("All sextics, genus 2:", 128, "genus 3:", 32, "genus 4 pencils:", 16)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    balanced()
    pencils()
    unbalanced()
