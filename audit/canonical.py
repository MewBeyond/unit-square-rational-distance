"""Low-genus curves of canonical degree four. All arithmetic is exact."""
from itertools import product
from sympy import expand, prod, symbols
from picard import CHARS, R, coordinates, sign, rank_mod_two


def mask(row):
    return sum((x % 2) << j for j, x in enumerate(row[:40]))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def act(g, t):
    return tuple(x*sign(y, g) for x, (y, _) in zip(t, CHARS))


def separate():
    """Test the implications of the character bounds, without using the code."""
    options = []
    for a, b, c, d, e, f in product(range(-2, 3), repeat=6):
        if any(x % 2 for x in (a-d, b-c, a+b-e, e+f)):
            continue
        if abs(a)+abs(d)+abs(e)>2 or abs(b)+abs(c)+abs(e)>2:
            continue
        t = a, b, c, d, e, f
        if any(dot(t, act(g, t)) > 4 for g in range(1, 16)):
            continue
        # 2*t_j^2 <= |t|^2 by intersection with the inertia translate.
        if 2*max(a*a, b*b, c*c, d*d, e*e+f*f) > dot(t, t):
            continue
        if not any(t):  # the five lower bounds 4 would sum to more than 16
            continue
        options.append(min(act(g, t) for g in range(16)))
    ans = [(-1, -1, -1, -1, 0, u) for u in (-2, 0, 2)]
    assert sorted(set(options)) == ans and len(options) == 48
    print("Character options", len(options), "orbits", len(ans))
    return ans


def reduce_code(rows):
    cur = rows[40:]
    pivots = []
    for j in range(40, 48):
        p = min((v for v in cur if v[j]), key=lambda v: abs(v[j]))
        cur.remove(p)
        assert all(t[j] % p[j] == 0 for t in cur)
        pivots.append((mask(p), p[40:]))
        cur = [[a-t[j]//p[j]*b for a, b in zip(t, p)] for t in cur]
    code = {0}
    for row in cur:
        code |= {w ^ mask(row) for w in code}
    assert len(code) == 512
    return pivots, code


def quartics():
    curves = [list(map(int, row)) for row in coordinates().T.tolist()]
    # Galois congruence at the origin.
    assert all((c[41]+c[43]+sum(c[j] for j in (0, 1, 4, 5))) % 2 == 0 for c in curves)
    pivots, code = reduce_code(curves)
    survivors = []
    for t in separate():
        tail, w = [2, 2, *t], 0
        for j, (x, p) in enumerate(pivots):
            assert tail[j] % p[j] == 0
            k = tail[j]//p[j]
            if k % 2:
                w ^= x
            tail = [a-k*b for a, b in zip(tail, p)]
        assert not any(tail)
        forbidden = 0
        for (k, g), v in zip(R, curves[40:64]):
            if k < 2 and dot(t, v[42:]) == 2:
                forbidden |= mask(v)
        assert rank_mod_two(z & forbidden for z in code) == 9
        candidates = [z ^ w for z in code if not (z ^ w) & forbidden]
        survivors.append(candidates)
        print("Last coefficient", t[-1], "allowed incidence parities",
              [hex(x) for x in candidates])
    assert survivors == [[], [0x28484860], []]
    assert [i for i in range(40) if (0x28484860 >> i) & 1] == [5,6,11,14,19,22,27,29]


def identities():
    u, r, v, w = symbols('u r v w')
    a, b, c, d = u*v+r*w, u*v-r*w, u*w+r*v, u*w-r*v
    T2 = 2*u**2*(v+w)**2
    assert expand(a**2-b**2-c**2+d**2) == 0
    assert expand((a+b+c+d)**2-2*T2) == 0
    f = (a*a-b*b+T2)**2+(a*a-c*c+T2)**2-4*a*a*T2
    assert expand(f-(r*r*(v-w)**2-u*u*(v+w)**2)*(
        r*r*(v+w)**2-u*u*(5*v*v+14*v*w+5*w*w))) == 0
    x, y, z = symbols('x y z')
    X, Y = 4*x-2, 4*y-2
    U = X*X+Y*Y
    sextic = 2*(X*X-Y*Y)**2-(24-U)*(8-U)**2
    test = sextic.subs({x:(r*(r*r-5)+2)/4, y:(z*(z*z-5)+2)/4})
    assert expand(test).as_poly(r, z).rem((r*r+z*z-6).as_poly(r, z)).is_zero
    a, b, c, d = symbols('a b c d')
    roots = (x*x+y*y, (x-1)**2+y*y, x*x+(y-1)**2, (x-1)**2+(y-1)**2)
    norm = prod((a+i*b+j*c+k*d)**2-2 for i, j, k in product((1,-1), repeat=3))
    expression = 0
    for powers, coeff in norm.as_poly(a, b, c, d).terms():
        assert all(p % 2 == 0 for p in powers)
        expression += coeff*prod(t**(p//2) for t, p in zip(roots, powers))
    assert expand(expression-8*(x-y)**2*(x+y-1)**2*sextic) == 0
    print("Hyperplane section, plane sextic and signed norm verified")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    quartics()
    identities()
