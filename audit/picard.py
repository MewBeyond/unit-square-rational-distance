"""Geometric Picard rank, intersection form and integral index for the square."""
from collections import Counter
from itertools import product
from sympy import I, Matrix, Rational, S, ZZ, diag, expand, eye, prod, simplify, zeros
from sympy.matrices.normalforms import smith_normal_form
from curves import A, B, bracket

GROUP = range(16)
V = [1, 2, 4, 8, 15]
H = [6, 9, 15]
# Offsets of the chosen lifts at fixed grid marks.
OFFSETS = [{0: 0, 3: 0, 4: 8}, {1: 0, 2: 0, 4: 2}, {0: 2, 1: 0, 2: 8, 3: 0}]
MOVED = [2, 1]
CHARS = [(14, 0), (13, 1), (11, 1), (7, 0), (15, 0), (15, 2)]


def elliptic_quotients():
    for marks in (A, B):
        for j in range(5):
            a, b, c, d = [p for i, p in enumerate(marks) if i != j]
            x = simplify(bracket(d, a)*bracket(b, c)/(bracket(d, c)*bracket(b, a)))
            J = simplify(256*(x*x-x+1)**3/(x*x*(x-1)**2))
            assert J == (128 if j < 4 else 1728)
    assert Rational(1728*4*150**3, 4*150**3+27*2500**2) == 128
    for p, n in [(7, 12), (11, 10)]:
        assert (4*150**3+27*2500**2) % p
        assert n == 1+sum((y*y-x**3-150*x-2500) % p == 0
                          for x, y in product(range(p), repeat=2))
        tr = p+1-n
        assert tr % p
        print('j = 128, prime, count, trace, Frobenius discriminant', p, n, tr, tr*tr-4*p)
    assert 40+2+4+2 == 48 and 8+4*4+1+2 == 27


def representative(x, h):
    return min(x, x ^ h)


def cosets(h):
    return [x for x in GROUP if x == representative(x, h)]


E = [(j, g) for j in range(5) for g in cosets(V[j])]
R = [(k, g) for k in range(3) for g in cosets(H[k])]


def hit(exceptional, curve):
    j, s = exceptional
    k, g = curve
    return j in OFFSETS[k] and any(
        s == representative(g ^ u ^ OFFSETS[k][j], V[j]) for u in (0, H[k]))


def intersect(r, q):
    k, g = r
    l, h = q
    if k == l:
        if g == h:
            return -4
        return 2 if k != 2 and representative(g ^ h ^ MOVED[k], H[k]) == 0 else 0
    if k == 2 or l == 2:
        return 0
    return int(g ^ h in [0, H[0], H[1], H[0] ^ H[1]])


def sign(y, g):
    return (-1)**((y & g).bit_count())


def matrix():
    """E, two full fibres and the 24 rational graph lifts."""
    M = zeros(66)
    for i, x in enumerate(E):
        M[i, i] = -2
        for j, y in enumerate(R):
            M[i, 42+j] = M[42+j, i] = int(hit(x, y))
    M[40, 41] = M[41, 40] = 16
    for i, x in enumerate(R):
        M[40, i+42] = M[41, i+42] = M[i+42, 40] = M[i+42, 41] = 2
        for j, y in enumerate(R):
            M[i+42, j+42] = intersect(x, y)
    return M


def character(M, y, k):
    v = zeros(66, 1)
    for i, g in enumerate(R):
        if g[0] == k:
            v[42+i] = Rational(sign(y, g[1]), 8)
    for j in range(40):
        v[j] = M[j, :].dot(v)/2
    return v


def elementary(M):
    assert all(x.is_Integer for x in M)
    coeffs = [abs(t) for t in smith_normal_form(M, domain=ZZ).diagonal() if t]
    return len(coeffs), dict(Counter(coeffs)), prod(coeffs)


def side(g, h):
    """Signs on the bottom side, with a=x, b=x-1 before translation by h."""
    i, s = g
    s ^= h
    if i == 0:
        return int(s & 2 != 0)
    if i == 1:
        return int(s & 1 == 0)
    if i == 4:
        return int((s & 3) in [0, 3])
    return 0


def rank_mod_two(values):
    pivots = {}
    for row in values:
        while row:
            j = row.bit_length()
            if j in pivots:
                row ^= pivots[j]
            else:
                pivots[j] = row
                break
    return len(pivots)


def eliminations(D):
    """Reduce the eight fibre/character coordinates, then the 40 node parities."""
    rows = D[:, 40:].T.tolist()
    pivots = []
    for j in range(40, 48):
        p = min((v for v in rows if v[j]), key=lambda v: abs(v[j]))
        rows.remove(p)
        assert all(t[j] % p[j] == 0 for t in rows)
        pivots.append(p[j])
        rows = [[a-t[j]//p[j]*b for a, b in zip(t, p)] for t in rows]
    assert all(not any(r[40:]) for r in rows)
    vectors = [sum((int(x) % 2) << j for j, x in enumerate(t[:40])) for t in rows]
    rank = rank_mod_two(vectors)
    assert pivots == [1, -4, -1, -1, -2, -2, -2, -2] and rank == 9
    index = abs(prod(pivots))*2**(40-rank)
    print('Pivots', pivots, 'binary rank', rank, 'index in scaled coordinates', index)
    assert index == 2**37


def coordinates():
    M = matrix()
    basis = Matrix.hstack(eye(66)[:, :42], *(character(M, y, k) for y, k in CHARS))
    gram = basis.T*M*basis
    assert gram == diag(-2*eye(40), Matrix([[0, 16], [16, 0]]), -S.Half*eye(6))
    assert gram.det() == -2**42
    assert elementary(M) == (48, {1: 30, 2: 12, 4: 2, 8: 4}, 2**28)
    Z = eye(66)[:, :40].row_join(eye(66)[:, 42:])
    for j in range(5):
        for u in (40, 41):
            v = eye(66)[:, u]/2
            for i in range(8*j, 8*j+8):
                v[i] = -S.Half
            Z = Z.row_join(v)
    assert elementary(Z.T*M*Z) == (48, {1: 32, 2: 10, 4: 2, 8: 4}, 2**26)
    for h in range(4):
        v = Matrix([-S(side(g, h))/2 for g in E]+[S.One/4, S.One/4]+[0]*6)
        assert (v.T*gram*v)[0] == -4
        Z = Z.row_join(basis*v)
    scaled = diag(*([2]*40+[8]*2+[1]*6))
    D = scaled*gram.inv()*basis.T*M*Z
    assert D.shape == (48, 78) and all(x.is_Integer for x in D)
    assert D.T*scaled.inv()*gram*scaled.inv()*D == Z.T*M*Z
    assert elementary(D) == (48, {1: 17, 2: 26, 4: 4, 8: 1}, 2**37)
    assert elementary(Z.T*M*Z) == (48, {1: 34, 2: 8, 4: 2, 8: 4}, 2**24)
    for v in D.T.tolist():
        b, a, x, y, z, w, t, r = v[40:]
        assert (a-b) % 4 == 0
        assert all(u % 2 == 0 for u in (x-w, y-z, x+y-t, a-t-r))
    print('Rational basis determinant', gram.det())
    print('Lattice of 78 curves, rank, Smith factors and absolute discriminant',
          elementary(Z.T*M*Z))
    return D


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    elliptic_quotients()
    eliminations(coordinates())
