"""Saturation of the 78 divisor classes via the complement of the marked fibres
and four graphs. The first augmentation terms suffice for the rank test."""
from itertools import combinations
from sympy import I, Poly, QQ_I, cancel, symbols
from picard import rank_mod_two

S = [-1, -I, I, 1, 0, -2-I, -1-2*I]
V = [1, 4, 2, 8, 0, 0, 0, 0]  # t-punctures, with the conjugate labels
W = [1, 2, 4, 8, 0, 0, 0]     # s-loops


def linking():
    s = symbols('s')
    pts = [-1, -I, I, 1, s, -s, 1/s, I*s+I-1]
    table = set()
    for k, i in combinations(range(8), 2):
        num, den = cancel(pts[k]-pts[i]).as_numer_denom()
        for f in (num, den):
            p = Poly(f, s, domain=QQ_I)
            for j, a in enumerate(S):
                divisor = Poly(s-a, s, domain=QQ_I)
                while p.eval(a) == 0:
                    table.symmetric_difference_update({(j, k, i)})
                    p = p.exquo(divisor)
            assert p.degree() == 0
    return table


def minor(j, k, i):
    """Only differences between a fixed and a moving puncture enter."""
    if k > i:
        k, i = i, k
    if k >= 4 or i < 4:
        return False
    if i == 4:
        return j == k
    if i == 5:
        return j == 3-k
    if i == 6:
        return j == 4 or (j < 4 and k == [0, 2, 1, 3][j])
    return (j, k) in [(0, 0), (1, 2), (5, 1), (6, 3)]


def row(j, k):
    coeff = [0]*15
    coeff[8+j] ^= V[k]
    coeff[k] ^= W[j]
    for i in range(8):
        if minor(j, k, i):
            coeff[i] ^= V[k]
            coeff[k] ^= V[i]
    return coeff


def multiply(z, t):
    """Bit 16*i+m is the squarefree monomial with mask m in component i."""
    out = 0
    for i, c in enumerate(z):
        for bit in (1, 2, 4, 8):
            if bit & c and not bit & t:
                out |= 1 << (16*i+bit+t)
    return out


def check():
    tab = linking()
    for j in range(7):
        for k, i in combinations(range(8), 2):
            if V[k] or V[i]:
                assert minor(j, k, i) == ((j, k, i) in tab)
    rows = [row(j, k) for j in range(7) for k in range(8)]
    ranks = [rank_mod_two(multiply(v, t) for v in rows for t in range(16)
                          if t.bit_count() == d) for d in range(4)]
    assert ranks == [33, 85, 59, 15]
    boundary = 15*16-(16-1)-(40+10+24+4+3-48)
    assert sum(ranks) == boundary == 192
    print('Ranks in degrees 1 through 4', ranks, 'total', boundary)
    print('First homology free rank', 15*16-15-boundary, 'no 2-torsion')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    check()
