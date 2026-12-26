"""Arithmetic exclusions for integral rational plane quartics.
The input is a putative smooth rational-distance point on the base and a
component of genus at most one. All eliminations have characteristic zero.
SymPy handles the coefficient comparisons. FLINT handles the large resultants.
"""
from functools import lru_cache
from pathlib import Path
from itertools import combinations
import flint
from sympy import (I, Poly, QQ, QQ_I, Rational, Symbol, cancel, discriminant, div,
                   expand, factor, factor_list, gcd_list, groebner, primerange,
                   resultant, solve, symbols)

s, t = symbols("s t")
p, q, x, y, k = symbols("p q x y k", real=True)
digits = {}
quarter = Rational(1, 4)


def real_pair(eq):
    return expand(eq).as_real_imag()


def no_extra_roots(poly, var, wanted):
    """Check all rational roots. For each factor left over, exhibit a
    prime of good leading coefficient with no root in the prime field.
    When a composite factor is used its factorization is also checked."""
    a = Poly(poly, var, domain=QQ).clear_denoms(convert=True)[1].primitive()[1]
    assert a and not a.is_zero
    roots, degrees = set(), []
    scalar, factors = a.factor_list()
    check = Poly(scalar, var)
    for f, exponent in factors:
        check *= f**exponent
        if f.degree() == 1:
            roots.add(-f.nth(0)/f.nth(1))
            continue
        degrees.append(f.degree())
        coeffs = [int(c) for c in f.all_coeffs()]
        for prime in primerange(2, 1000):
            reduced = [c % prime for c in coeffs]
            if not reduced[0]:
                continue
            if all(sum(c*pow(z, i, prime) for i, c in enumerate(reversed(reduced))) % prime
                   for z in range(prime)):
                digits[tuple(coeffs)] = prime
                break
        else:
            raise AssertionError(("No modular witness", f))
    assert check == a and roots == set(wanted), (roots, wanted)
    return sorted(degrees)


def four_squares():
    r = symbols("r")
    opposite = (r*(t**2-1)+t**2+1)**2+4*r
    adjacent = (r*(t-1)*(t-I)+(t+1)*(t+I))**2+4*r
    assert expand(discriminant(opposite,t)-4096*r**2*(r+1)**8) == 0
    assert expand(discriminant(adjacent,t)+1024*r**2*(r-1)**4*(r+1)**4) == 0
    assert expand(adjacent.subs(t,0)+(r-1)**2) == 0
    assert expand(opposite.subs(t,0)-(r+1)**2) == 0
    # Complementary pairs. A repeated root of the remaining derivative
    # quadratic forces A^2+8=0.
    A, d = symbols("A d")
    u = (t*t-1)*(t-A)**2+d
    assert expand(u.diff(t)-2*(t-A)*(2*t*t-A*t-1)) == 0
    assert Poly(A**2+8, A, domain=QQ_I).is_irreducible
    print("Square fibres and complementary pairs verified")


def degree_three():
    # Hermitian coefficients of a circular plane quartic F.
    var, F = [], -1
    for a in range(4):
        for b in range(a+1):
            if a+b > 4 or a == b == 0:
                continue
            c, e = (Symbol(f"{j}{a}{b}", real=True) for j in "ce")
            var.append(c)
            if a == b:
                F += c*s**a*t**a
            else:
                var.append(e)
                F += (c+I*e)*s**a*t**b+(c-I*e)*t**a*s**b
    origin = {s:-1, t:-1}
    linear = Poly(F.subs(t,-s)-s**4+1,s).all_coeffs()
    linear.extend(real_pair(F.subs(origin)))
    linear.extend(real_pair(F.diff(t).subs(origin)))
    solution = solve(linear,var,dict=True)[0]
    assert all(expand(e.subs(solution)) == 0 for e in linear)
    free = [v for v in var if v not in solution]
    assert [str(v) for v in free] == ['c21','c30','e30','c31','e31']
    F = expand(F.subs(solution))
    Q = cancel((F+1-s**4)/(s+t))
    assert Poly(Q,t).degree() == 2
    delta = discriminant(Q,t)
    eqs = [e for z in [1,I,-I] for e in real_pair(delta.subs(s,z))]
    basis = groebner(eqs,free,order='grevlex')
    assert basis.is_zero_dimensional
    a,b,c,d,e = free
    poly = 5*d**4+32*d**3+26*d**2+8*d+1
    assert all(basis.reduce(r)[1] == 0 for r in [
        poly, e, c, 2*a+5*d**3+30*d**2+7*d, 2*b+d**2+4*d+1])
    assert no_extra_roots(poly,d,[]) == [4]
    print("Projection degree three, quartic obstruction verified")


@lru_cache(None)
def hermitian(sign, b):
    z = p+I*q
    a = x+I*y
    u = (z*(t*t-1)+a*(t-1))**2
    v = (z*(t*t-1)+b*(t-1)+sign*(x-I*y)*(t+1))**2
    h = expand(((1+s)*u+(1-s)*v)/2)
    adj = lambda f: expand(f.subs(I,-I).xreplace({s:t,t:s}))
    F = expand(h+adj(h)-((1+t)*h.subs(t,1)+(1-t)*h.subs(t,-1))/2
               + k*(s*s-1)*(t*t-1))
    assert expand(F-adj(F)) == 0
    assert expand(F.subs(s,1)-u) == expand(F.subs(s,-1)-v) == 0
    assert Poly(F,s,t).total_degree() == 4
    m, n = [F.subs({s:z,t:-z}) for z in (I,-I)]
    check = {(1,0):-32*q*x, (-1,1):-8*y*(4*p+1), (1,1):-8*(4*q*x-y)}
    assert expand(m-n-check[(sign,b)]) == 0
    return expand(F.subs(k,solve((m+n)/2,k)[0]))


def system(sign, b, sub):
    F = expand(hermitian(sign,b).subs(sub))
    X = sorted(F.free_symbols-{s,t},key=str)
    eqs = []
    for z in (I,-I):
        h,remainder = div(F.subs(s,z),t+z,t)
        assert remainder == 0
        a,b0,c,d = [Poly(v,*X,domain=QQ_I) for v in Poly(h,t).all_coeffs()]
        delta = b0*b0*c*c-4*a*c*c*c-4*b0**3*d-27*a*a*d*d+18*a*b0*c*d
        eqs.extend(real_pair(delta.as_expr()))
    return F,X,eqs


def reducible(F):
    # Nonconstant factors in the plane variables survive unless the
    # specialized total degree drops, already excluded by the leading terms.
    factors = factor_list(F,extension=I)[1]
    assert sum(n for h,n in factors if h.has(s,t)) >= 2
    assert max(Poly(h,s,t).total_degree() for h,n in factors) < 4


def unit(eqs,X,common):
    normalized = [cancel(f/common) for f in eqs]
    assert all(Poly(f,*X,domain=QQ) is not None for f in normalized)
    assert list(groebner(normalized,X,order='grevlex')) == [1]


def two_double():
    # b=0, sign=+1 after simultaneously multiplying both square roots by i.
    # q*x=0. The off-diagonal value excludes x=y=0.
    _,X,E = system(1,0,{q:0,x:1})
    unit(E,X,p**2)
    F,X,E = system(1,0,{x:0,y:1})
    assert X == [p,q]
    reducible(F.subs(q,0))
    r = resultant(expand(E[0]/q**2),expand(E[1]/q**2),p)
    assert no_extra_roots(r,q,[0,-quarter]) == [2,3,4]
    g = gcd_list([v.subs(q,-quarter) for v in E])
    no_extra_roots(g,p,[0])
    reducible(F.subs({q:-quarter,p:0}))
    print("Two double vertices, second resultant factor degrees 2,3,4")


def primitive(f):
    return f if f.is_zero() else f//f.content()


def sqfree(f):
    g = f
    for j in range(3):
        g = g.gcd(f.derivative(j))
    return primitive(f//g)


def eliminants(E,X,even):
    """Compress the conjugation pairs. The third case has q != 0.
    Write Q=q^2 after removing one q from each odd polynomial."""
    ctx = flint.fmpz_mpoly_ctx.get(tuple(map(str,X)))
    data = []
    for v in E:
        w = Poly(v,*X,domain=QQ).clear_denoms(convert=True)[1]
        data.append(ctx.from_dict({a:int(b) for a,b in w.terms()}))
    a,b,c,d = data
    data = [a+c,a-c,b+d,b-d]
    if even:
        assert X == [p,q,x]
        for i,r in enumerate(data):
            assert all(j%2 == int(i in (1,2)) for _,j,_ in r.monoms())
        data = [primitive(ctx.from_dict({(a,b//2,c):int(v)
                    for (a,b,c),v in r.to_dict().items()})) for r in data]
    return data


def large_case(n):
    sign, sub, divisor, first, second, pairs, target, roots, degrees = [
        (-1, {y:0}, (4*p+1)**2, 1,2, [(2,3),(1,3)], p, [-quarter], [9,12]),
        (-1, {p:-quarter}, y**2, 2,1, [(0,1),(0,4)], q, [], [2]),
        ( 1, {y:4*q*x}, 1, 1,0, [(1,4),(3,4)], x, [-1,0,1], [2,38])
    ][n]
    F,X,E = system(sign,1,sub)
    for z in E:
        assert Poly(cancel(z/divisor),X,domain=QQ) is not None
    data = eliminants([cancel(z/divisor) for z in E],X,n==2)
    R = []
    for i,j in combinations(range(4),2):
        r = primitive(data[i].resultant(data[j],first))
        if not r.is_zero():
            R.append(r)
    assert len(R) == [5,6,6][n]
    common = R[0]
    for r in R[1:]:
        common = common.gcd(r)
    common_expr = sum(int(c)*p0**a*q0**b*x0**d for (a,b,d),c in common.to_dict().items()
                      for p0,q0,x0 in [X])
    assert expand(common_expr-[p**4,1,p*x*(x+1)][n]) == 0
    R = [sqfree(primitive(r//common)) for r in R]
    a,b = [primitive(R[i].resultant(R[j],second)) for i,j in pairs]
    assert not a.is_zero() and not b.is_zero()
    h = sqfree(a.gcd(b))
    remaining = 3-first-second
    assert X[remaining] == target
    assert h.degrees()[first] == h.degrees()[second] == 0
    poly = sum(int(c)*target**m[remaining] for m,c in h.to_dict().items())
    actual = no_extra_roots(poly,target,roots)
    assert actual == degrees, actual
    print("Case", n+1, "gcd of first resultants", factor(common_expr),
          "second degrees", a.total_degree(), b.total_degree(),
          "rational candidates", roots, "other factor degrees", actual)
    return F


def one_double():
    F = large_case(0)
    reducible(F.subs(p,-quarter))
    _,X,E = system(-1,1,{p:0,y:0})
    unit(E,X,q**2)
    large_case(1)
    F = large_case(2)
    # q=0 was omitted when passing to q^2.
    _,X,E = system(1,1,{q:0,y:0})
    g = groebner([cancel(v/p**2) for v in E],X,order='grevlex')
    assert g.is_zero_dimensional
    assert no_extra_roots(g.fglm('lex').polys[-1].as_expr(),x,[0,-1]) == [2,26]
    # Extra cases from the first common divisor and final univariate.
    _,X,E = system(1,1,{p:0,y:4*q*x})
    g = groebner([cancel(v/q**2) for v in E],X,order='grevlex')
    assert g.reduce(q)[1] == 0
    for a in [0,-1,1]:
        f,X,E = system(1,1,{x:a,y:4*q*a})
        div0 = {0:(4*p+1)**2,-1:(4*p-1)**2,1:1}[a]
        norm = [cancel(v/div0) for v in E]
        if a!=1:
            reducible(f.subs(p,-quarter if a==0 else quarter))
        g = groebner(norm,X,order='grevlex')
        assert g.is_zero_dimensional
        no_extra_roots(g.fglm('lex').polys[-1].as_expr(),q,[0])
        no_extra_roots(gcd_list([v.subs(q,0) for v in norm]),p,[0])
    print("All specializations of the resultants checked")


def lean_rows():
    lines = []
    for coeffs, modulus in digits.items():
        block = [", ".join(map(str, coeffs[j:j+5])) for j in range(0,len(coeffs),5)]
        lines.append("  ("+str(modulus)+", ["+",\n       ".join(block)+"])")
    return "def witnesses : List Witness := [\n"+",\n".join(lines)+"]"


def check():
    four_squares()
    degree_three()
    two_double()
    one_double()
    source = Path(__file__).resolve().parent.parent/"D19"/"QuarticWitnesses.lean"
    assert lean_rows() in source.read_text(encoding="utf-8-sig")
    print("Modular witnesses by degree and prime", sorted((len(h)-1,j) for h,j in digits.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    check()
