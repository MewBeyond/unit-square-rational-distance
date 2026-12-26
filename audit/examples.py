"""Geometric test cases and symbolic height regressions."""
from pathlib import Path
from subprocess import run
from sys import executable
from sympy import Rational
from bounds import fibre, ht, log_up, has_square, plane_scope
from sympy import Poly, symbols

P=[(0,0),(1,0),(0,1),(1,1)]
cases=[
    ((0,1,0,-2),(17,1,4,8)),
    ((0,1,0,0),(1,4,2,4)),
    ((0,1,-1,0),(0,8,1,2)),
    ((0,1,0,-Rational(1,2)),(1,4,2,4)),
    ((0,1,3,0),(5,2,3,6)),
    ((1,-1,-1,0),(0,8,1,2)),
    ((1,0,0,-3),(9,2,3,8)),
    ((1,0,0,-1),(1,4,2,4)),
    ((1,-4,-4,7),(25,1,4,10)),
]


def check(command,needle):
    r=run([executable,str(Path(__file__).with_name("bounds.py")),*command.split()],
          capture_output=True,text=True,encoding="utf8",check=True)
    assert needle in r.stdout, r.stdout


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    for c,expected in cases:
        assert fibre(P,c)==expected
    for r in range(4,12):
        pts=[(i,0) for i in range(r)]
        assert fibre(pts,(0,1,0,1))==(1+2**(r-1)*(r-2),1,r,2*r)
        assert fibre(pts,(0,1,3,0))==(1+2**(r-2)*(r-3),2,r-1,2*r-2)
    assert ht([Rational(-3,17),Rational(6,17),Rational(0)])==1
    assert all(2**log_up(v)>=v>2**(log_up(v)-1) for v in range(1,10001))
    check("--line 1 0 -2","M = 240^2000000000 * 225 + 240^40000000000000000\nL = 1 * M + 4")
    check("--line 1 0 -1/2","No high-genus height bound applies.")
    check("--circle -1 -1 0","genus = 0")
    check("--conic 0 1 0 0 0 -1","x = t + (1) y")
    check("--plane 1 0 0 -4 0 4","Repeated factors removed")
    check("--plane 1 0 0 0 1 0 0 0 0 0 0 0 0 0 -1","Applies to every")
    check("--plane 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 -1","Applies to every")
    x,y=symbols("x y")
    assert has_square([(0,0),(3,4),(-4,3),(-1,7)])
    assert not has_square([(0,0),(1,1),(-1,1),(0,2)])
    F=lambda h:Poly(h,x,y,domain="QQ")
    assert not plane_scope(P,F(x**6+y+1))
    assert plane_scope(P,F((x*x+y*y)**3+y+1))
    assert plane_scope(P,F(x**6-1))
    assert not plane_scope([(j,0) for j in range(7)],F(y))
    assert plane_scope([(j,0) for j in range(7)],F(y-1))
    assert plane_scope([(j,j) for j in range(7)],F(y-x))
    check("--chow 4 8 100","L = 8 * M + 4")
    print("Pencil ranks, primitive heights and command examples checked.")
