"""Local checks for the two-end classification and its height corollary."""
from sympy import I, Matrix, Rational, cancel, diff, expand, gcd, primerange, sqrt, symbols


def orbit():
    w=symbols("w")
    r,z=(w+6/w)/2,(w-6/w)/(2*I)
    assert cancel(r*r+z*z-6)==0
    X,Y=r*(r*r-5),z*(z*z-5)
    s=(-w+108/w**3)/(4*(1+I))
    t=(w**3/2-6/w)/(4*(1-I))
    assert cancel(s-(X+I*Y)/(2*(1+I)))==0
    assert cancel(t-(X-I*Y)/(2*(1-I)))==0
    P=w**8-56*w**4+1296
    assert cancel(64*w**4*(1-s*t)-P)==0
    assert gcd(P,diff(P,w))==1
    assert cancel(1024*w**12*(s**4-1)+(w**4+324)**2*P)==0
    assert cancel(16384*w**4*(t**4-1)+(w**4+4)**2*P)==0
    assert cancel(diff(s,w)**2*(t**4-1)/((s**4-1)*diff(t,w)**2)+w**4/36)==0
    assert cancel(s.subs(w,I*w)-I*s)==cancel(t.subs(w,I*w)+I*t)==0
    print("Sextic orbit. Two poles, eight simple matches, differential ratio -w^4/36.")


def triangle():
    a,b,c,d,x,y,z,h=symbols("a b c d x y z h")
    R=sqrt(2)
    even=lambda a,b,c,d: Matrix([[a,b],[2*c,d]])
    odd=lambda a,b,c,d: Matrix([[R*a,b/R],[R*c,R*d]])
    S=odd(0,-1,1,0)
    T=even(1,1,0,1)
    assert S*S==-Matrix.eye(2) and (S*T)**4==-Matrix.eye(2)
    for first in range(2):
        A=(even,odd)[first](a,b,c,d)
        g=Matrix([[x,h],[0,y]])
        assert cancel((g*A*g.inv())[1,0]-A[1,0]*y/x)==0
        for second in range(2):
            B=(even,odd)[second](x,y,z,h)
            P=(A*B).applyfunc(expand)
            i=first^second
            C=P*(R if i else 1)
            assert all(u.as_poly(a,b,c,d,x,y,z,h,domain="ZZ") is not None for u in C)
            assert (C[1,0]/2).as_poly(a,b,c,d,x,y,z,h,domain="ZZ") is not None
    for p in primerange(3,251):
        assert {(4*j)%p for j in range(p)}==set(range(p))
        roots=[j for j in range(p) if (2*j*j+1)%p==0]
        assert len(roots)<=2
        assert (2*(p+1)<=4*len(roots))==(p==3)
    print("Both matrix types, cusp scaling and sample finite projective actions checked.")


def log_degree():
    for e in (1,2,4):
        for s in range(3,12):
            if (2*s)%e==0:
                assert Rational(e,s-2)<=2
    for e in (1,2,4,8):
        for s in range(1,12):
            if (2*s)%e==0:
                assert Rational(e,s)<=2
    print("Small end counts agree with the logarithmic degree estimate.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    orbit()
    triangle()
    log_degree()
