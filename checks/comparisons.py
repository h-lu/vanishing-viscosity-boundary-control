"""Targeted checks for the scope statements. Only the first uses real balls."""
from math import asin, exp, log1p, pi, sin, sqrt

from flint import arb, ctx
from scipy.integrate import quad
from scipy.special import airy, airye


def spectrum():
    # Unit interval. a=0, c=-1 and h=1/100. Shift c up by 2.
    ctx.prec = 160
    h = arb(1)/100
    e = (arb.pi()*h)**2-h
    assert e < 0 < e+2*h
    print("Arb, a=0, c=-1, h=1/100, L=1, E1 before/after shift by 2")
    print(e.str(12), (e+2*h).str(12))


def wall():
    # q=x, x=-1, H(r)=0 and eps H'(r)=-1. Strip the prefactor in (6.4).
    # Using scaled Airy functions at R=r/eps^(2/3) avoids large exponentials.
    print("Floating Airy test at zeros of the leading sine, absolute bracket error")
    print("n      r=1/4          r=.3 eps^(2/3)    r=eps^(2/3)")
    def discrepancy(eps, r):
        x = -1/eps**(2/3)
        R = r/eps**(2/3)
        ax, _, bx, _ = airy(x)
        ar, _, br, _ = airye(R)
        exact = pi*r**.25*eps**(-1/3)*(br*ax-ar*exp(-4*R**1.5/3)*bx)
        return abs(exact-sin(2/(3*eps)+pi/4))

    for n in (16, 64, 256, 1024):
        eps = 2/(3*pi*(n-.25))
        errors = [discrepancy(eps, r) for r in (.25, .3*eps**(2/3), eps**(2/3))]
        print(f"{n:<6}", *(f"{x:.10e}" for x in errors))
        if n == 1024:
            assert errors[0] < .001
            for err, c in zip(errors[1:], (.3, 1.)):
                limit = sqrt(pi)*c**.25*airy(c)[0]*exp(-2*c**1.5/3)
                assert limit > .1 and abs(err-limit) < .0002
    print("The last two choices violate the separation hypothesis of Lemma 6.2.")
    print("For A.2 with kappa=-1 the limiting roots for 1/2<=u<=3 are in")
    print(f"[{sqrt(.5):.10f},{sqrt(3):.10f}], away from 0 and I=[2,3].")


def interaction():
    # V=1+(x-1/3)^2, E=1+1/16. Use r=1/sqrt(t) in LL (1.8).
    E = 1+1/16
    lengths = (1/3, 2/3)
    def integrate(f, a, b):
        return quad(f, a, b, epsabs=1.e-12, epsrel=1.e-12, limit=200)[0]

    def spectral(r):
        z = sqrt(1-r*r)/r
        dphi = .5*sum(asin(min(1., length/z)) for length in lengths)
        y = E*r*r
        ratio = log1p(2*min(1., y)/abs(1-y))
        return 2*dphi*ratio/(pi*r**3)

    cuts = sorted([0, 1/sqrt(E), 1]+[1/sqrt(1+l*l) for l in lengths])
    interaction = sum(integrate(spectral, a, b) for a,b in zip(cuts, cuts[1:]))
    d0, dL = [integrate(lambda x: sqrt(x*x-1/16), .25, l) for l in lengths]
    P, A = [sum(integrate(lambda x: sqrt(1+x*x+s), 0., l)
                for l in lengths) for s in [0, E]]
    G = P+A-2*dL
    earlier = 2*d0 + interaction
    combined = P+d0-dL + interaction
    print("Floating direct quadratures, V=1+(x-1/3)^2, E=17/16, W=0, a<0")
    print(f"LL (1.8) B=0 {interaction:.12f}, A-d0-dL {A-d0-dL:.12f}")
    print(f"2d0+T_E0 {earlier:.12f}, P+d0-dL+T_E0 {combined:.12f}, G {G:.12f}")
    assert abs(interaction-(A-d0-dL)) < 1.e-10
    assert abs(combined-G) < 1.e-10
    assert combined > earlier and abs(combined-earlier-(P-d0-dL)) < 1.e-10


if __name__ == "__main__":
    spectrum()
    wall()
    interaction()
    print("PASS")
