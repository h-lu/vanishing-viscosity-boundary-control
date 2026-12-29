"""G1-R1. Check the cutoff quantifier on V(x)=1+x, 0<=x<=1, W=0.

Part 1 uses Arb. Part 2 is a floating-point diagnostic comparing three
coefficient measures and their budget predictions. Only a fixed cutoff is
admissible in Theorem 6.7. No evaluation of the PDE cost is used here.
"""
import math
from flint import arb, ctx
from scipy.integrate import quad
from scipy.special import expit

sqrt, pi, exp, log = math.sqrt, math.pi, math.exp, math.log


def signs():
    ctx.prec = 192

    def action(x):
        return 2*((2+x).sqrt()**3 - (1+x).sqrt()**3)/3

    def residual(x):
        return (x*((2+x).sqrt()-(1+x).sqrt()+2*(2-x).sqrt())
                - action(arb(0))-action(x)+4*(2-x).sqrt()**3/3)

    lo, hi = "1.5346621450130805", "1.5346621450130806"
    vals = [residual(arb(x)) for x in ("1", lo, hi, "2")]
    assert vals[0] > 0 and vals[1] > 0 and vals[2] < 0 and vals[3] < 0
    print("Arb 192-bit signs for H(E)=E G'(E)-G(E)")
    for e, val in zip(["1", lo, hi, "2"], vals):
        print(f"  H({e}) = {val.str(14)}")
    print(f"{lo} < E0 < {hi} using strict decrease proved in the text.")
    return float(lo)


def cutoff(z):
    # A smooth plateau with chi(z)+chi(3-z)=1 for 1<z<2. Integral = 3.
    z = abs(z)
    if z <= 1:
        return 1.
    if z >= 2:
        return 0.
    return expit(1/(z-1) - 1/(2-z))


def remainder(a, t):
    # (a+t)^(3/2)-a^(3/2)-(3/2)*sqrt(a)*t, without small cancellation.
    b, c = sqrt(a), sqrt(a+t)
    return (t/(b+c))**2 * (c+0.5*b)


def delta(e, t):
    # Delta(e+t) with e=E0. Constant and linear terms vanish.
    return (2/3)*(remainder(1+e, t) - remainder(2+e, t)
                  + 2*remainder(2-e, -t))


def rho(e):
    return sqrt(2-e)/pi


def prefactor(e):
    return .5 / ((1+e)*(2+e))**.25


def norm(e):
    # S_q=sinh(sqrt(q)*xi)/sqrt(q); the x integral of the square
    # with weight exp(-2*sqrt(v)*xi) is 1/(4 sqrt(v) E).
    return prefactor(e)/(sqrt(8*sqrt(2))*e)


def pairing(e, f):
    # HS inner product of U_e,U_f from (1.10), v=2.
    p = sqrt(2)
    return (prefactor(e)*prefactor(f)*4*p
            / ((e+f)*(16*(e+f)+(e-f)**2)))


def integrate(e, h, width, u, test):
    # Integral of test d beta weighted by exp(u*(E-E0)).
    # Use width for the short windows, sqrt(h) for the fixed window.
    scale = min(sqrt(h), width)
    def fun(z):
        t = scale*z
        return cutoff(t/width)*exp(-delta(e, t)/h+u*t)*rho(e+t)*test(e+t)
    # Integrate over the ENTIRE support. Split at the plateau and near the
    # Gaussian core so narrow peaks cannot be missed in the long intervals.
    b = width/scale
    points = sorted({x for r in [0, 1, 2, 4, 8, 16, b, 2*b] for x in (r, -r)
                     if abs(x) <= 2*b})
    return scale*sum(quad(fun, x, y, epsabs=2.e-14, epsrel=2.e-13, limit=150)[0]
                     for x, y in zip(points, points[1:]))


def diagnostic(e):
    k = 1/sqrt(2-e)+.5/sqrt(1+e)-.5/sqrt(2+e)
    assert k > 0 and 1 < e-.4 < e+.4 < 2
    assert abs(pairing(e, e)-norm(e)**2) < 1.e-16
    assert abs(quad(cutoff, -2, 2, points=[-1, 1])[0]-3) < 1.e-12
    print("Floating-point diagnostic. Fixed width, width h, width h^2/2.")
    print(f"Delta''(E0)={k:.12g}, rho(E0)={rho(e):.12g}, ||U_E0||={norm(e):.12g}")
    print("mass ratio = total at T* divided by D*h^alpha")
    print("At u=(alpha*log(1/h)-log(D*||U_E0||))/E0 the target norm is 1.")
    print("The two norm estimates use the E0 rank-one test and triangle inequality.")
    print("h         window    mass ratio       test          triangle     fixed budget tilt")
    for n in (8, 12, 16, 20, 24):
        h = 2.**-n
        u0 = (.5*log(1/h)-log(rho(e)*sqrt(2*pi/k)*norm(e)))/e
        for name, w, alpha, D in [
            ("fixed", .125, .5, rho(e)*sqrt(2*pi/k)),
            ("fixed2", .200, .5, rho(e)*sqrt(2*pi/k)),
            ("h", h, 1., 3*rho(e)),
            ("h^2/2", h*h/2, 2., 1.5*rho(e))]:
            u = (alpha*log(1/h)-log(D*norm(e)))/e
            mass = integrate(e, h, w, 0, lambda x: 1.)
            ratio = mass/(D*h**alpha)
            low = exp(u*e)*integrate(e, h, w, u, lambda x: pairing(x, e)/norm(e))
            high = exp(u*e)*integrate(e, h, w, u, norm)
            # Third estimate at the same u0 for ALL windows, using triangle.
            ref = exp(u0*e)*integrate(e, h, w, u0, norm)
            print(f"2^-{n:<6} {name:<8} {ratio:.10f}   {low:.10f}  {high:.10f}  {ref:.8e}")
            assert low > 0 and low < high + 1.e-12
            if n == 24:
                assert max(abs(x-1) for x in (ratio, low, high)) < 2.e-5
                if alpha == .5:
                    assert abs(ref-1) < 2.e-5
                else:
                    assert ref < .001
    print("Coefficients alpha/E0 in the predicted h log(1/h) advance")
    for alpha in (.5, 1., 2.):
        print(f"  alpha={alpha:.1f}  {alpha/e:.12f}")
    print("Only alpha=1/2 uses an admissible cutoff and predicts the actual budget.")


if __name__ == "__main__":
    diagnostic(signs())
    print("PASS")
