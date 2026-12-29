"""Floating-point test of the Abel inverse construction (10.2)-(10.5) and the limit (1.11).

No PDE simulation or fitted parameters. All integrations in smooth coordinates.
The forcing can be a tiny polynomial rather than constant near both ends:
the proof only needs smoothness, small C^2 norm, and positivity there.
"""
import math
import numpy as np
from scipy.special import roots_legendre

pi = math.pi
m, s0, centre = .90, .94, .97
z0, zm = math.sqrt(1-s0), math.sqrt(1-m)


def rule(n, a=0., b=1.):
    t, w = roots_legendre(n)
    return a + (b-a)*(t+1)/2, w*((b-a)/2)


def bump(t):
    t = np.asarray(t)
    y = np.zeros_like(t, dtype=float)
    mask = (t > 0) & (t < 1)
    y[mask] = np.exp(-1/(t[mask]*(1-t[mask])))
    return y


tb, wb = rule(256)
normalizer = (s0-m) * (wb @ bump(tb))


def f(u):
    return bump((u-m)/(s0-m))/normalizer


def solve(k, n):
    # Q(z) = 2 z q(1-z^2). Exchanging the two integrals in R B gives
    # 2 z (R B q)(1-z^2) = pi^-1 int Q(w) sqrt(2-w^2)/(2-z^2-w^2) dw.
    nodes = [rule(n, 0., z0), rule(n, z0, zm)]
    z, weights = (np.concatenate(pair) for pair in zip(*nodes))
    u = 1-z*z

    def g(e, order=0):
        if k == 0:
            return np.zeros_like(e, dtype=float)
        return (0.02*math.prod(range(2*k-order+1, 2*k+1)) *
                (e-centre)**(2*k-order))

    def smooth_part(z):
        # Integrate the polynomial g'' by Gauss quadrature after E=u+z^2*t^2.
        t, wt = rule(12)
        return (2*(1-g(1, 1)) +
                4*z*z*(g(1-z[...,None]**2*(1-t*t), 2) @ wt))/pi

    def op(z):
        return (weights*np.sqrt(1+u)/pi)/(1-z[...,None]**2+u)

    rhs = np.stack([smooth_part(z), 2*z*f(u)], axis=1)
    q0, q1 = np.linalg.solve(np.eye(len(z))+op(z), rhs).T
    mean = weights*(np.sqrt(u)+np.sqrt(1+u))
    alpha = (1-g(1)-mean@q0)/(mean@q1)
    q = q0+alpha*q1
    assert 0 < alpha < .75

    def density(z):
        return smooth_part(z)+alpha*2*z*f(1-z*z)-op(z)@q

    def validate():
        trial = np.linspace(0, zm, 801)
        low = np.min(density(trial))
        assert low > .4
        assert np.max(abs(density(z)-q)) < 2e-12
        max_err, deriv_err = 0., 0.
        ratios = []
        for e in np.r_[np.linspace(m, 1, 82), np.nextafter(1., 0.), s0, centre]:
            # Direct calculation, z=sqrt(1-E) sin(t) removes the root singularities.
            radius = math.sqrt(1-e)
            intervals = [0., pi/2]
            if radius > z0:
                intervals.insert(1, math.asin(z0/radius))
            ds = df = di = fi = 0.
            for a, b in zip(intervals, intervals[1:]):
                tt, ww = rule(n+12, a, b)
                r = radius*np.sin(tt)
                q1d, f1d = density(r), 2*r*f(1-r*r)
                fac = (radius*np.cos(tt))**2
                ds += ww @ (fac*q1d)
                df += ww @ (fac*f1d)
                di += ww @ q1d
                fi += ww @ f1d
            gain = (weights*q) @ (np.sqrt(u)+np.sqrt(u+e))-2*ds
            ratios.append(gain/e)
            max_err = max(max_err, abs(e-gain-g(e)-2*alpha*df))
            if e < 1:
                deriv = (weights*q) @ (.5/np.sqrt(u+e)) + di
                deriv_err = max(deriv_err, abs(deriv-1+g(e, 1)-alpha*fi))
        assert max_err < 1e-10 and deriv_err < 8e-9
        assert abs(max(ratios)-1) < 1e-10
        return alpha, weights@q, low, max_err, deriv_err, max(ratios)

    return validate()


def interval_limit(n):
    # W=0, v=1, F=-P, Z=[s0,1]. Analytic inner products of the two vectors.
    z, weights = rule(n, 0., z0)
    energy = 1-z*z
    b_rho_dE = weights*z*z/(pi*((m+energy)*(1+energy))**.25)
    plus = z[:,None]+z[None,:]
    minus = z[:,None]-z[None,:]
    xx = 4/((4-plus**2)*(4-minus**2))
    tt = 1/(energy[:,None]+energy[None,:])
    gram = (xx*b_rho_dE) @ (tt*b_rho_dE)
    return math.sqrt(float(np.max(np.real(np.linalg.eigvals(gram)))))


if __name__ == "__main__":
    print("m=.90 s0=.94 centre=.97  f=normalized flat positive bump on (m,s0)")
    for k in [0, 1, 2]:
        print("g=0" if not k else f"g=.02*(E-.97)^{2*k}")
        old = None
        for n in [96, 144]:
            row = solve(k, n)
            alpha, length, low, err, derr, peak = row
            print(f" n={n} alpha={alpha:.13g} L={length:.13g} min_Q_grid={low:.7g}"
                  f" residual(10.5)={err:.3g} deriv_error={derr:.3g} max_ratio={peak:.13g}")
            if old is not None:
                assert np.max(np.abs(np.subtract(row[:3], old[:3]))) < 1.e-10
            old = row
    first, last = map(interval_limit, [32, 80])
    print(f"(1.11) W=0 Z=[.94,1] cost={last:.14g} grid change={abs(first-last):.3g}")
    assert last > 0 and abs(first/last-1) < 5e-13
    print("PASS")
