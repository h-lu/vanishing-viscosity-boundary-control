"""Numerical identities for the short-time proof, using only quadrature.

The density transform uses the angular substitution from the existing
project's rates.py. Values are computed in double precision. These tests
check analytic normalizations and do not supply a PDE error bound.
"""
import math

import numpy as np
from scipy.special import roots_legendre

pi = math.pi


def gauss(n):
    z, w = roots_legendre(n)
    return (z+1)/2, w/2


def log1p(z):
    # Avoid loss of the real part of a tiny complex logarithm.
    return np.where(abs(z) < 1.e-5, z*(1-z*(.5-z/3)), np.log(1+z))


def evaluate(heat, omega, n):
    x, dx = gauss(32)
    V = np.zeros_like(x) if heat else (x-.4)**2
    # Spatial quadrature times momentum integral over the positive half-line.
    r, wr = gauss(n)
    u = np.tan(.5*pi*r)
    dnu = np.outer(dx, .5*wr*(1+u*u)).ravel()
    t = (V[:, None]+u*u).ravel()
    tw = np.hypot(t, omega)
    theta = dnu @ (1/tw)
    A1 = dx @ np.sqrt(1+V)

    def phase(w):
        # L_T=theta*w - A(1) - integral log[(t_omega+w)/(t+1)].
        z = (omega**2/(tw+t)+w-1)/(t+1)
        return theta*w-A1-dnu @ log1p(z)

    # Check the boundary values of the slit function directly against A.
    match = []
    for y in np.array([.2, .7, 1., 1.8, 5.])*omega:
        w = np.sqrt(complex(omega**2-y*y))
        deficit = -(dx @ np.sqrt(V+1j*y)+phase(w)).real
        if y >= omega:
            match.append(abs(deficit))
        else:
            assert deficit > 0

    # Quadrature for sigma_T dy. y=omega/sin(alpha), alpha=pi*r^4/2.
    angle = .5*pi*r**4
    y = omega/np.sin(angle)
    height = (1/(1+(t[None, :]/y[:, None])**2)) @ (dnu/tw)
    sigma_dy = height*2*wr*r**3*omega/np.tan(angle)**2
    logpot = []
    for z in (.3, 1.2, .24+.61j, 1.5-2j):
        left = phase(np.sqrt(omega**2+z*z))-phase(omega)
        right = sigma_dy @ log1p((z/y)**2)
        logpot.append(abs(left-right))
    if heat:
        kappa = math.gamma(.25)**4/(8*pi**3)
        assert abs(-phase(omega)*2*theta-kappa) < 1.e-9
    return 2*theta, -phase(omega), max(match), max(logpot)


def path():
    # Homogeneous variables set omega=1. This finite sample only diagnoses
    # the two pointwise inequalities, which are proved analytically in §8.
    r = np.geomspace(.001, 150., 241)
    t = np.geomspace(.002, 30., 281)[:, None]
    z = r+1j*np.sqrt(r*r+r)
    w = np.sqrt(1+z*z)
    a = np.hypot(t, 1.)
    f = (r+w.real-1)/a-np.log(abs((a+w)/(a+1)))
    s = f+np.log(abs(1-z/t))
    print(f"Path sample {r.size*t.size} pairs, minima {f.min():.4g} and {s.min():.4g}")
    assert min(f.min(), s.min()) > -2.e-14


if __name__ == "__main__":
    for heat in (True, False):
        print("V=0" if heat else "V=(x-0.4)^2 on [0,1]")
        for omega in (.2, 1., 5.):
            base = evaluate(heat, omega, 110)
            T, H, cut, logpot = evaluate(heat, omega, 220)
            change = max(abs(T-base[0]), abs(H-base[1]))
            print(f"omega={omega:g} T={T:.11g} H(0)={H:.11g} grid change={change:.3g}"
                  f" cut error={cut:.3g} potential error={logpot:.3g}")
            assert max(change, cut, logpot) < 1.e-8
    path()
    print("PASS")
