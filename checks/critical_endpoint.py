"""Probe the equal-slope quadratic endpoint of Appendix A in floating point.

This uses the finite-difference recurrence of the project's negative_endpoints.py.
The potential height here is chosen so that the two slopes agree at the actual
uniform time. No interval bound or continuum spectral certification is implied.
"""
import math

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigvalsh_tridiagonal
from scipy.optimize import brentq
from scipy.special import gamma, logsumexp

pi = math.pi


def primitive(u):
    # Integral of sqrt(u-x^2) on the unit interval
    return .5*(np.sqrt(u-1)+u*np.arcsin(1/np.sqrt(u)))


def derivative(u):
    return .5*math.asin(1/math.sqrt(u))


def mismatch(v):
    return (primitive(v)+primitive(2*v))/v-derivative(2*v)-pi/2


def boundary_spectrum(R, cells):
    # Dirichlet model -d_yy-y^2 on [0,R], y=(1-x)/sqrt(h).
    ds = R/cells
    mesh = np.arange(1, cells)*ds
    energy = eigvalsh_tridiagonal(2/ds**2-mesh**2, np.full(cells-2, -1/ds**2),
                                  select="v", select_range=(-R**2-1, 65.),
                                  lapack_driver="stebz")
    # Shoot from the observed derivative at y=0. Rescale both the solution
    # and its accumulated squared norm to avoid underflow for deep levels.
    left = np.zeros_like(energy)
    now = left+ds
    squares = now*now
    logfactor = np.zeros_like(energy)
    for j, y in enumerate(mesh[:-1]):
        left, now = now, (2-ds*ds*(y*y+energy))*now-left
        squares += now*now
        if j % 30 == 0:
            large = squares > 1.e100
            left[large] *= 1.e-50
            now[large] *= 1.e-50
            squares[large] *= 1.e-100
            logfactor[large] += 100*math.log(10.)
    return energy, -np.log(squares*ds)-logfactor


def test():
    assert mismatch(1.) > 0 and mismatch(2.) < 0
    v = brentq(mismatch, 1., 2., xtol=1.e-15)
    T = pi/2+derivative(2*v)
    assert abs(T*v-primitive(v)-primitive(2*v)) < 1.e-13
    # 2 d(E)=(pi/2)(v-E). Strict concavity puts the maximum only at v.
    curvature = 1/(16*v*math.sqrt(2*v-1))
    coefficient = gamma(.75)/(2*pi*curvature**.75)
    print(f"V=v-(1-x)^2 W=0 v={v:.13g} T*={T:.13g} sigma=pi/2")
    print("R=h^(-1/2)  grid  modes  shift  mass/integral  rel.grid.change  rel.extrap.change")
    for R in (8, 16, 24, 32):
        h = 1/R**2
        vals = []
        shifts = (-.12, 0., .12)
        for cells in (10*R**2, 20*R**2, 40*R**2):
            e, logweight = boundary_spectrum(R, cells)
            J = (primitive(2*v+h*e)-primitive(2*v))/h-T*e
            # With T_h=T*+s sqrt(h) the factor independent of E is removed.
            vals.append(np.array([h**1.5*math.exp(logsumexp(logweight+J-s*e/R)) for s in shifts]))
        a, b, c = vals
        last = (4*b-a)/3
        fine = (4*c-b)/3
        for i, s in enumerate(shifts):
            def integrand(z):
                u = z/R
                exponent = (primitive(2*v-u)-primitive(2*v)+u*derivative(2*v))/h+s*z
                return math.sqrt(z)*math.exp(exponent)/pi
            model = h**.75*quad(integrand, 0., R, epsabs=1e-11, epsrel=5e-11)[0]
            ratio = fine[i]/model
            grid, extrap = abs(c[i]/b[i]-1), abs(fine[i]/last[i]-1)
            print(f"{R:2d} {cells:6d} {len(e):4d} {s:5.2f}  {ratio:.10g} {grid:.4g} {extrap:.4g}")
            if R == 32:
                assert extrap < .005 and abs(ratio-1) < .01
        print(f"  unshifted mass / predicted leading power h^(3/4) with coefficient: {fine[1]/(coefficient*h**.75):.10g}")
    print("PASS")


if __name__ == "__main__":
    test()
