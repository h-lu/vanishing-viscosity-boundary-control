"""Floating check of the interior reverse spectral mass and its normalization.

V=m+g*x on [0,1], a=-2 sqrt(V), c=a'/2+W. At the critical time and
a nearby moving time, compare the derivative sum on a fixed interior
energy range with the density integral. This is a local mass diagnostic,
not a cost enclosure or a proof of the spectrum outside the test window.
"""
import math
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ai_zeros, airy, airye

m, v, W = .25, .85, .20
g = v-m
lo, hi = .29, .70
pi = math.pi


def a_integral(e):
    return 2*((v+e)**1.5-(m+e)**1.5)/(3*g)


def gain(e):
    return a_integral(0)+a_integral(e)-4*(v-e)**1.5/(3*g)


def derivative(e):
    return 1/(np.sqrt(v+e)+np.sqrt(m+e)) + 2*np.sqrt(v-e)/g


def rho(e):
    return np.sqrt(v-e)/pi*np.exp(-2*W*np.sqrt(v-e)/g)


def endpoint_table(h):
    # Write z=(E-m-hW)/(gh)^(2/3), Y=(v+hW-E)/(gh)^(2/3).
    # Dirichlet characteristic Ai(-z)-r Bi(-z)=0 with r=Ai(Y)/Bi(Y).
    # In this compact range Y is large enough that Ai zeros are accurate
    # starts for the full characteristic equation. Test the residual too.
    scale = (g*h)**(2/3)
    zmax = (hi-m-h*W)/scale
    n = math.ceil(2*zmax**1.5/(3*pi)) + 10
    z = -ai_zeros(n)[0]
    energy = m+h*W+scale*z
    assert energy[0] < lo and energy[-1] > hi
    z = z[(energy >= lo) & (energy <= hi)]
    for step in range(3):
        t = g/scale-z
        ai, _, bi, _ = airye(t)
        ratio = ai/bi*np.exp(-4*t**1.5/3)
        assert np.max(np.abs(ratio)) < 1e-12
        f, fp, b, bp = airy(-z)
        residual = f-ratio*b
        if step != 2:
            # The neglected derivative of r is exponentially small here.
            z += residual/(fp-ratio*bp)
    residual_norm = np.max(abs(residual)/np.hypot(f,b))
    assert residual_norm < 2e-8
    energy = m+h*W+scale*z
    assert np.all((lo <= energy) & (energy <= hi))
    assert np.all(np.diff(energy) > 0)
    # The identity (u'^2-y*u^2)'=-u^2 and the Airy Wronskian give
    # w=g/(pi^2 Bi(Y)^2 [Ai'(-z)-r Bi'(-z)]^2 - 1).
    # Compute w exp(2d(E)/h) directly using a scaled Bi.
    shift = 4*((v+h*W-energy)**1.5-(v-energy)**1.5)/(3*g*h)
    weights = g*np.exp(-shift)/((pi*bi*(fp-ratio*bp))**2-np.exp(-4*t**1.5/3))
    assert np.all(weights > 0)
    return energy, weights, residual_norm


def run():
    e0 = brentq(lambda e: e*derivative(e)-gain(e), m, v, xtol=1.e-15)
    t0 = gain(e0)/e0
    assert lo < e0 < hi and abs(t0-derivative(e0)) < 1e-12
    curvature = (1/(g*math.sqrt(v-e0))
                 + 1/(2*math.sqrt((m+e0)*(v+e0))*(math.sqrt(m+e0)+math.sqrt(v+e0))))
    constant = math.sqrt(2*pi/curvature)*rho(e0)
    print(f"m={m} v={v} W={W} interval=[{lo},{hi}] E0={e0:.13g} T*={t0:.13g}")
    print("h  modes  characteristic_residual  u  mass  mass/integral  mass/leading")
    for d in (1000,4000,16000,64000):
        h = 1/d
        e, weight, residual = endpoint_table(h)
        for u in (0., math.log(d)/(2*e0)):
            def exponent(x):
                return (gain(x)-t0*x)/h+u*x

            mass = h*np.sum(weight*np.exp(exponent(e)))
            def integrand(z):
                x = e0+math.sqrt(h)*z
                return math.sqrt(h)*rho(x)*math.exp(exponent(x))
            integral = quad(integrand, (lo-e0)/math.sqrt(h), (hi-e0)/math.sqrt(h),
                            points=[0.], epsabs=1e-12, epsrel=5e-10)[0]
            leading = math.sqrt(h)*constant*math.exp(u*e0)
            print(f"{h:.8g} {len(e)} {residual:.3g} {u:.9g} {mass:.11g}"
                  f" {mass/integral:.12g} {mass/leading:.11g}")
            assert abs(mass/integral-1) < .01
            if d == 64000:
                assert abs(mass/leading-1) < .005
    print("PASS")


if __name__ == "__main__":
    run()
