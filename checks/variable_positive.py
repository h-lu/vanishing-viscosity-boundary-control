"""Floating checks of the positive critical window with affine potentials.

The spatial characteristic function is evaluated with rotated, scaled Airy
solutions, with direct ODE checks at moderate viscosity. Independent grids
probe the numerical stability of the integral formula. No numerical enclosure
is asserted. Adapted from variable.py and forward.py in this research project.
"""
import math
from dataclasses import dataclass

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import airy, airye

from scipy.linalg import eigvalsh
from scipy.special import roots_legendre


def gauss(cuts, count):
    p, w = roots_legendre(count)
    nodes, weights = [], []
    for lo, hi in zip(cuts, cuts[1:]):
        if hi <= lo:
            raise ValueError("quadrature grid is not increasing")
        nodes.append((lo + hi + (hi - lo) * p) / 2)
        weights.append(w * ((hi - lo) / 2))
    return np.concatenate(nodes), np.concatenate(weights)


def grid(length, count, extra=()):
    cuts = sorted({0, length, *(x for x in (0.4, 1.5, 4, 9, 16, *extra) if 0 < x < length)})
    return gauss(cuts, count)


def operator_cost(kmat, rmat):
    # All matrices already contain square roots of both quadrature weights.
    den = np.eye(kmat.shape[1]) - kmat.T @ kmat
    return math.sqrt(eigvalsh(rmat.T @ rmat, den, subset_by_index=[len(den)-1]*2)[0])

AI, AIP = airy(0.)[:2]


def meanroot(a, b):
    """Integral of sqrt(a+(b-a)*x) from zero to one, without subtractive loss."""
    u, v = np.sqrt(a), np.sqrt(b)
    return (2/3)*(a+u*v+b)/(u+v)


def critical_constants(b):
    x,w = grid(27., 28)
    norm = np.sqrt(np.outer(w,w))
    f = airy(b+x[:,None]+x[None,:])[0]
    alpha = np.max(np.abs(eigvalsh(f*norm)))
    return alpha/math.sqrt(1-alpha**2)


@dataclass(frozen=True)
class LinearPotential:
    v0: float
    v1: float
    W: float = 0.

    def __post_init__(self):
        assert min(self.v0, self.v1) > 0 and self.v0 != self.v1

    @property
    def gamma(self):
        return abs(self.v1-self.v0)

    @property
    def a0(self):
        return 2*math.sqrt(self.v0)

    @property
    def tau(self):
        return 2/(math.sqrt(self.v0)+math.sqrt(self.v1))

    @property
    def phase3(self):
        return (self.v0**(-1.5)-self.v1**(-1.5))/(4*(self.v1-self.v0))

    def action(self, shift):
        return meanroot(self.v0+shift, self.v1+shift)

    def fundamental(self, h, x, shift):
        """Damping-normalized solution e^(-integral sqrt(V+shift)/h)*Y.

        shift contains hW. Ai(z) and Ai(rot*z) are recessive, respectively
        dominant, along the interval of increasing potential.
        """
        qa = self.v0+shift
        qb = qa+x*(self.v1-self.v0)
        if self.v1 < self.v0:
            qa, qb = qb, qa
        rot = -.5-1j*np.where(np.imag(shift)<0, -1.,1.)*math.sqrt(3)/2
        wronskian = AI*AIP*(rot-1)
        scale = (self.gamma*h)**(2/3)
        def ai(z):
            return airye(z/scale)[0]
        leading = ai(qa)*ai(rot*qb)
        small = ai(rot*qa)*ai(qb)*np.exp((-2*x/h)*meanroot(qa,qb))
        return (leading-small)/((self.gamma*h)**(1/3)*wronskian)

    def compute(self, h, b=0., dense=False):
        scale = self.phase3**(1/3)*h**(2/3)
        n = 18 if dense else 12
        cut = 25 if dense else 19
        T = self.tau+scale*b
        shift = (.68 if dense else .85)*h/scale
        frequency = h/scale
        tx, xx = scale, scale*self.a0
        t, tw = grid(cut, n)
        layer = h/(self.a0*xx)
        x, xw = grid(min(cut,1/xx),n, (layer, 5*layer, 15*layer, 40*layer))
        pos = x[:,None]*xx
        y, w = gauss([0,.4,1,2,3,5,7,10,16,25,40,70,110], 26 if dense else 18)
        z = shift+frequency*(1+1j)*y
        assert shift < min(self.v0, self.v1)+h*self.W
        zp, zm = h*self.W+z, h*self.W-z
        B = self.fundamental(h, 1., zp)/self.fundamental(h, 1., zm)
        phase = (self.action(zp)-self.action(zm)-T*z)/h
        coeff = w*(1-1j)*frequency/(np.pi*h)*B*np.exp(phase)
        Q = self.v0+pos*(self.v1-self.v0)
        transfer = self.fundamental(h, pos, zm)*np.exp(
            pos/h*(meanroot(self.v0+zm,Q+zm)-meanroot(self.v0,Q)))
        time = np.exp(-np.outer(z,t)*tx/h)
        km = (time.T @ (coeff[:,None]*time)).real * tx
        rm = ((transfer*coeff) @ time).real * math.sqrt(tx*xx)
        assert np.all(np.isfinite(rm))
        return operator_cost(km*np.sqrt(np.outer(tw,tw)),rm*np.sqrt(np.outer(xw,tw)))


def check_ode(v):
    h = .07
    err = 0.
    for s in (.5-.7j, -.3+.15j, -.13-.09j, .4+0j):
        def equation(x,u):
            return [u[1]/h,(v.v0+(v.v1-v.v0)*x+s)*u[0]/h]
        sol = solve_ivp(equation, (0.,1.), [0j,1+0j],method="DOP853",
                        rtol=1.e-13, atol=1.e-15, t_eval=[.05,.4,1.])
        x = sol.t
        qi = v.v0+s
        ref = v.fundamental(h,x,s)*np.exp(x/h*meanroot(qi,qi+(v.v1-v.v0)*x))
        err = max(err,max(abs(1-sol.y[0]/ref)))
    assert err < 2.e-11
    print("IVP vs complex Airy max relative difference", f"{err:.3g}")


def run():
    for b in (0., -.7):
        base = critical_constants(b)
        if b == 0:
            assert abs(base - .17753922109998737) < 1.e-13
        for v in [LinearPotential(.25,.85,.2), LinearPotential(.85,.25,-.25)]:
            print(v, "tau", f"{v.tau:.11g}", "b", b)
            check_ode(v)
            target = base/math.sqrt(v.a0)
            print("limit", f"{target:.12g}")
            print("h  cost  absolute grid difference  relative difference from limit")
            for h in (2e-3,3.e-5,4.e-7,5.e-9):
                cost = v.compute(h,b)
                error = abs(cost-v.compute(h,b,dense=True))
                assert error < 2.e-8
                print(f"{h:g} {cost:.11g} {error:.3g} {cost/target-1:.6g}")
            assert abs(cost/target-1) < .02
    print("PASS")


if __name__ == "__main__":
    run()
