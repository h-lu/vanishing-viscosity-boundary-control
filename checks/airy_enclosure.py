"""Enclose ||Ai(x+y)|| and the limiting cost via real ball arithmetic.

Depends on python-flint. The bound is for the mathematical operator on (0,infinity).
No collocation eigenvalue or floating point eigenvector is used as a bound.
"""
from flint import arb, arb_poly, ctx


def inner(u, v):
    product = arb_poly(u) * arb_poly(v)
    return sum(x/(i+1) for i, x in enumerate(product.coeffs()))


def powers(cutoff, terms):
    """Taylor coefficients of Ai(cutoff*t), an error bound on [0,2]."""
    R = arb(cutoff)
    c = [arb(0).airy_ai(), R*arb(0).airy_ai(derivative=1), arb(0)]
    for i in range(3, terms*3+2):
        c.append(R**3*c[i-3]/(i*(i-1)))
    next1 = len(c)-2
    ratio_bound = (2*R)**3/(next1*(next1-1))
    assert ratio_bound < 1
    sup = sum(abs(c[j])*2**j for j in (next1, next1+1))/(1-ratio_bound)
    return c[:next1], sup


def calculate(cutoff, terms, steps, bits):
    ctx.prec = bits
    c, sup = powers(cutoff, terms)
    R = arb(cutoff)
    # Outside [0,R]^2 the integrated square is at most
    # integral_R^infty t Ai(t)^2 dt <= exp(-4 R^(3/2)/3)/(8*pi).
    tail = (-2*R*R.sqrt()/3).exp()/(8*arb.pi()).sqrt()
    error = tail + R*sup
    n = len(c)
    factorial = [arb(1)]
    for j in range(1, n):
        factorial.append(factorial[-1]*j)
    hilbert = arb_poly([arb(1)/(j+1) for j in range(2*n-1)])
    hankel = arb_poly([x*f for x, f in zip(c, factorial)][::-1])

    def apply(v):
        # Moments M_j of v, then coefficients of R * int_0^1 Ai(R(x+y))v(y)dy.
        conv = arb_poly(v[::-1])*hilbert
        moments = [conv[n-1+j]/factorial[j] for j in range(n)]
        out = hankel * arb_poly(moments)
        return [R*out[n-1-i]/factorial[i] for i in range(n)]

    v = [arb(1)]+[arb(0)]*(n-1)
    for _ in range(steps):
        w = apply(v)
        # This selects a trial polynomial. No enclosure is needed for the search.
        v = [(y/w[0]).mid() for y in w]
    w = apply(v)
    vv = inner(v,v)
    assert vv > 0
    q = inner(w,v)/vv
    r2 = inner(w,w)/vv - q*q
    # Full Airy operator HS^2 = -Ai(0) Ai'(0)/3 by the Airy ODE.
    hs2 = -arb(0).airy_ai()*arb(0).airy_ai(derivative=1)/3
    rest = (((hs2.sqrt()+error)**2-q*q)).sqrt()
    assert rest < q < 1
    assert r2 >= 0
    # For the polynomial operator: q <= lambda_1 <= q + r^2/(q-rest).
    lo = q-error
    hi = q + r2/(q-rest)+error
    assert 0 < lo < hi < 1
    alpha = lo.union(hi)
    result = alpha/(1-alpha**2).sqrt()
    print(f"R={cutoff} degree_bound={n-1} test_iterations={steps} bits={bits}")
    print("tail norm <=", tail.str(6), "on-square norm error <=", (R*sup).str(6))
    print("residual squared", r2.str(6), "rest norm <=", rest.str(9))
    print("alpha",alpha.str(32), "normalized cost",result.str(32))
    return alpha, result


if __name__ == "__main__":
    a1, c1 = calculate(16,196,9,1900)
    a2, c2 = calculate(18,226,11,2200)
    assert a1.overlaps(a2) and c1.overlaps(c2)
    assert c2.rad() < arb("1e-21")
    print("PASS")
