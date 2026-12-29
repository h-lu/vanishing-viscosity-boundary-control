"""Arb enclosures for unit-length, unit-speed examples in the article.

Adapted from the same project's finite_enclosure.py. The inputs are exact,
including the algebraic reverse time. No asymptotic is used to enclose a cost.
The ratios use the limits only after the finite-viscosity enclosure is computed.
"""
from flint import arb, arb_mat, ctx


def diagonal(values):
    n = len(values)
    return arb_mat(n, n, [v if i == j else 0 for i, v in enumerate(values)
                         for j in range(n)])


def enclose(d, direction, n, bits, power_steps=3, early=False):
    """Use h=1/d and T equal to the corresponding critical time, or T=1."""
    assert d > 0 and direction in (-1, 1) and n >= 2 and power_steps > 0
    ctx.prec = bits
    pi = arb.pi()
    h, speed, p = 1/arb(d), arb(direction), arb(1)/2
    time = arb(1) if early else (arb(2) if direction == 1 else 2+2*arb(2).sqrt())
    k = [pi*(j+1) for j in range(n)]
    freq = [h*j for j in k]
    lam = [(p*p+w*w)/h for w in freq]
    root = [(2*p*p+w*w).sqrt() for w in freq]
    coeff = [(-1)**j * 2*freq[j]**2/root[j] * (root[j]/h).sinh() * (-time*lam[j]).exp()
             for j in range(n)]
    gram_t = arb_mat([[1/(a+b) for b in lam] for a in lam])
    c = diagonal(coeff)
    a = c*gram_t
    identity = diagonal([1]*n)
    b = (identity-a*a).inv()
    assert (b*(identity-a*a)).contains(identity)
    m = 1+(b*b).trace().sqrt()

    # Sum a decreasing geometric majorant for each infinite mode tail.
    k_next = (n+1)*pi
    f = (arb(2).sqrt()*p-p*p*time)/h + k_next - time*h*k_next**2
    ratio = (pi-time*h*pi*pi*(2*n+3)).exp()
    assert ratio < 1
    tail = f.exp()/(1-ratio)
    error_k = tail/(2*k_next)
    error_r = tail/(2*h.sqrt()*k_next)
    if direction == -1:
        error_r *= (p/h).exp()
    delta = m*error_k*(2+error_k)
    assert 0 < delta < arb(1)/20

    alpha = speed/h
    endpoint = (-alpha).exp()
    v = [alpha*(1-(-1)**j*endpoint)/(alpha**2+(pi*j)**2) for j in range(2*n+1)]
    gram_x = arb_mat([[(v[abs(i-j)]-v[i+j+2])/(2*h*h*ki*kj)
                       for j,kj in enumerate(k)] for i,ki in enumerate(k)])
    op = a*b*c*gram_x
    power = 1
    for _ in range(power_steps):
        prev = op.trace()
        op = op*op
        power *= 2
    tr = op.trace()
    assert tr > 0 and prev > 0
    lower = (tr/prev)**(arb(1)/power)
    upper = tr**(arb(1)/(2*power))
    loss = error_r*m.sqrt()
    lo = (lower-loss)/(1+delta).sqrt()
    hi = (upper+loss)/(1-delta).sqrt()
    assert lo > 0 and hi > 0
    value = lo.union(hi)
    assert value.is_finite() and value.rad() < value.mid()/1000000
    desc = "1" if early else ("2" if direction == 1 else "2+2*sqrt(2)")
    print(f"M={direction:+d}  h=1/{d}  T={desc}  n={n}  prec={bits}  power={power}")
    print("  denominator error bound", delta.str(5), "R loss bound", loss.str(5))
    print("  cost", value.str(14), "h log C", (h*value.log()).str(12))
    if direction == -1 and not early:
        sigma = time - 1/(2*arb(2).sqrt()*p)
        predicted = h**(arb(3)/2)/(16*pi.sqrt()*p**(arb(7)/2)*sigma**(arb(3)/2))
        print("  ratio to leading term", (value/predicted).str(12))
    return value


if __name__ == "__main__":
    for d in (20, 80, 320):
        for sign in (1, -1):
            n = d//(2 if sign == 1 else 4) + 7
            value = enclose(d, sign, n, 350+10*n)
            if d == 20:
                check = enclose(d, sign, n+6, 1000, power_steps=4)
                assert check.overlaps(value)
    for sign in (1,-1):
        for d in (20, 40):
            enclose(d, sign, d+7, 650+20*d, early=True)
    print("PASS")
