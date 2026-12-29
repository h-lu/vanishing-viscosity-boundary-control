"""Generate or verify the sampled polynomial and both exact figure levels."""
from fractions import Fraction as Q
from pathlib import Path
import argparse

target = Path(__file__).resolve().parent.parent / "paper/figures/wells.dat"


def potential(x):
    t = x - Q(3, 2)
    return 2 + t**4 - 2*t*t - Q(4,15)*t**3 + Q(4,5)*t


def derivative(x):
    t = x - Q(3, 2)
    return 4*(t*t-1)*(t-Q(1,5))


def table():
    assert potential(Q(1, 2)) == Q(7,15)
    assert potential(1) == Q(287,240) < Q(23,15) == potential(Q(5,2))
    endpoints = [Q(0), Q(1,2), Q(17,10), Q(5,2), Q(3)]
    assert all(derivative(x) == 0 for x in endpoints[1:-1])
    for i,(lo,hi) in enumerate(zip(endpoints, endpoints[1:])):
        assert (-1)**i * derivative((lo+hi)/2) < 0
    xx = [Q(i,100) for i in range(301)]
    assert set(endpoints + [1]) <= set(xx)
    assert max(x for x in xx if potential(x) <= Q(287,240)) == 1
    assert max(x for x in xx if potential(x) <= Q(23,15)) == Q(5,2)
    # |V''| = |12 t^2 - 4 - 8t/5| < 34 on |t| <= 3/2.
    assert Q(34,8*100**2) + Q(1,10**9) < Q(43,100000)
    return ''.join(f"{float(x):.2f} {float(potential(x)):.9f}\n" for x in xx)


if __name__ == "__main__":
    options = argparse.ArgumentParser()
    options.add_argument("--write", action="store_true")
    args = options.parse_args()
    data = table()
    if args.write:
        target.write_text(data)
    assert data == target.read_text()
    print("301 nodes, mesh 1/100, ordinate interpolation error below 0.00043 before typesetting")
    print("E=287/240 gives b=1. E=23/15 gives b=5/2. Critical abscissae included.")
    print("PASS")
