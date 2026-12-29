"""Exact finite model of reflection, restriction, Gramian and optimal control.

All entries are rational. At duration log(2), the exponentials with integer
rates have a diagonal shift by powers of 1/2. The test compares two solutions
of the same finite moment problem. It does not truncate or enclose the PDE.
"""
from fractions import Fraction as Q
from math import prod


def matrix(rows, cols, entry):
    return [[Q(entry(i, j)) for j in range(cols)] for i in range(rows)]


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def subtract(a, b):
    return matrix(len(a), len(a[0]), lambda i, j: a[i][j] - b[i][j])


def multiply(a, *rest):
    for b in rest:
        assert len(a[0]) == len(b)
        a = matrix(len(a), len(b[0]),
                   lambda i, j: sum(a[i][k] * b[k][j] for k in range(len(b))))
    return a


def diagonal(values):
    n = len(values)
    return matrix(n, n, lambda i, j: values[i] if i == j else 0)


def inverse(a):
    n = len(a)
    eye = diagonal([1]*n)
    rows = [x+y for x, y in zip(a, eye, strict=True)]
    for j in range(n):
        p = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[p] = rows[p], rows[j]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [x - rows[i][j]*y for x, y in zip(rows[i], rows[j], strict=True)]
    b = [row[n:] for row in rows]
    assert multiply(a, b) == multiply(b, a) == eye
    return b


def verify(rates):
    n = len(rates)
    assert all(x > 0 for x in rates) and len(set(rates)) == n
    eye = diagonal([1]*n)
    G = matrix(n, n, lambda i, j: Q(1, rates[i]+rates[j]))
    shift = diagonal([Q(1, 2**x) for x in rates])
    A = subtract(G, multiply(shift, G, shift))
    residues = [2*x*prod(Q(y+x, y-x) for y in rates if x != y) for x in rates]
    J = multiply(diagonal(residues), G)
    assert multiply(J, J) == eye
    assert multiply(transpose(J), G, J) == G
    K = multiply(shift, J)
    assert multiply(G, K) == multiply(transpose(K), G)
    loss = subtract(eye, multiply(K, K))
    assert multiply(transpose(J), A, J) == multiply(G, loss)

    # Use arbitrary modal coordinates as state. The terminal map is shift.
    # The physical controls are reversed in time on both sides.
    direct = multiply(inverse(A), shift)
    R = multiply(shift, J)
    dual = multiply(inverse(loss), inverse(G), transpose(R))
    reflected = multiply(J, dual)
    assert reflected == direct
    assert multiply(A, reflected) == shift
    assert multiply(transpose(direct), A, direct) == multiply(R, dual)
    print("rates", rates, "T=log(2): J^2, unitarity, K*, loss, controls, moments and Gramian exact")


if __name__ == "__main__":
    for spectrum in [(1,), (1, 2, 3, 5, 7, 10), (4, 9, 16, 25, 36), (20, 21, 22, 23)]:
        verify(spectrum)
    print("PASS")
