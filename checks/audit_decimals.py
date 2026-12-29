"""Check the decimals in the paper against outward-rounded Arb transcripts.

The transcripts must come from airy_enclosure.py and finite_cost.py. Parsing
their decimal interval endpoints as rational numbers avoids a change of
rounding convention at this step.
"""
import argparse
import re
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BALL = re.compile(r"\[([-+.\dEe]+) \+/- ([-+.\dEe]+)\]")


def bounds(line):
    out = []
    for c, r in BALL.findall(line):
        mid, rad = Q(c), Q(r)
        assert rad >= 0
        out.append((mid-rad, mid+rad))
    assert out, line
    return out


def within(interval, low, high):
    assert Q(low) < interval[0] <= interval[1] < Q(high), (interval, low, high)


def verify(logs):
    app = (ROOT/"paper/sections/enclosure.tex").read_text()
    intro = (ROOT/"paper/sections/introduction.tex").read_text()
    airy = (logs/"airy-bound.txt").read_text().splitlines()
    assert airy[-1] == "PASS"
    assert airy[0] == "R=16 degree_bound=587 test_iterations=9 bits=1900"
    assert airy[4] == "R=18 degree_bound=677 test_iterations=11 bits=2200"
    tail, square = bounds(airy[5])
    residual, rest = bounds(airy[6])
    assert tail[1]+square[1] < Q("1.6e-23")
    within(residual, 0, "2.4e-31")
    within(rest, 0, "0.009")
    alpha, cost = bounds(airy[7])
    limits = re.findall(r"(0\.17\d+)<[^\n]+?<(0\.17\d+)", app)
    assert len(limits) == 2
    within(alpha, *limits[0])
    within(cost, *limits[1])
    assert all(num in intro for num in limits[1])
    for spec in (r"1.6\cdot10^{-23}", r"2.4\cdot10^{-31}", r"b<0.009"):
        assert spec in app
    print("Airy approximation error, residual, remainder, alpha(0) and cost bounds verified")
    rows = re.findall(r"^\s*(\d+)\s*&\s*(0\.\d+)\s*&\s*(0\.\d+)", app, re.M)
    assert [int(row[0]) for row in rows] == [20, 80, 320]
    data = (logs/"finite-cost.txt").read_text().splitlines()
    assert data[-1] == "PASS"
    found = {}
    for i, line in enumerate(data):
        if not line.startswith("M="):
            continue
        par = dict(word.split("=") for word in line.split())
        if par["T"] == "1" or par["power"] != "8":
            continue
        sign, d = int(par["M"]), int(par["h"][2:])
        assert par["T"] == ("2" if sign == 1 else "2+2*sqrt(2)")
        n = d//(2 if sign == 1 else 4) + 7
        assert int(par["n"]) == n and int(par["prec"]) == 350+10*n
        within(bounds(data[i+1])[0], 0, Q(1, 20))
        found[sign, d] = bounds(data[i+2])[0]
    assert len(found) == 6
    for d, plus, minus in rows:
        for sign, center, tol in [(1, plus, 8), (-1, minus, 12)]:
            assert r"10^{-%d}" % tol in app
            within(found[sign, int(d)], Q(center)-Q(1, 10**tol), Q(center)+Q(1, 10**tol))
            print(f"M={sign:+d} h=1/{d}: cost inside {center} +/- 1e-{tol}")
    print("PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--logs", type=Path, default=ROOT/"verification")
    verify(parser.parse_args().logs)
