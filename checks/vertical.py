#!/usr/bin/env python3
"""Small exact checks for Section 8. No asymptotic inference."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product


def interpolation():
    # Normalised times a=0, b=1. Enumerate ordered choices of tau,s.
    patterns = walks = misprints = 0
    values = range(-5, 6)
    for t, s in product(values, repeat=2):
        u, w = t - s, t - Q(1, 2)
        if len({0, 1, t, s, u, w}) < 6:
            continue
        lam, mu = Q(s, u), w / (t - w)
        assert Q(u, s) == 1 / lam
        assert Q(1, 2) / (t - Q(1, 2)) == 1 / mu
        patterns += 1
        for x, v, z, y in product((-2, 0, 3), repeat=4):
            a, b, c = x + lam * v, z + mu * v, z + y / lam
            assert a - (lam / mu) * b + (lam / mu) * c == x + y / mu
            assert (a - x) / lam == v and c - y / lam == z
            misprints += a + (lam / mu) * b + (lam / mu) * c != x + y / mu
            walks += 1
    assert misprints > 0
    return patterns, walks


def check_rows(rows, slopes):
    # Rows may have been restricted to any subset.
    if not rows:
        return 0
    groups = defaultdict(list)
    for x, y, z in rows:
        groups[2*x+y, x+z].append((x, y, z))
    keys = set()
    for part in groups.values():
        for (x, y, z), (u, v, w) in product(part, repeat=2):
            h, s = y-z, u+v
            assert (h, x, s) not in keys
            keys.add((h, x, s))
            assert s-x-h == w
            assert slopes[w] == u and v == s-u
            assert 2*u+v-2*x == y and u+w-x == z
    a = {x for x, y, z in rows}
    b = {x+t for x, y, z in rows for t in (y,z)}
    c = {2*x+y for x, y, z in rows}
    hs = {y-z for x, y, z in rows}
    assert len(rows)**2 <= len(groups)*len(keys)
    assert len(keys) <= len(hs)*len(a)*len(b)
    assert len(groups) <= len(c)*len(b)
    images = {q: {x+q*t for x, y, z in rows for t in (y,z)}
              for q in (-3, -1, 1, 2)}
    budget = sum(len(S)**2 for S in images.values())
    d = {h: max(len(S & {a+q*h for a in S}) for q, S in images.items())
         for h in hs}
    assert sum(d.values()) <= budget
    for q in images:
        for h in hs:
            assert len({x+q*y for x,y,z in rows if y-z == h}) <= d[h]
    return len(keys)


def audit():
    patterns, walks = interpolation()
    count = collisions = 0
    for intercepts in product((-1, 0, 1), repeat=6):
        slopes = dict(zip(range(-3,3), intercepts))
        rows = [(x,y,z) for y,x in slopes.items() for z,x0 in slopes.items() if x0 == x]
        for W in (rows, rows[1::2], [r for r in rows if r[1] > r[2]]):
            collisions += check_rows(W, slopes)
            count += 1
    exps = [Q(2)]
    for _ in range(12):
        previous = exps[-1]
        a = 2 - 1 / (7*previous - 5)
        assert (7*previous - 5)*a == 14*previous - 11
        assert a < previous and 7*a*a - 19*a + 11 > 0 and a > Q(19,14)
        exps.append(a)
    assert exps[1:3] == [Q(17,9), Q(139,74)]
    assert 1 - 1/exps[-1] < Q(467278,1000000)
    print(f"PASS {patterns} configurations, {walks} walks, {count} row lists, "
          f"{collisions} ordered collisions and 12 exact exponents")
    print("PASS detected incorrect sign in the interpolation formula")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled")
    audit()
