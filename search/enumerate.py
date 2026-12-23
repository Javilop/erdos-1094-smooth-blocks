#!/usr/bin/env python3
"""Section 7 reference enumerator for Erdős #1094. Standard library only.

This implements a proof of an asymptotic bound. The numerical thresholds
for an improved radius are far beyond practical computation.
"""
import argparse
from bisect import bisect_right
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, lcm, prod


def ceildiv(x, y):
    return -(-x // y)


def last(n, ok):
    """Last true index for a decreasing predicate on 1..n, or zero."""
    lo, hi = 0, n + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if ok(mid):
            lo = mid
        else:
            hi = mid
    return lo


def root(n, d):
    return last(1 << ceildiv(n.bit_length(), d), lambda u: u**d <= n)


def primes(n):
    flags = bytearray(b'\x01') * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            for i in range(p*p, n + 1, p):
                flags[i] = 0
    return [p for p in range(2, n + 1) if flags[p]]


def powers(p, k):
    v = p
    while v <= k:
        yield v
        v *= p


def lift_step(k, P, H, F, t, ps):
    """Test the z_u intervals with M = k/P, without rounding M."""
    scale = H
    for _ in range(3*t + 1):
        scale *= F
        upper = min(k // (7*P), (P-1) // 10, k // 300) // scale
        i = bisect_right(ps, upper)
        if i == 0:
            return False
        z = ps[i-1]
        if z <= 10*H or 8*P*scale*z < k or z**3 * P**2 <= k**2:
            return False
    return True


def extend(k, t, s, Q, ps):
    """Here and below delta = s/(2k). Return A or signal fallback."""
    big = primes(10*k)
    H = next((h for h in range(2, k+1) if s*h > 8*k and
              7*s*h > 720*k*(bisect_right(big, 10*h) + t + 3)), None)
    if H is None:
        return None
    F = lcm(*range(1, 10*H + 1))
    while 2*(Q+1) <= k and lift_step(k, Q+1, H, F, t, ps):
        Q += 1
    i = bisect_right(ps, 2*k // Q)
    if i+1 >= len(ps) or ps[i]*ps[i+1] > k:
        return None
    A = max(3, ps[i]*ps[i+1], ceildiv(k, Q), ceildiv(2*k, s))
    if A**3 > k or k*k <= (k+A)*A*A or Q**5 < k:
        return None
    return A


def triples(k, D, ps):
    # The other two primes can exceed k.
    large = {q for q in primes(k + 2*D) if q*q > k}
    return sum(any(h and p+h in large and p+2*h in large
                   for h in range(-D, D+1)) for p in ps if p in large)


def shared(k, b, t, ps):
    cut = bisect_right(ps, max(isqrt(k), k//b))
    small = [p for p in ps if b*b < p and p**5 <= k]
    count = 0
    for W in range(1, 2*k+1):
        use = [p for p in small if W % p]
        if not use:
            return len(ps) + t
        for sign in (-1, 1):
            count = max(count, sum(all((W + sign*q) % p for p in use)
                                   for q in ps[cut:]))
    return cut + t + count


def mismatches(k, b, t, A, indices, ps, pp):
    E = 0
    for _ in range(A-2):
        F = (A+2)*(E+2*A+3)
        E += F + A*t*(F+2*A+3) + F + A + 1
        if E > k:
            return len(ps)
    D = max(A, isqrt(b**3 - 1) + 1)
    E1 = E + triples(k, D, ps) + ceildiv(E*k, D)
    E2 = shared(k, b, t, ps)
    if max(E1, E2) > k:
        return len(ps)
    Z2 = prod(p for p, v in pp if p != v)
    factor = 2 * k**(E1+E2) * Z2
    distance = 0
    for i in indices:
        G = prod(p for p in ps if p <= min(i, k//2))
        P = prod(p for p in ps if p > max(i-1, k-i))
        ell = last(k, lambda d: (k//2 + 1)**d * G <= factor*P)
        distance = max(distance, ell)
    return E2 + distance


def trial(k, j, b, ps, pp):
    h = k // j
    R0 = isqrt(k-1) + 1 + ceildiv(2*h, k.bit_length()-1)
    # After taking v-th roots, every factor on the right is nonincreasing.
    t = last(k, lambda v: 1 << (h*v) <= prod(
        p**min(v, k//w) for p, w in pp))
    indices = [i for i in range(1, k+1) if k*comb(k-1, i-1) >= 1 << h]
    if not t or not indices:
        return min(R0, len(ps))
    s = min(min(i-1, k-i) for i in indices)
    y = root(k, 20*(t+1))
    d0, d1 = (2*y)**t, 4*(t+1)*b
    Q0, Q1 = k//(3*d0), k//(3*d1)
    Q = min(Q0, Q1)
    if (s == 0 or 240*max(d0, d1) >= s or d1 > Q0 or Q < 300 or
            prod(p for p in ps if p <= d1) <= (2*k)**t or
            lcm(*range(1, Q+1)) <= 4*k):
        return len(ps)
    probe = [p for p in ps if y < p <= 2*y]
    if any(not any(k//p == (i-1)//p + (k-i)//p for p in probe) for i in indices):
        return len(ps)
    A = extend(k, t, s, Q1, ps)
    if A is None:
        return len(ps)
    return min(len(ps), max(R0, mismatches(k, b, t, A, indices, ps, pp)))


def radius(k, ps):
    if k < 300:
        return len(ps)
    b = (k-1).bit_length()
    pp = [(p, v) for p in ps for v in powers(p, k)]
    return min(trial(k, j, b, ps, pp) for j in range(2, b+1))


def aks(n):
    """Deterministic AKS with upper bounds on log2(n) and sqrt(phi(r))."""
    if n < 2:
        return False
    L = (n-1).bit_length()
    if any(root(n, d)**d == n for d in range(2, L+1)):
        return False
    r = 2
    while r < n:
        if gcd(r, n) > 1:
            return False
        residue = 1
        for _ in range(L*L):
            residue = residue*n % r
            if residue == 1:
                break
        else:
            break  # multiplicative order exceeds L squared
        r += 1
    if r >= n:
        return True

    def times(f, g):
        # Coefficients in (Z/nZ)[X]/(X^r-1).
        out = [0]*r
        for i, u in enumerate(f):
            if u:
                for j, v in enumerate(g):
                    out[(i+j) % r] += u*v
        return [v % n for v in out]

    for a in range(1, L*(isqrt(r-1)+1) + 1):
        poly = [a % n, 1] + [0]*(r-2)
        acc = [1] + [0]*(r-1)
        for digit in bin(n)[2:]:
            acc = times(acc, acc)
            if digit == '1':
                acc = times(acc, poly)
        target = [a % n] + [0]*(r-1)
        target[n % r] += 1  # gcd(n,r) = 1, so this is not the constant term
        if acc != target:
            return False
    return True


def prime(n):
    # A fixed finite shortcut for small inputs. AKS is extremely slow.
    if n < 1 << 40:
        return n > 1 and all(n % v for v in range(2, isqrt(n)+1))
    return aks(n)


def passes(n, k, ps, target):
    removed = 1
    residues = []
    for x in range(n-k+1, n+1):
        for p in ps:
            while x % p == 0:
                x //= p
                removed *= p
        if target % removed or 1 < x <= n//k:
            return False
        if x > 1:
            residues.append(x)
    return removed == target and all(prime(x) for x in residues)


def candidates(k, ps, R):
    choices = {p: tuple(powers(p, k)) for p in ps}
    if R == len(ps):
        # The empty interval already generates every support exactly once.
        for factors in product(*[(1,) + choices[p] for p in ps]):
            yield prod(factors)
        return
    for start in range(len(ps)+1):
        tail = set(ps[start:])
        for size in range(R+1):
            for changes in combinations(ps, size):
                support = sorted(tail.symmetric_difference(changes))
                for factors in product(*(choices[p] for p in support)):
                    yield prod(factors)


def search(k, allow_large=False, radius_only=False):
    if k < 1:
        raise ValueError("k must be a positive integer")
    if k > (1024 if radius_only else 28) and not allow_large:
        raise ValueError("large job refused. Use --allow-large only with a resource plan")
    ps = primes(k)
    R = radius(k, ps)
    if radius_only:
        return R, None
    if k == 1:
        return R, []
    small = prod(ps)
    result = {n for n in range(2*k, k*k+1) if gcd(comb(n, k), small) == 1}
    target = factorial(k)
    for x in candidates(k, ps, R):
        for n in range(max(k*k+1, x), x+k):
            if passes(n, k, ps, target):
                result.add(n)
    return R, sorted(result)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("k", type=int)
    cli.add_argument("--radius-only", action="store_true", help="skip enumeration")
    cli.add_argument("--allow-large", action="store_true",
                     help="lift the safety cap of k=28 (1024 for radius only)")
    args = cli.parse_args()
    try:
        R, values = search(args.k, args.allow_large, args.radius_only)
    except ValueError as exc:
        cli.error(str(exc))
    print("k =", args.k, "radius =", R)
    if values is not None:
        print("exceptional n =", values)
