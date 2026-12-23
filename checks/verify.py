#!/usr/bin/env python3
"""Independent finite regression tests for the smooth-block arguments."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, factorial, gcd, isqrt, lcm, prod


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def primes_up_to(n):
    prime = [False, False] + [True] * (n - 1)
    for p in range(2, isqrt(n) + 1):
        if prime[p]:
            for j in range(p * p, n + 1, p):
                prime[j] = False
    return prime


N = 2048
PRIME = primes_up_to(N)
PRIMORIAL = [1]
LCM = [1]
for i in range(1, N + 1):
    PRIMORIAL.append(PRIMORIAL[-1] * (i if PRIME[i] else 1))
    LCM.append(lcm(LCM[-1], i))

# The fourteen pairs listed in the problem statement. Only the finite
# rectangle specified below is checked. No extrapolation is made.
LISTED = {(7, 3), (13, 4), (23, 5), (14, 4), (44, 8), (46, 10),
          (47, 10), (47, 11), (62, 6), (74, 10), (94, 10), (95, 10),
          (241, 16), (284, 28)}


def smooth(x, k):
    """The entire k-smooth part, not just gcd(x, lcm(1,...,k))."""
    x = abs(x)
    check(x > 0, "zero entry")
    v = x
    while True:
        d = gcd(v, PRIMORIAL[k])
        if d == 1:
            return x // v
        v //= d


def check_binomials():
    total = good = smooth_positions = digit_checks = 0
    exceptional = set()
    for k in range(1, 49):
        parts = [0] + [smooth(v, k) for v in range(1, N + 1)]
        powers = []
        for p in range(2, k + 1):
            if PRIME[p]:
                q = p
                while q <= N:
                    powers.append(q)
                    q *= p
        for n in range(2*k, N + 1):
            total += 1
            choose = comb(n, k)
            bound = max(k, n // k)
            direct = gcd(choose, PRIMORIAL[bound]) == 1
            no_small = gcd(choose, PRIMORIAL[k]) == 1
            entries = range(n-k+1, n+1)
            labels = parts[n-k+1:n+1]
            check(no_small == (prod(labels) == factorial(k)), "product", n, k)
            if no_small:
                good += 1
                for q in powers:
                    check(n % q >= k % q, "digit", n, k, q)
                    digit_checks += 1
                for x, u in zip(entries, labels):
                    check(LCM[k] % u == 0, "power bound", n, k, x, u)
                    check(k * comb(k-1, n-x) % u == 0, "local bound", n, k, x)
                    smooth_positions += (x == u)
            split = no_small and all(
                x == u or (PRIME[x // u] and x // u > bound)
                for x, u in zip(entries, labels))
            check(split == direct, "residual factor", n, k)
            if direct:
                exceptional.add((n, k))
                if n > k*k:
                    D = k * (n // k)
                    check(parts[D] == D, "central multiple", n, k)
                    check(all(x == u or u < k for x, u in zip(entries, labels)),
                          "cofactor", n, k)
    check(exceptional == LISTED, "disagreement", exceptional ^ LISTED)
    return total, good, digit_checks, smooth_positions, len(exceptional)


def starts(b, k):
    return b, -b-k-1


def aligned(b, k):
    return [(v, h) for v in starts(b, k) for h in range(3)
            if (v-h) % LCM[k // 3] == 0]


@lru_cache(maxsize=16384)
def regular(b, k):
    """Return all permitted signed starts and shifts, after direct checks."""
    labels = [smooth(b+j, k) for j in range(1, k+1)]
    check(max(labels) <= k, "irregular", b, k)
    check(sorted(labels) == list(range(1, k+1)), "permutation", b, k)
    choices = aligned(b, k)
    check(choices, "orientation", b, k)
    return choices


def project(b, k, d):
    u = k // d
    z = b // d
    check((b+k)//d - z == u, "projected count", b, k, d)
    check((-b-k-1)//d == -z-u-1, "projected reversal", b, k, d)
    for v, h in regular(z, u):
        a = b if v == z else -b-k-1
        check(a // d == v, "signed start", b, k, d)
        shift = d*h + a%d
        check(0 <= shift < 3*d and (a-shift) % (d*LCM[u//3]) == 0,
              "lifted shift", b, k, d)
        yield a-shift


def check_projections():
    blocks = free = mixed = anchors = 0
    for k in range(2, 33):
        labels = [0] + [smooth(x, k) for x in range(1, 256+k+1)]
        for b in range(257):
            blocks += 1
            # This tests the projection on arbitrary blocks. No primality
            # assumption on a binomial coefficient is needed.
            bad = [x for x in range(b+1, b+k+1) if labels[x] > k]
            shared = set()
            for d in range(1, k+1):
                if any(x % d == 0 for x in bad):
                    continue
                free += 1
                mixed += bool(bad)
                for y in project(b, k, d):
                    if LCM[(k // d)//3] > 3*k and 3*d <= k:
                        shared.add(y)
                list(project(-b-k-1, k, d))
            check(len(shared) <= 1, "inconsistent anchors", b, k)
            anchors += bool(shared)
    return blocks, free, mixed, anchors


def constructed_blocks():
    """Large starts of each shift type, made directly by congruences."""
    for k in range(60, 361):
        # The squared lcm makes the valuations agree on 1,...,k.
        m = LCM[k]**2
        yield m, k, 0
        if PRIME[k+1]:
            yield m+1, k, 1
        p = (k+1)//2
        if k % 12 == 9 and all(PRIME[a] for a in (p, p+2, k+2)):
            # Swap the primes p, p+2 and change the slot 2p to 2.
            # The other natural labels are unchanged.
            base = m // (p*(p+2))**2
            y = base * (-2 * pow(base, -1, p*p) % (p*p))
            base *= p*p
            y += base * ((2-y) * pow(base, -1, (p+2)**2) % (p+2)**2)
            yield y+2, k, 2


def check_constructed():
    shifts = Counter()
    lifts = 0
    for b, k, h in constructed_blocks():
        choices = regular(b, k)
        check(choices == [(b, h)], "forced shift", k, h)
        check(regular(-b-k-1, k) == [(b, h)], "reversed shift", k, h)
        shifts[h] += 1
        for d in (2, 3, 5, 7, 11):
            ys = list(project(b, k, d))
            if LCM[(k//d)//3] > 3*k and 3*d <= k:
                check(ys == [b-h], "constructed common anchor", k, h, d)
                lifts += 1
    check(set(shifts) == {0, 1, 2}, "missing shift")
    return shifts[0], shifts[1], shifts[2], lifts


def translation(b, k):
    """Choose a multiplier of L(k) by successive CRT lifts."""
    m, t, step = LCM[k], 0, 1
    for p in range(2, k+1):
        if not PRIME[p]:
            continue
        w = p
        while w*p <= k:
            w *= p
        check((b+k)//w - b//w < p, "too many multiples", b, k, p)
        for _ in range(p):
            first = b + t*m
            if (first+k)//(p*w) == first//(p*w):
                break
            t += step
        else:
            raise AssertionError(("CRT", b, k, p))
        step *= p
    return b + (t+step)*m


def check_truncations():
    tested = passed = repaired = 0
    for k in range(2, 25):
        cap = 1
        for p in range(2, k+2):
            if PRIME[p]:
                upper = max(k+1, k*p//(p-1))
                w = 1
                while w*p <= upper:
                    w *= p
                cap *= w
        for b in range(1025):
            tested += 1
            if any(gcd(x, cap) > k for x in range(b+1, b+k+1)):
                continue
            passed += 1
            c = translation(b, k)
            check(c > b and (c-b) % LCM[k] == 0, "translation", b, k)
            repaired += any(smooth(b+j, k) > k for j in range(1, k+1))
            for j in range(1, k+1):
                check(smooth(c+j, k) == gcd(b+j, LCM[k]), "translated label", b, k, j)
            regular(c, k)
    check(repaired, "no nontrivial translation")
    return tested, passed, repaired


def check_band():
    """Local lift test. Group only indices j with gj dividing T."""
    total = killed = kept = squares = simultaneous = 0
    for P, g, ell, b in [(97, 1, p, p) for p in (97, 127, 193, 401, 853)] + [
            (577, 7, 613, 613), (1151, 1, 97, 97**2)]:
        check(PRIME[P] and PRIME[ell] and P <= b <= 9*P and 80*g < P)
        # V/e = r and T = e(b+r). The open band is 19r < b < 39r.
        groups = defaultdict(list)
        for j in range(1, 81):
            for r in range(b//39+1, (b-1)//19+1):
                groups[g*j*(b+r)].append(j)
        m = LCM[P-1]
        h = gcd(m, b)
        for T, indices in groups.items():
            if T % h or T % b == 0:
                continue
            # Construct a signed Y with all smaller powers aligned.
            s = ((-T//h) * pow(m//h, -1, b//h)) % (b//h)
            if s % P == 0:
                s += b//h
            Y = m*s
            check(Y % P and Y % b and (Y+T) % b == 0, "alignment", P, b, T)
            simultaneous += len(indices) > 1
            lost = set()
            for j in indices:
                total += 1
                squares += (b != ell)
                e = g*j
                V = T - e*b
                check(20*V < T < 40*V and V % e == 0 and V//e < P)
                bad = []
                z = V
                p = 2
                while p*p <= z:
                    w = 1
                    while z % p == 0:
                        z //= p
                        w *= p
                    if w >= P:
                        bad.append(p)
                    p += 1
                if z >= P:
                    bad.append(z)
                if bad:
                    for q in bad:
                        check(e % q == 0 and q not in lost, "repeated charge", q, T, j)
                        lost.add(q)
                    killed += 1
                else:
                    # k = T is a local choice. In particular ell*V > k.
                    check(Y % V == 0 and (Y+V) % b == 0 and V % b != 0)
                    check(lcm(b, V) >= ell*V > T, "large smooth divisor", b, T, V)
                    kept += 1
    check(min(killed, kept, squares, simultaneous) > 0, "insufficient band coverage")
    return total, killed, kept, squares, simultaneous


def check_central_candidates():
    """Enumerate D by divisibility only, before any asymptotic pruning."""
    count = 0
    large = set()
    for k in range(2, 33):
        for r in range(k):
            # gcd(B_r,L(k)) / k gives exactly the possible multipliers.
            a = gcd(k*comb(k-1, r), LCM[k]) // k
            divisors = [1]
            for p in range(2, k+1):
                if a % p:
                    continue
                prev = divisors[:]
                while a % p == 0:
                    a //= p
                    prev = [p*i for i in prev]
                    divisors.extend(prev)
            check(a == 1, "divisor generation")
            for h in divisors:
                n = k*h+r
                if n <= k*k:
                    continue
                count += 1
                entries = range(n-k+1, n+1)
                parts = [smooth(x, k) for x in entries]
                if prod(parts) != factorial(k):
                    continue
                residuals = [x//u for x, u in zip(entries, parts)]
                if all(t == 1 or (t > h and all(t % i for i in range(2, isqrt(t)+1)))
                       for t in residuals):
                    large.add((n, k))
    check(large == {(n, k) for n, k in LISTED if 2 <= k <= 32 and n > k*k},
          "large candidates", large)
    return count, len(large)


def negatives():
    def reject(tag, trial):
        try:
            trial()
        except AssertionError as err:
            if err.args[0][0] != tag:
                raise
            print("REJECTED", tag)
            return
        raise AssertionError(("mutation survived", tag))

    reject("zero entry", lambda: smooth(0, 7))
    reject("projected count", lambda: list(project(1, 3, 2)))
    reject("irregular", lambda: regular(1, 3))
    # Capping only at K+1 passes these gcd tests but blocks CRT repair.
    check(all(gcd(x, LCM[7]) <= 6 for x in range(64, 70)))
    reject("too many multiples", lambda: translation(63, 6))
    b, k, _ = next(case for case in constructed_blocks() if case[2] == 2)
    reject("shifts restricted to 0 or 1",
           lambda: check(any(h < 2 for _, h in regular(b, k)), "shifts restricted to 0 or 1"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative", action="store_true", help="also run falsification tests")
    args = parser.parse_args()
    print("pairs, good, digit checks, smooth entries, exceptional:", *check_binomials())
    print("blocks, free divisors, free in mixed, anchored:", *check_projections())
    print("shifts 0, 1, 2, common lifts:", *check_constructed())
    print("truncations, passed, repaired:", *check_truncations())
    print("band indices, charged, retained, square b, multi-index groups:", *check_band())
    print("large central candidates, accepted:", *check_central_candidates())
    if args.negative:
        negatives()
    print("PASS")
