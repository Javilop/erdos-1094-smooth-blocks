"""Small deterministic tests. No external files or software are needed."""
import unittest
from math import comb, gcd, isqrt, lcm, prod

import enumerate as E


class Enumeration(unittest.TestCase):
    def test_known_pairs(self):
        found = {(n, k) for k in range(1, 29) for n in E.search(k)[1]}
        self.assertEqual(found, {(7, 3), (13, 4), (14, 4), (23, 5), (44, 8),
                                 (46, 10), (47, 10), (47, 11), (62, 6), (74, 10),
                                 (94, 10), (95, 10), (241, 16), (284, 28)})

    def test_support_toggles(self):
        # Directly score every divisor against all terminal prime intervals.
        k = 10
        ps = E.primes(k)
        M = lcm(*range(1, k+1))
        costs = {}
        for x in range(1, M+1):
            if M % x == 0:
                costs[x] = min(sum((x % p == 0) != (p > i) for p in ps)
                               for i in range(k+1))
        for R in range(len(ps)+1):
            self.assertEqual(set(E.candidates(k, ps, R)),
                             {x for x in costs if costs[x] <= R})

    def test_cancellation(self):
        for k in range(2, 14):
            ps = E.primes(k)
            for n in range(k*k+1, 301):
                direct = gcd(comb(n, k), prod(E.primes(n//k))) == 1
                self.assertEqual(E.passes(n, k, ps, prod(range(1, k+1))), direct)

    def test_roots_and_primality(self):
        for d in (2, 3, 10, 73):
            for t in (1, 3, 17):
                self.assertEqual(E.root(t**d - 1, d), t-1)
                self.assertEqual(E.root(t**d, d), t)
        self.assertTrue(E.aks(101))
        for n in (0, 1, 121, 561, 509*521):
            self.assertFalse(E.aks(n))
        self.assertFalse(E.prime((2**23 + 1)**2))

    def test_guard_and_radius(self):
        for k in (0, -1, 29, 10**50):
            with self.assertRaises(ValueError):
                E.search(k)
        with self.assertRaises(ValueError):
            E.search(1025, radius_only=True)
        for k, expected in ((299, 62), (300, 62), (1024, 172)):
            self.assertEqual(E.search(k, radius_only=True), (expected, None))

    def test_interval_search(self):
        # Synthetic scale F=2 tests integer endpoints independently of
        # the much larger H and F required in a successful extension.
        P = 100663296
        args = (3377699720527872, P, 2, 2, 1)
        ps = [149791, 299569, 599153, 1198363]
        self.assertTrue(all(E.prime(p) for p in ps))
        self.assertTrue(E.lift_step(*args, ps))
        self.assertFalse(E.lift_step(*args, ps[1:]))

    def test_mismatch_arithmetic(self):
        # Synthetic b=100 makes the full mismatch calculation reachable.
        k = 1000
        ps = E.primes(k)
        pp = [(p, v) for p in ps for v in E.powers(p, k)]
        indices = [330, 500, 700]
        # With A=3 and t=1 the single update gives E=256. Count triples
        # by choosing both endpoints, including endpoints above k.
        big = {n for n in range(isqrt(k)+1, 3*k+1) if E.prime(n)}
        c3 = sum(any(p != z and abs(p-z) <= 2*k and (p+z) % 2 == 0
                     and (p+z)//2 in big for z in big)
                 for p in ps if p in big)
        self.assertEqual(E.triples(k, k, ps), c3)
        E1, E2 = 512 + c3, len(ps)+1
        Z = lcm(*range(1, k+1)) // prod(ps)
        counts = []
        for i in indices:
            G = prod(p for p in ps if p <= min(i, k//2))
            P = prod(p for p in ps if p > max(i-1, k-i))
            limit = (2 * k**(E1+E2) * Z * P) // G
            d = 0
            while limit >= k//2 + 1 and d < k:
                limit //= k//2 + 1
                d += 1
            counts.append(d)
        self.assertEqual(E.mismatches(k, 100, 1, 3, indices, ps, pp), E2+max(counts))


if __name__ == "__main__":
    unittest.main()
