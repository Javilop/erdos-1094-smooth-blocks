# Independent arithmetic checks for Erdős #1094

Run `python3 verify.py --negative` in this directory with Python 3.9 or later.
Only the standard library is needed. The test is deterministic. A successful
run ends with `PASS`. Omit `--negative` to skip the five negative controls.

The [original question](https://www.erdosproblems.com/1094) uses positive
integers with 2k ≤ n and a strict threshold max(k, n/k) for the least
prime factor of the binomial coefficient. The tests use exact integers.
They do not read external files or rely on Lean.

* **Binomials.** Compare the direct prime criterion with smooth-part
  cancellation and the residual prime test for 1 ≤ k ≤ 48, 2k ≤ n ≤ 2048.
  Among 96,000 pairs, 4,242 avoid all prime divisors ≤ k. For these the
  program checks 33,382 prime-power residues, the two local divisibility
  bounds and 63 occurrences of smooth entries. The 14 exceptions in the
  rectangle agree with the list in the question.
* **Projection.** For 2 ≤ k ≤ 32 and 0 ≤ B ≤ 256, test each d ≤ k that
  misses all entries of B+1,…,B+k whose k-smooth part exceeds k. This
  local condition suffices for the projected block. Check both signs,
  the permutation, and all shifts 0, 1, 2. There are 6,867 such divisors
  across 7,967 blocks, including 5,730 in blocks with an oversized part.
  For 22 blocks at least one tested modulus exceeds the comparison cutoff.
  The small inputs are finite tests of the congruence, independent of the
  asymptotic threshold in the paper.
* **Constructed inputs.** Starts built by congruences for 60 ≤ k ≤ 360
  force the respective shifts in 301, 55 and 2 examples. The last two
  have k = 81 and 357. There are 1,335 comparisons with projected starts.
* **Truncation and translation.** Test 23,575 blocks with 2 ≤ K ≤ 24
  and starts 0 through 1024. Of the 432 passing the prime-dependent
  truncation, 86 originally have an oversized smooth part. Construct a
  positive translation by CRT and verify every translated smooth label.
* **Short band.** Test the local step with 1 ≤ j ≤ 80, e = gj, e dividing
  T, V = T − eb and T/40 < V < T/20. The script constructs Y divisible
  by lcm(1,…,P−1) with b dividing Y+T. Of 5,280 indices, 220 are charged
  to large prime powers and 5,060 give the claimed large smooth divisor
  for k = T. The sample includes 240 cases with b = 97² and 14 groups
  with several indices for the same T. These inputs test local hypotheses
  only. They need not arise from exceptional binomial coefficients.
* **Central multiple.** For 2 ≤ k ≤ 32 and n > k², enumerate D using
  k | D and D | gcd(k·binom(k−1,r), lcm(1,…,k)), where n = D+r and
  0 ≤ r < k. Apply the final test by exact trial division to the
  candidates surviving cancellation. Of 26,394 candidates only (62,6)
  passes. This check bypasses the asymptotic pruning rules.

The five controls require rejection of zero, an invalid projected count,
an irregular block, an insufficient cap K+1 for the translation of
64,…,69, and an attempt to omit shift 2. These finite checks prove no
asymptotic estimate and do not resolve the unrestricted problem.

## Vertical pairs in Section 8

Run `python3 -B checks/vertical.py` at the repository root. The script tests
the interpolation identity on 5,022 walks in 62 configurations, detects
a sign change, checks 22,955 ordered collisions over 2,187 lists of rows,
and computes the first twelve updates of the exponent as exact fractions.
These tests illustrate the counts for small inputs. The general collision
bound and the charging argument are in [Lean](../formal/vertical/README.md).
