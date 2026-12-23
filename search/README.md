# Reference enumeration for Section 7

Use Python 3.9 or later. No third-party packages are needed.

    python3 enumerate.py 6
    python3 enumerate.py 300 --radius-only
    python3 test_enumerate.py -v

The first command prints radius 3 and the single exceptional value 62.
The second prints radius 62, the number of primes through 300. It does
not search for exceptions. The default limits are k = 28 for a search
and k = 1024 for the radius alone. The flag `--allow-large` lifts the
corresponding guard. Large inputs may require prohibitive time or memory.

## How to read the implementation

* `trial` uses s = 2kδ and integer comparisons. For the upper bound on t
  it takes the last admissible v by binary search. After v-th roots,
  each factor on the right is nonincreasing.
* `extend` and `lift_step` implement the fixed-prime probes. For each
  interval the upper bound on d is the minimum of floor(k/(7P)),
  floor((P−1)/10) and floor(k/300). A failed extension keeps the
  previous Q. A failed prerequisite for a trial gives radius π(k).
* `mismatches` computes the recurrence and the two finite counts.
  The prime triples may use primes above k. The final products and
  exponent bounds use integer arithmetic throughout.
* `candidates` changes the supports of terminal intervals of primes.
  At full radius the empty interval already produces all supports,
  so one Cartesian product lists all divisors of lcm(1,…,k) once.
  Each such x gives the possible n from x through x+k−1, restricted to
  n > k². The range 2k ≤ n ≤ k² is tested separately.
* `passes` checks smooth-part cancellation. Residual primality uses trial
  division below a fixed threshold of 2⁴⁰ and deterministic AKS above it.
  The directly coded polynomial congruences are slow. The AKS test uses
  ceil(log₂ n) and ceil(√r) as upper bounds for log₂ n and √φ(r).

## What the tests cover

The tests recover the 14 listed exceptions over **all n for 1 ≤ k ≤ 28**
using the paper's divisibility reduction. They compare the cancellation
test with direct binomial coefficients, check the candidate generator
against independently scored divisors, and exercise primality, the input
guard and the fallback. The interval and mismatch tests use synthetic
parameters to check those calculations separately.

The thresholds in the proof are impractical. The small searches use the
full radius. No run here demonstrates a numerical speedup, a successful
large-scale lift, or a classification for unbounded k. Correctness for
general k and the asymptotic complexity are mathematical statements in
the paper.
