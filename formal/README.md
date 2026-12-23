# Finite arithmetic in the projection and proportional-lift arguments

Run the following command with the official Lean 4.36.0 binaries (including
`leanchecker`) on PATH and Python 3 available.

    python3 verify.py

The checker builds all four files in a clean temporary directory, with
one Lean thread and warnings treated as errors. It checks 14 statement
types, inspects their axiom reports, requires rejection of 14 altered
types (one per statement), and replays the originals with a fresh kernel.
Use the option `--show-controls` to see the deliberate type errors.
These controls test that the supplied proof terms match the displayed
statements. They do not prove that every altered statement is false.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
The only toolchain import is `Init`. No mathlib, external oracle or native decision procedure is required.

## What the proof covers

* `Projection.lean` works on signed blocks N+1,...,N+K.
  `Bounded x K` says any product of two positive integers at most K
  dividing x is at most K. This follows from the smooth-part hypothesis
  in the article. `SafeMultiples N K d` requires it only on multiples
  of d. From these data `exactLength` proves the exact count by floor
  differences and `quotient` proves regularity of the divided block.
  `liftAnchor` transfers one congruence, including the remainder for
  negative N. `oneAnchor` proves uniqueness of orientation and shift
  given a common modulus greater than 3k.
* `Lift.lean` treats the finite contradiction in the proportional lift.
  `Blocks.Data` lists the assumptions on the signed anchor Y, the block
  Y+a+1,...,Y+a+k, the witness Y+T, its divisor b, the alignment cutoff P,
  and the parameters g and J. `Atom` is the elementary divisor definition
  of primality. For V = T - gjb in the strict strip T/40 < V < T/20,
  `valueBounds` proves the required inequalities. If V divides Y,
  `oversized` proves that Y+V violates the smooth bound. Otherwise `charge`
  derives an obstructing prime of gj. Minimal positive divisors missing
  from Y with the same prime base coincide by `sameHole`. Such a prime
  can exclude at most one candidate index. `count` proves the joint bound
  on the number of indices using the lists R of possible primes and S of
  exceptional labels. `proportional` handles both strict endpoints by
  explicitly constructing enough indices. Finally `ratio` proves

      7 H T ≤ 360 k (length R + length S + 1)

  under J = 10H, 7gHP ≤ k ≤ 8gHP, and the indicated supply of divisors
  gj of T coprime to b, together with the hypotheses of `Blocks.Data`
  and the coverage properties `Factors` and `Exceptions`. The latter
  allow the lists to overestimate their respective sets.
* `Gap.lean` proves the discrete pair count in the short-projection gap.
  `onePosition` uses the universal common-multiple property for 1,...,Q.
  `twice` and `onePrime` provide a pair of exceptions for each prime
  missed by both anchors and rule out competing primes on that pair.
  `missedBound` gives at most t(t-1)/2 such primes among t exceptions.
  Its hypotheses include the free-projection implication, separation
  below k, and p² > k for each prime being counted.
* `Audit.lean` repeats the 14 target signatures separately and prints
  their axiom dependencies.

The passage from the original binomial condition to the hypotheses, the
regular-block classification, the extraction of the witnesses and the
asymptotic and sieve estimates are written arguments in the paper. These
files do not formalize the whole article or the conjecture.

The two other modules, [layer](layer/README.md) and [vertical](vertical/README.md), have separate checks and imports. All three are run by the public workflow.
