# Counting arrows in one layer

Run `python3 verify.py` with the official Lean 4.36.0 binaries (including
`leanchecker`) on PATH. The script uses a single Lean thread, builds the
sources in a fresh directory, checks the five signatures in
`LayerAudit.lean`, audits their axiom reports, tests five altered types,
and requests a fresh kernel replay. The only external import is `Init`.
Use `--show-controls` to print the deliberate errors. Each altered type
must fail at its own declaration.

## Hypotheses and scope

`Blocks.Layer.Data` has a list of distinct retained sources, a list of
holes, an upper endpoint U, a nonnegative integer a and a map q. Sources
are natural numbers at most U. Their images are distinct and satisfy
q(p) ≤ p+a. Every image at most U must be a retained source or a listed
hole. Write m for the length of the holes list. No primality is assumed.

* `Data.spare` bounds by m+a the number of distinct eligible slots at
  most b ≤ U missed by every retained source at most b. At b = U this
  counts all unused slots.
* `Data.cut` bounds the number of arrows with q(p) ≤ b < p by m+a
  at every integer cut b.
* `Data.position` bounds by m+2a+1 the number of p with
  W = q(p) + hp. Set h = j−1 in the paper. Downward arrows cross
  b = floor(W/j). In all other cases b−a ≤ p ≤ b.
* `Data.movement` sums these cuts, giving
  ∑ max(0,p−q(p)) ≤ U(m+a).
* `labels` concerns the quotients N+1,…,N+M. If a positive label u(j)
  is at most j and is divisible by each d ≤ M dividing N+j, then u(i) = i
  throughout the block.

The formalization covers these finite lemmas. The application to primes
needs the arithmetic hypotheses and the induction over layers proved in
the paper. The analytic sieve and the asymptotic statements are outside
the scope of this check.
