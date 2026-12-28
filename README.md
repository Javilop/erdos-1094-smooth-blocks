# Prime support and enumeration of exceptional binomial coefficients

Javi Lopez · 23 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Integer tests](checks/README.md) · [Reference search](search/README.md) · [Lean 4 proofs](formal/README.md) · [Cut argument](formal/layer/README.md) · [Vertical pairs](formal/vertical/README.md) · [Public verification](https://github.com/Javilop/erdos-1094-smooth-blocks/actions)

This is a **partial result** on [Erdős #1094](https://erdosproblemaday.com/problem/1094). An exceptional pair has positive integers $n \ge 2k$ and every prime factor of $\binom nk$ exceeds $\max(k,n/k)$. The known pair $(62,6)$ is one example. The theorems below allow an infinite exceptional set.

## What changes in the search

Look at the row of $k$ consecutive integers ending at $n$. An entry is smooth if all its prime factors are at most $k$. At least one smooth entry has a particularly simple set of prime divisors. Start with all primes in a final interval up to $k$, then add or remove a vanishing fraction of the primes up to $k$. The paper turns this description into a radius that can be computed without knowing the starting point of an asymptotic estimate.

| Result | Scope |
| --- | --- |
| Theorem 1 | At most $X^{0.525+o(1)}$ exceptional pairs with $n\le X$, or $X^{0.52+o(1)}$ using [Li, Theorem 2](https://arxiv.org/abs/2308.04458v8). |
| Theorem 2 | For $\log n\ge ck$ with fixed $c>0$, a bounded shift of an endpoint is divisible by every positive integer through $k/A_c$. In particular $k$ is a bounded multiple of a prime power. |
| Theorem 3 and Corollary 1 | In the same range, the first smooth entry in the chosen orientation occurs at $\log n+o(k)$ from the shifted endpoint. Its prime divisors differ from the predicted interval in $o(k/\log k)$ places. The support description holds for all exceptions as $k$ grows, allowing the empty interval. |
| Theorem 4 | For any given $k$, enumerate all exceptional $n$ in $\exp(o(k/\log k))$ bit operations. This is an asymptotic guarantee. The finite bounds are deliberately conservative. |
| Theorem 5 | In the range $\log n\le k/(10^5\log^2 k)$, we prove $\log n\le k^{(3+\sqrt{53})/22+o(1)}$. This lowers the exponent from $8/17$ to approximately $0.467278$. |

[Theorem 5.3 of Samin Riasat's paper](https://arxiv.org/abs/2612.35241) bounds the count for $n>k^2$ by $O(X\exp(-c\sqrt{\log X}\log\log X))$. Theorem 5.2 there bounds the number of quotient candidates, a different quantity from the running time of any implementation. The counting argument in Section 1 of this paper is independent of the structural and algorithmic arguments.

The proof uses the classification of Erdős, Lacampagne and Selfridge. DotCSV's December 18 submissions on [the gap](https://erdosproblemaday.com/submission/fw9fpf), [the first smooth term](https://erdosproblemaday.com/submission/jpysnv) and [large deficiencies](https://erdosproblemaday.com/submission/hed84e) describe related projections and bounds. In particular the second note treats the location question when the deficiency is small and $\log n\le k/140$. The present proofs include the proportional extension of divisibility, a count of lost positions up to the first smooth term for every fixed $c>0$, and an effective passage to enumeration. The earlier bounds are credited in the paper.

Section 8 starts from DotCSV's six times and interpolated midpoint. The additional step is to fix a difference of slopes and reuse a projection bound at the remaining times. The recurrence for the affine exponent is $\alpha_0=2$, $\alpha_{r+1}=2-1/(7\alpha_r-5)$. Multiplying all coordinates by a common denominator allows integer checks of both double counts.

The [guide to Theorems 2–4](REVIEW-bdrwh3.md) explains the orientation, sieve and finite search. The [supplement to Theorem 5](TIMES-bdrwh3.md) gives a direct graph proof in place of the entropy estimate and specifies the subpower loss. [Lean](formal/vertical/Times.lean) proves the common choice of times from the finite size hypothesis. The number-theoretic and asymptotic arguments are written proofs.

## Reproduction

Use Python 3.11 or newer, Lean 4.36.0 with leanchecker, Poppler and either Tectonic or pdfLaTeX. The Lean files import only Init and the local modules.

```bash
sha256sum --check SHA256SUMS
python3 -B checks/verify.py --negative
python3 -B checks/vertical.py
python3 -B search/test_enumerate.py -v
(cd formal && python3 -B verify.py)
(cd formal/layer && python3 -B verify.py)
(cd formal/vertical && python3 -B verify.py)
bash checks/build.sh
```

On macOS use `shasum -a 256 -c SHA256SUMS` for the first command.

- The integer tests check 96,000 pairs directly, 6,867 projections, 432 translations and 5,280 indices in the proportional extension. They include five negative controls.
- The [reference implementation](search/enumerate.py) computes the radius and enumerates candidates from Section 7. Seven tests include full searches for $1 \le k \le 28$ and a check of the cancellation criterion against direct binomial coefficients. The small runs use the full radius. These known cases serve as regression tests. [Jarosz](https://isitsolved.com/journal/2611.00169) covers a larger finite range. The proof of the improved asymptotic bound is in the article.
- The [first Lean audit](formal/Audit.lean) checks 14 finite statements. The [layer audit](formal/layer/LayerAudit.lean) checks five more. The [vertical-pair audit](formal/vertical/VerticalAudit.lean) checks ten statements including the collision bound and the common list. The scripts test rejection of 29 changes of type, list the axioms used and replay the compiled modules with a fresh kernel. The auxiliary pair count in `Gap.lean` is separate from the proof of Theorem 4.
- The mathematical proofs in the article cover the number-theoretic hypotheses, the induction, the sieve estimates, the entropy argument, the iteration and the asymptotic complexity. The Lean files prove selected finite steps under explicit hypotheses. A green build does not verify the whole article.

## Attribution and licenses

Javi Lopez directed the project. OpenAI Codex (GPT-6) contributed extensively to the research, proof development, review, writing, software and formal checks. A separate AI review by Claude helped clarify the discard step in Section 6 and the standing hypotheses of Theorems 2 and 3. No independent human review is claimed.

[MIT](LICENSE) for original code and [CC BY 4.0](LICENSE-DATA) for the manuscript, notes and original data. Third-party work retains its own terms.
