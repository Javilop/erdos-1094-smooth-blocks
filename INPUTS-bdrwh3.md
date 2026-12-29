# Source map and a shorter list of inputs for #1094

This note accompanies [bdrwh3](https://erdosproblemaday.com/submission/bdrwh3) at [ce34fce](https://github.com/Javilop/erdos-1094-smooth-blocks/tree/ce34fceab08ca7ad4b3a7f062e6f124471c9a2c1). The paper, the proof of Theorem 5 in [TIMES-bdrwh3.md](TIMES-bdrwh3.md), and all Lean files stay unchanged. The last section gives an alternative to the uses of Konyagin. It proves only the weaker growth needed here.

## Where to check the cited statements

* **Erdős, Lacampagne and Selfridge (1988).** [Rényi archive](https://users.renyi.hu/~p_erdos/1988-26.pdf) and [ICM Warsaw](https://matwbn.icm.edu.pl/ksiazki/aa/aa49/aa4955.pdf). Their Theorem 1 is on p. 507, the list and Table 1 on pp. 508–509, and Theorem 2 on p. 511. These correspond to PDF pages 1, 2–3 and 5 at Rényi or 1–3 at ICM. The congruence in [§2](paper.tex#L193-L196) is a deduction. Orient by the flip. The ordinary shifts are $0,1,2$. A prime-power swap changes divisibility only at $p^a$, and $K<p^a+p^{a-1}$ gives $p^a>K/3$. In the double swap the large primes exceed $K/3$ and the even labels $2,2p$ agree at all prime powers up to $K/3$. The shift replaces a prime $K+1$ by $1$. For the $r$ family the displaced primes exceed $K/3$, while $K+1=2(6u-1)$ and $K+2$ is prime. Thus the tail $2,1$ also preserves these tests. For each prime power $b\le K/3$, take a position with $b\mid i+h$. The consecutive-integer property yields the congruence for the oriented start modulo $b$.
* **Sander (1993).** [Hannover copy, p. 226, Lemma 1](https://repo.uni-hannover.de/server/api/core/bitstreams/5c4a6a87-c5d9-445c-8fc1-07c8323829a0/content#page=2). In the notation of that lemma take $r=j_1=k=1$, $m_1=m$ a fixed positive integer and the large parameter $u$ in place of its $n$. With $e(y)=\exp(2\pi i y)$, for $2\le T\le u$ this gives
$$
\left|\sum_{p\le T} e(mu/p)\right|
\ll \left(T^{1-c(\log T/\log(mu))^2}+T^{3/2}u^{-1/2}+m^2 T^{5/6}\right)(\log(mu))^4
$$
for an absolute $c>0$. Conjugate for negative $m$. In [the marginal estimate](paper.tex#L243-L264), $u$ is comparable to the block length $k$, and $T$ equals $k^\alpha$ or $2k^\alpha$ with fixed $0<\alpha<1/5$. All three terms save a power of $T$ before the logarithmic factor.
* **Baker, Harman and Pintz (2001).** [Maryland copy, p. 562, last display](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31). The displayed lower bound on the number of primes in $(x,x+x^{0.525}]$ is $0.09x^{0.525}/\log x$ for sufficiently large $x$. This gives the count used in Theorem 1 at $x=k/2$.
* **Li, preprint, version 8.** [Theorem 2 and its table on PDF page 2](https://arxiv.org/pdf/2308.04458v8#page=2). Only the optional exponent $0.52+o(1)$ uses this result. Take $\theta=0.52$, $\alpha=\theta+\varepsilon<1$ and $x=k/2+2k^\alpha$. For large $k$ one has $x<k$ and $x-x^\alpha>k/2$. The lower constant in the first row exceeds $0.004$.

## Why the stronger growth estimate can be omitted

Fix any real $A>5/4$. For sufficiently large $k$ there is no integer $n$ in $[2k,k^A]$ with every prime factor of $\binom nk$ above $k$. We use only the cited Sander and Baker–Harman–Pintz estimates and standard prime number and equidistribution facts. This is a substitute for one input in the proof, with no claim of priority for the growth bound.

For such an $n$, Legendre's formula has only nonnegative summands. Thus for every prime $k/2<p\le 3k/4$ its first summand forces
$$
n\bmod p\ \ge\ k-p,\qquad \lbrace n/p\rbrace\ge k/p-1\ge 1/3 .
$$

**First range.** If $2k\le n\le k^{5/4}$, put $j=\lceil4n/(3k)\rceil$ and $y=n/j$. Then $6k/11<y\le 3k/4$ since $n\ge 2k$. Apply Baker–Harman–Pintz with $x=y-2k^{0.525}$. For large $k$ there is a prime $p$ with $k/2<x<p\le x+x^{0.525}<y$. Now
$$
 n\bmod p\le n-jp <2jk^{0.525}=O(k^{0.775})<k/4\le k-p,
$$
a contradiction.

**Second range.** Suppose $k^{5/4}<n\le k^A$. Use Sander's bound above with $u=n$ at $T=k/2$ and $T=3k/4$. For each fixed $m\ge1$ the logarithmic ratio is bounded below in terms of $A$ for large $k$. The second term is $O(k^{7/8})$ and the third is $O_m(k^{5/6})$. The difference of the two sums is therefore $o(k/\log k)$ uniformly in $n$. By the prime number theorem and Weyl's criterion, the fractional parts $\lbrace n/p\rbrace$ on this prime interval are equidistributed along any purported sequence of counterexamples. They cannot all avoid $[0,1/3)$.

Consequently $n>k^2$ eventually. This is enough where Theorems 2–5 use the large-$k$ restriction. In Theorem 1 the maximum admissible $k$ for $n\le X$ is at most $\max(k_0(A),X^{1/A})$ for each fixed $A$. Taking $A$ arbitrarily large gives $k\le X^{o(1)}$ uniformly. The pairs with $n\le k^2$ contribute only finitely many possibilities. In the Chinese remainder count the factor $k+1$ and the number of values of $k$ both cost $X^{o(1)}$, while the error $O(1/\log k)$ tends uniformly to zero for $k>(\log X)^{39/20}$. The stronger bound $\log n\gg(\log k)^2$ of Konyagin is unnecessary for these conclusions.

Javi Lopez coordinated the project. OpenAI Codex (Astra) prepared the source checks and this written argument. The new argument is not formalized in Lean.
