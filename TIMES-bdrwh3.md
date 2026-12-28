# From the divisibility test to the common list in Theorem 5

For [#1094, bdrwh3](https://erdosproblemaday.com/submission/bdrwh3), this note fills in the application of [Lemma 10](paper.tex#L926-L1028). The [paper](paper.pdf) is unchanged. For sufficiently large $k$ in the small-height branch $\log n\le k/(10^5\log^2 k)$ we obtain the quantitative form
$$
t\ge k^{1/\alpha}\exp(-O((\log\log k)^3)),\qquad
\log n\le k^{1-1/\alpha}\exp(O((\log\log k)^3)),\qquad
\alpha=(19+\sqrt{53})/14.
$$
Here $t$ is the number of $k$-smooth entries in $(n-k,n]$. This specifies a loss inside the existing exponent. It gives no finiteness assertion.

The exterior multiple and the six-time method come from [DotCSV](https://erdosproblemaday.com/submission/hed84e), with the projection and displacement inputs credited in the [source note](SOURCES-bdrwh3.md). Lemma 10 iterates the vertical-pair argument. Below we give a direct counting proof of the additional size estimate needed for its application. The same scale choice also works with [Tao's sum-difference estimate](https://arxiv.org/abs/2511.15135) used in the paper. We make no priority claim for the additive estimates. OpenAI Codex assisted with the proof and formal checks.

## 1. A graph bound for positive integer coefficients

Take a nonempty simple bipartite graph of rational numbers $(u,v)$ with at most $N$ values each of $u,v,u+v$. Suppose $cu-dv$ is injective on its edges for positive integers $c,d$. With $\delta=|E|/N^2$, we claim
$$
\log N\ll\log(2cd)\log(2/\delta).
$$
Here and below $N$ is an integer. We include the details to make uniformity in $c,d$ explicit.

**Extraction.** Discard vertices on the left of degree below $\delta N/2$, retaining at least $\delta N^2/2$ edges. Call an ordered pair on the left bad if it has fewer than $\delta^2N/1024$ common neighbors. Choose a uniformly random right vertex, padding the right side to size $N$. Its neighborhood $A_0$ has expected size at least $\delta N/2$, and the expected number $b$ of bad pairs in $A_0^2$ is at most $\delta^2N^2/1024$. Thus some choice has
$$
 |A_0|^2-64b\ge 3\delta^2N^2/16.
$$
Remove from $A_0$ all vertices with more than $|A_0|/8$ bad partners in $A_0$. The remaining $A$ has size at least $7|A_0|/8$. Every $x,y\in A$ have at least $3|A_0|/4$ intermediates $w\in A_0$ for which $(x,w),(w,y)$ are both good. Writing $S_+$ for the edge sums, each difference has at least a constant times $\delta^5N^3$ representations
$$
 x-y=(x+v_1)-(w+v_1)+(w+v_2)-(y+v_2)
$$
by elements of $S_+$. Indeed, fix one $x,y$ per difference. The four terms recover $v_1,w,v_2$. Hence $|A-A|\ll\delta^{-5}N$.

Keep on the right those $v$ with at least $\delta |A|/4$ neighbors in $A$ and call the set $B$. At least $\delta |A|N/4$ edges remain. Each $x+v\in A+B$ has at least $\delta |A|/4$ representations $(x-u)+(u+v)$ in $(A-A)+S_+$, by choosing a neighbor $u$ of $v$ in $A$. Thus $|A+B|\ll\delta^{-7}N$.

**Dilation.** Set $K=\max(|A-A|,|A+B|)/|A|\ll\delta^{-8}$. Use the Ruzsa triangle inequality $|P-R||Q|\le |P-Q||Q-R|$, obtained by picking one representative pair for every difference and inserting every middle point of $Q$. We also have
$$
 |A+A|\le K^2|A|,\qquad |A-A-A|\le K^3|A|.
$$
For completeness take nonempty $X\subseteq A$ minimizing $r=|X-A|/|X|\le K$. Then $|X-A+C|\le r|X+C|$ for finite $C$. Add translates in order. If $X'$ is the part of $X$ whose new translate has already appeared in $X+C$, then the translate of $X'-A$ has already appeared on the left. The increase there is at most $r(|X|-|X'|)$ by minimality. Take $C=-A$, then translate $-A-A$ by any element of $X$ for the first bound. For the second use the triangle inequality with $P=A+A,Q=X,R=A$ and take negatives. This is the [Petridis argument](https://arxiv.org/abs/1101.3507).

Write $m\cdot A$ for a dilate and $F(m)=|A-m\cdot A|/|A|$. The triangle inequality through $m\cdot A$ gives $F(2m)\le K^3 F(m)$, since $A-2\cdot A\subseteq A-A-A$. Also
$$
 A-(2m+1)\cdot A\subseteq(A-A)-2m\cdot A,\qquad
 F(2m+1)\le K^3 F(2m)
$$
by inserting $A$. Thus $F(m)\le K^{1+6\lfloor\log_2 m\rfloor}$ by binary expansion, as in the method of [Bukh, Sums of Dilates](https://doi.org/10.1017/S096354830800919X). We have $|A-B|\le K^3|A|$ by inserting $-A$. Inserting $A$ and $d\cdot A$ gives
$$
 \delta |A|N/4\le |c\cdot A-d\cdot B|\le F(c)F(d)K^3 |A|.
$$
The first inequality uses injectivity on the retained edges. This proves the claimed logarithmic bound.

## 2. Divisors force many times

Use $L=\log k$, $l=\log L$, $R_0=\lceil40L\rceil$, $Q=\lceil4L\rceil$. Use Konyagin as in §1 to take $n>k^2$ for large $k$. We use Lemmas 1–3 of the paper. All comparisons below are for sufficiently large $k$.

* For any $d\le k/(2R_0)$ dividing no smooth entry, projection produces $Y=B-a$ divisible by $d$ and by $\mathcal L(2R_0/3)$, where $\mathcal L$ denotes the least common multiple through its argument. As this last modulus exceeds $3k+1$ by the prime number theorem, all these $Y$ coincide. The orientation may be negative. At most one smooth entry $X_*$ is a multiple of $\mathcal L(Q)>k$. Use 1 for either absent object.
* At $P=k/(4R_0Q)$, a prime $P<p\le2P$ outside $YX_*$ must divide at least two smooth entries. Indeed each $pq$ with $1\le q\le Q$ divides one, and a unique entry would be $X_*$. The loss in log weight from $YX_*$ is at most $\log((n+k)n)<P/2$ by the height bound. A pair of entries supports at most one such prime since $P^2>k$ and their nonzero difference has magnitude below $k$. Thus $t^2\gg k/L^3$. Lemma 1 gives $t\log(n/2)\le\log(k!)$, hence $\log n\le k^{0.6}$.
* Take $H=\lceil\exp(C l^2)\rceil$ with a sufficiently large absolute constant $C$. At least a constant times $k/(HL)$ primes $k/(2H)<p\le k/H$ remain after excluding divisors of $YX_*$. The log weight excluded is $O(k^{0.6})=o(k/H)$. For these primes put
$$
 Z=\lfloor(n-k)/p\rfloor,\qquad
 T_p=\{1\le j\le 2H+1:p(Z+j)\in S\}.
$$
Every $q\le H/(2R_0)$ divides a selected $Z+j$ because $pq$ divides a smooth entry. No selected $Z+j$ is divisible by every integer through $Q$.

For each prime $\rho$ in $(H/(4R_0Q^2),H/(2R_0Q^2)]$ at least three selected $Z+j$ are divisible by $\rho$. Otherwise take a missing divisor through $Q$ for each of the at most two such entries. Their product times $\rho$ divides none but is at most $H/(2R_0)$. Write three corresponding times as $z+i\rho,z+j\rho,z+h\rho$ with $1\le z\le\rho$ and $0\le i<j<h\le12R_0Q^2$. There are $\gg H/(L^3\log H)$ primes and $O(L^9)$ index triples. Thus a common triple occurs at least $H/L^{13}$ times for large $k$. This choice is made separately for each $p$.

Set $c=j-i$, $d=h-j$, $u=d(z+i\rho)$ and $v=c(z+h\rho)$. Then $u+v=(h-i)(z+j\rho)$ and $cu-dv=-cd(h-i)\rho$. The three input counts are bounded by $N=|T_p|$, and the output recovers $\rho$. If $N\le \sqrt H L$, the graph density is at least $L^{-15}$ and $cd=O(L^6)$. Section 1 gives $\log N\le C_0 l^2$ for an absolute $C_0$ independent of $C$. But $N^2\ge H/L^{13}$, impossible for fixed $C>2C_0+1$ and sufficiently large $k$. Thus $|T_p|>\sqrt H L$ uniformly.

## 3. One list shared by many primes

Take $r=\lceil l\rceil$. In the [Lean proof](formal/vertical/Times.lean), use the upper bound $J=2H+1$ for times and the parameter $L_0=\lceil10\sqrt H\rceil$. For large $k$ the conditions are
$$
 |T_p|\ge L_0+6r,\qquad L_0^2>J+1+9((2J+1)+(3J+1)).
$$
The second right side is $92H+65$. At each choice, at most $J+1$ ordered pairs are diagonal. The fibers with fewer than ten representations of $a+\tau$ or $a+2\tau$ account for at most the other two terms. Pick a pair outside all exclusions. From a fiber with at least ten pairs we can avoid the diagonal and any four specified coordinates, which exclude at most $1+2\cdot4=9$ pairs. First select $b,w$ outside $a,\tau$ with $b+2w=a+2\tau$, then $s,u$ outside those four with $s+u=a+\tau$. Remove the six times and repeat.

The theorem **commonTimes** makes these selections and the final pigeonhole step for any nonempty list of distinct indices. The list of times is ordered in blocks $s,u,b,w,a,\tau$ followed by two extra times. A single such list works on at least
$$
 M\gg\frac{k}{HL(2H+2)^{6r+2}}
$$
primes, so $\log M\ge L-O(l^3)$. For each of these primes use the rational affine function $v\mapsto pZ+p v$, with the corresponding $Z$. The slopes are distinct. At every listed time the values lie in the same set $S$, so Lemma 10 gives $M\le t^{\alpha_r}$. On $[\alpha,2]$ the derivative of the iteration is at most $7/64$, since $7\alpha-5>8$. Hence $\alpha_r-\alpha=O(L^{-2})$. The claimed estimates follow by taking logarithms and using $t\log(n/2)\le k\log k$.

**Formal scope.** The new Lean file covers selection of the six times, iteration with fresh times, and the common list and its exact counting loss. The divisor, asymptotic and additive arguments above, and the passage to Lemma 10, are written mathematics. The existing Lean files cover separate finite parts of Lemma 10. Run the finite replay with Lean 4.36.0 via **python3 -B formal/vertical/verify.py**.
