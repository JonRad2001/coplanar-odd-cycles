# Prescribed rational minima for composite parameters

*Addendum to Jonathan Radeck’s [Odd coplanar vector cycles in three dimensions](README.md).*

[Print version](Composite.pdf) · [LaTeX source](Composite.tex) · [Citation](Supplement.bib) · [Interactive walks](https://github.com/JonRad2001/coplanar-odd-cycles/releases/download/supplement-20270101/PrimeWalks.html)

At squared length $370$, the expression in [Theorem C](Coplanar.pdf#page=7) gives seven if we substitute $185=5\cdot37$ for its prime argument. The rational minimum is eleven. The gap can be arbitrarily large.

**For every integer $B\ge0$**, there are infinitely many primes $P>\max(B,7)$ for which the expression gives seven at $m=5P$ while

$$
10P\in\mathcal T,\qquad B+7 < f_{\mathbb Q}(10P) < \infty.
$$

The error therefore exceeds $B$ even for squarefree products of two primes. Theorem C holds as stated for every odd prime.

**We can also prescribe the exact minimum.** For every prime $r$ congruent to $11$ or $19$ modulo $40$ there are infinitely many primes $P>r$ for which the expression at $5P$ gives seven and $f_{\mathbb Q}(10P)=r$.

A walk is an odd list of coplanar vectors in three dimensions, each of squared length $t$, with sum zero. Repetitions count. Write $f_{\mathbb Q}(t)$ for the minimum length in $\mathbb Q^3$ and $f(t)$ for the minimum in $\mathbb Z^3$ when it exists. The paper’s set $\mathcal T$ consists of positive $t\equiv2\pmod4$ in which some odd prime congruent to two modulo three has odd exponent.

## Why the formula gives seven

Call an odd prime $q$ eligible if $-2m$ is a square modulo $q$, allowing zero. For $i=3,5,7$ let $a_i$ be the least eligible prime congruent to $i$ modulo eight, or $\infty$ for an empty class. For an odd prime $m$, the [formula of Theorem C](Lean/PlanarCycles/PrimeFormula.lean) gives

$$
f_{\mathbb Q}(2m)=\min\bigl(a_3,\max(a_5,a_7)\bigr).
$$

Now take a positive integer $m$ with $m\equiv185\pmod{1050}$. The residues of $-2m$ modulo $3,5,7$ are $2,0,1$, respectively. Hence $a_3>7$, $a_5=5$ and $a_7=7$.

Since $m\equiv10\pmod{25}$, we have $m/5\equiv2\pmod5$. The prime $5\equiv2\pmod3$ occurs exactly once in $2m$. Also $m$ is odd, so $2m\equiv2\pmod4$ and $2m\in\mathcal T$.

## Why a walk needs a larger prime

We show that [every rational walk](Lean/PlanarCycles/CompositeBound.lean) of length $k$ at $2m$ forces an eligible prime $q$ with $7 < q\le k$.

By [`clear_walk`](Lean/PlanarCycles/Rational.lean) we can multiply the steps by a positive odd integer $c$ to make them integral. The new squared length $2mc^2$ still belongs to $\mathcal T$. By [`walk_normal`](Lean/PlanarCycles/Short.lean) the plane has an integral normal $n$ with

$$
|n|^2=D\ell^2,\qquad D\equiv3\pmod8,\qquad D\ge11,
$$

where $\ell$ is a positive integer, $D$ is squarefree and each prime divisor of $D$ is at most $k$. We can take $n$ primitive since removing a common factor leaves $D$ unchanged.

The congruence comes from parity. Each step has two odd coordinates, and closure forces all three possible parity types to occur an odd number of times. Thus the primitive normal has three odd coordinates. The [local condition in Section 2](Coplanar.pdf#page=2) excludes $D=3$, since $5$ occurs to odd exponent in $2mc^2$ and $-3$ is a nonsquare modulo five.

Fix a prime $q\mid D$. The key fact in [`normal_residue`](Lean/PlanarCycles/Construction.lean) is that if an integral vector $y$ in the plane has $|y|^2=s^2E$ with positive integers $s,E$, then $-E$ is a square modulo $q$, even when $q\mid s$.

To see this, choose $i$ with $q\nmid n_i$ and put $w=n\times e_i$ for the corresponding coordinate vector. Then $|w|^2=|n|^2-n_i^2\equiv-n_i^2\pmod q$. Since $w\times y$ is a rational multiple of $n$, the identity

$$
|w|^2|y|^2=(w\cdot y)^2+|w\times y|^2
$$

gives, after division by $s^2$ and clearing denominators,

$$
X^2+DY^2=|w|^2 E Z^2
$$

with integers $X,Y,Z$ such that $Z>0$ and $X/Z=(w\cdot y)/s$. If $q\mid Z$, then $q\mid X$ and consequently $q^2\mid DY^2$. Squarefreeness gives $q\mid Y$. Divide all three integers by $q$ and repeat until $q\nmid Z$. Now $(X/(n_i Z))^2\equiv-E\pmod q$.

The same cancellation explains $q\le k$. Put $t'=2mc^2$. Apply the identity to two scaled steps $b,b'$ and divide by $(t')^2$. The ratios $(b\cdot b')/t'$ reduce to signs modulo $q$. For fixed $b$ these ratios sum to zero. Hence $q$ divides a sum of $k$ signs, an odd integer of absolute value at most $k$.

## The second test at five

Taking $y=b$ and $s=c$ in the residue test shows that every prime dividing $D$ is eligible. If all were at most seven, $D$ would divide $3\cdot5\cdot7=105$. The only divisor at least eleven and congruent to three modulo eight is $35$.

Now apply the same fact at $q=5$ to $y=n\times b$. This vector lies in the plane and

$$
|y|^2=35\ell^2\cdot2mc^2=(5\ell c)^2\cdot14(m/5).
$$

The shared factor five of $35$ and $2m$ contributes a square to the scale. Removing it forces $-14(m/5)\equiv2\pmod5$ to be a square, even if $5\mid c$. The only squares modulo five are $0,1,4$. This [contradiction](Lean/PlanarCycles/CompositeExample.lean) rules out $D=35$. Hence some eligible prime satisfies $7 < q\le k$. In particular $k\ge11$.

## Making the gap arbitrarily large

Put $L=B+7$. For each prime $7 < q\le L$ choose a nonzero nonsquare $v_q$ modulo $q$. Such a residue exists because the nonzero elements come in pairs $x,-x$ with the same square. Impose

$$
P\equiv37\pmod{210},\qquad P\equiv-10v_q\pmod q\quad(7 < q\le L).
$$

Since $210=2\cdot3\cdot5\cdot7$, the moduli are pairwise coprime and each prescribed residue is a unit. The Chinese remainder theorem gives a [reduced progression](Lean/PlanarCycles/CompositeProgression.lean). By Dirichlet’s theorem it contains infinitely many primes $P > L$.

Then $5P\equiv185\pmod{1050}$. At each selected prime $q$, the residue $-10P\equiv100v_q$ is a nonsquare because $100$ is a nonzero square modulo $q$. The [lower bound](Lean/PlanarCycles/CompositeGap.lean) now gives $k > L=B+7$ for every walk. The minimum is finite by [`rational_existence`](Lean/PlanarCycles/RationalExistence.lean). Two distinct choices $P$ and $P'$ give distinct rational square classes since $10P/(10P')=P/P'$ has odd valuation at $P$.

## Prescribing the exact minimum

Fix a prime $r$ congruent to $11$ or $19$ modulo $40$. Equivalently, $r\equiv3\pmod8$ and $r\equiv\pm1\pmod5$. Use the preceding progression with $L=r-1$ and add

$$
P\equiv-2\pmod r.
$$

Since $r>7$ is prime, the new modulus is coprime to all previous ones and the new residue is a unit. Thus for any $N$ we can [choose a prime](Lean/PlanarCycles/CompositeExactProgression.lean) $P>\max(N,r)$. The expression at $5P$ still gives seven. The excluded primes force every walk to have length at least $r$.

For the [upper bound](Lean/PlanarCycles/CompositeExactUpper.lean), we first represent five. Both $r$ and $-r$ are squares modulo five. Quadratic reciprocity makes five a square modulo $r$, so $5s^2\equiv1\pmod r$ is soluble. Since $5r$ is a nonsquare, [Legendre’s conic lemma](Lean/PlanarCycles/ThreeSquares.lean) with coefficients $(1,r,5)$ gives integers satisfying

$$
A^2+rB^2=5C^2,\qquad C\ne0.
$$

Use the [walk construction](Lean/PlanarCycles/ConicWalk.lean) with $d=1$ and $D=r$. It suffices to represent $h(5P)$ by the same form up to a square for every auxiliary prime $h\equiv3\pmod8$ with $h\equiv-2\pmod r$. Such primes are automatically coprime to $r$. Since $-2P\equiv4\pmod r$, the [transfer lemma](Lean/PlanarCycles/TransferConic.lean) for the prime $P$ gives integers satisfying

$$
X^2+rY^2=hPZ^2,\qquad Z\ne0.
$$

Multiplying the two identities gives

$$
(AX-rBY)^2+r(AY+BX)^2=h(5P)(CZ)^2.
$$

Since $CZ\ne0$, the construction yields $r$ rational steps at squared length $10P$. Together with the lower bound this gives $f_{\mathbb Q}(10P)=r$ for infinitely many $P$ at each prescribed $r$ ([`composite_exact_minimum`](Lean/PlanarCycles/CompositeExact.lean)). Both classes of $r$ contain infinitely many primes by Dirichlet’s theorem.

## Two explicit walks where the expression gives seven

Each row specifies one rational walk for $m=5P$ at squared length $t=10P$.

| $r$ | $P$ | $t$ | $n$ | $e$ | $s$ | $c$ |
| --- | --- | --- | --- | --- | --- | --- |
| 19 | 63667 | 636670 | $(1,3,3)$ | $(39,-570,557)$ | 9 | 5 |
| 59 | 25777747 | 257777470 | $(1,3,7)$ | $(15909,-305,-2142)$ | 29 | 15 |

Form the three vectors

$$
A=ce,\qquad B_\pm=\frac{-se\pm n\times e}{2}.
$$

Take $s$ copies of $A$ and $c$ copies of each $B_\pm$, then divide every vector by $c$. The sum vanishes since $B_{+}+B_{-}=-se$. In each row $n\cdot e=0$, $|n|^2=r$ and $|e|^2=t$. Thus $|B_\pm|^2=(s^2+r)t/4=c^2t$, just as for $A$. The second walk has $29+15+15=59$ steps.

For both rows the only eligible primes up to $r$ are $5,7,r$. The lower bound therefore forces at least $r$ steps, giving

$$
f_{\mathbb Q}(636670)=19,\qquad f_{\mathbb Q}(257777470)=59.
$$

[The formal proofs](Lean/PlanarCycles/CompositeExamples.lean) also give the lattice minima $19$ and $59$ at $5^2\cdot636670$ and $15^2\cdot257777470$, respectively.

The [Python checker](check_composite.py) verifies both rows and the example at $m=185$ below using integer arithmetic. That example uses the explicit walk even though $11\nmid(37+2)$.

## Eleven steps at squared length 370 and beyond

The lower bound of eleven for the class $185$ modulo $1050$ is sharp. For every integer $j\ge0$ put $u=1050j+3$ and $m(j)=u^2+176$. Every term is $185$ modulo $1050$. Take

$$
n=(1,1,3),\qquad e=(12-u,12+u,-8).
$$

Then $|n|^2=11$, $n\cdot e=0$ and $|e|^2=2m(j)$. Form the [three vectors](Lean/PlanarCycles/CompositeParameter.lean)

$$
A=3e,\qquad B_\pm=\frac{-5e\pm n\times e}{2}.
$$

Both $e$ and $n\times e$ reduce to $(1,1,0)$ modulo two, so all three vectors are integral. Orthogonality gives $|B_\pm|^2=(25+11)|e|^2/4=|A|^2$. Use five copies of $A$ and three of each $B_\pm$. Their sum is $15e-15e=0$ and each has squared length $18m(j)$.

At $j=0$ we have $m(0)=185=5\cdot37$. Before division the vectors are

$$
(27,45,-24),\qquad(-49,-20,23),\qquad(4,-55,17).
$$

Dividing each step by three gives eleven rational steps of squared length $370$. For [the whole family](Lean/PlanarCycles/CompositeFamily.lean) we obtain

$$
f_{\mathbb Q}(2m(j))=f(18m(j))=11.
$$

Indeed, dividing any shorter lattice walk at $18m(j)$ by three would give a shorter rational walk at $2m(j)$. Thus $f_{\mathbb Q}(370)=f(3330)=11$. We make no claim about $f(370)$.

## Distinct square classes with minimum eleven

For each integer $N\ge1$, consider the $N$ indices from $10N$ to $11N-1$. Take any two of them, $a=10N+i$ and $b=10N+j$ with $0\le i < j < N$. Set $u=1050a+3$, $v=1050b+3$, $h=v-u$ and $s=uv+176$. Then

$$
m(a)m(b)=s^2+176h^2.
$$

Since $0 < 10h=10500(j-i) < 10500N\le u < v$, we have $0 < 176h^2 < 2uv < 2s+1$. The product lies strictly between $s^2$ and $(s+1)^2$. If $2m(a)/(2m(b))$ were a rational square, multiplying by $m(b)^2$ would make the product a rational square. A rational square root of an integer has denominator one in lowest terms. Thus [each such block](Lean/PlanarCycles/CompositeSeparation.lean) gives $N$ distinct square classes. No comparison between different blocks is needed.

*AI-assisted development by GPT-6.3 Astra in Codex. This addendum has not been peer reviewed.*
