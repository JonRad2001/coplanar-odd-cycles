# Proof of prime realization

This guide covers two proofs. References to the paper use the numbering of *Odd coplanar vector cycles in three dimensions*, iis:2612.02141. The lower bound in Step 1 is common to both proofs. Steps 2–4 give the cross product construction in [Realization.lean](PlanarCycles/Realization.lean). Step 5 explains the refinement in [TheoremB.lean](PlanarCycles/TheoremB.lean), which prescribes the entire squarefree part.

## 1. Restrict every competing list

A lattice step of squared norm $t\equiv2\pmod4$ has exactly two odd coordinates. If an odd list sums to zero, each coordinate must be even somewhere. The list therefore contains representatives of all three types $011,101,110$. The first two representatives $a,b$ have an odd minor, so $h=a\times b$ is a nonzero normal to their common plane. Its squared norm is $3$ modulo $8$.

Write $|h|^2=D'\ell^2$ with $D'$ squarefree. Then $D'\equiv3\pmod8$. For any prime $q\mid D'$, consider an integral solution with $z\ne0$ of

$$
x^2 + D' y^2 = B z^2
$$

We can arrange $q\nmid z$ without changing $x/z$ or $y/z$. In fact, if $q\mid z$ then $q\mid x$ and $q^2\mid D'y^2$, hence $q\mid y$. Divide out the common factor and repeat. [Short.lean](PlanarCycles/Short.lean) implements this descent, keeping enough information to add the resulting congruences even when the initial denominator is divisible by $q$.

Two consequences of the Gram identity give the restrictions used below.

1. For a list of length $k$, the dot products with its first step, divided by $t$, are congruent to signs modulo $q$. Their sum is zero. Hence $q$ divides an odd integer of absolute value at most $k$, so $q\le k$.
2. If $t=b^2E$, then $-E$ is a square modulo $q$, with zero allowed. [Construction.lean](PlanarCycles/Construction.lean) first divides the normal by $q$ as needed to find an auxiliary direction whose squared norm is a negative unit square modulo $q$. Applying the conic reduction in that direction handles the case $q\mid b$ as well.

For $t\in T$, [Prime.lean](PlanarCycles/Prime.lean) excludes $D'=3$ by an integer reflection into $x+y+z=0$. Such a reflection would express $t/2$ as a nonzero rational Eisenstein norm. Every odd prime congruent to $2$ modulo $3$ would occur in that norm to even valuation. This contradicts the defining odd valuation in $T$. Thus $D'\ge 11$.

A competing rational list can be cleared with an odd denominator. After multiplication by a common denominator, an even denominator forces every step to have all coordinates even, as follows from the squares modulo four. Dividing by two and iterating removes that part of the denominator. The parameter stays in $T$ at every odd dilation. See [Rational.lean](PlanarCycles/Rational.lean).

## 2. Choose a normal and a fresh prime

Given a prime $r\ge7$, [SelectPrime.lean](PlanarCycles/SelectPrime.lean) chooses $d$ as follows.

| $r\bmod 8$ | 1 | 3 | 5 | 7 |
| --- | ---: | ---: | ---: | ---: |
| $d$ | 3 | 1 | 7 | 5 |

Then $D=dr\equiv3\pmod8$ and $0<d<r$. [ThreeSquares.lean](PlanarCycles/ThreeSquares.lean) proves the required case of the three-square theorem. A prime in the progression $-(D+2)$ modulo $8D$ produces two soluble ternary conics and a rational representation of $D$. Balanced remainders and reflection strictly decrease any remaining denominator until there is an integral vector $n$ with $|n|^2=D$. Its coordinates are all odd.

A separate application of Dirichlet's theorem chooses $P>\max(r,N)$ for a prescribed $N$, with $P\equiv5\pmod{12}$ and $-D$ a square modulo $P$. For $d\ne3$, require $P\equiv1\pmod D$. For $d=3$, take a nonsquare class modulo $r$ to offset the negative symbol at $3$. Quadratic reciprocity gives the stated root. Both progressions use Mathlib's proof of Dirichlet's theorem.

## 3. Construct the step without specifying the whole squarefree part

Set $e=n\times w$. We choose $w$ by three kinds of local conditions.

* At $2$, take $w\equiv(1,0,0)\pmod4$. Thus $E=|e|^2\equiv2\pmod4$.
* For every odd prime $q<r$ with $q\nmid d$, arrange that $-E$ is a nonsquare modulo $q$.
* At $P$, arrange that $P\mid E$ but $P^2\nmid E$.

For each odd prime subject to one of these conditions, $D$ is a unit. Some coordinate vector $a$ gives $u=n\times a$ with $U=|u|^2$ a unit since the three possible squared norms sum to $2D$. The choice $w=xa-yu$ gives

$$
|n\times w|^2=U(x^2+D y^2).
$$

If $-U$ is a nonsquare take $(x,y)=(1,0)$. If $-U$ is a square but $D$ is not, take $(0,1)$. Otherwise absorb a square root of $D$ into $y$ and use the finite-field sum of two squares theorem to realize a value with the required sign and square class.

At $P$, take $y=1$ and let $z^2\equiv-D\pmod P$. For at least one of $x=z,z+P$, the value $x^2+D$ is divisible by $P$ exactly once. Otherwise $P$ would divide $2z$ even though $P$ is odd and $D$ is a unit. [Local.lean](PlanarCycles/Local.lean) proves these assertions. [Assemble.lean](PlanarCycles/Assemble.lean) applies the Chinese remainder theorem to each coordinate of $w$ with moduli $q^2$ for all primes $q\le P$. Unconstrained primes may use arbitrary residues.

## 4. Match the upper and lower bounds

Put $s=(r-d)/2$, $c=(r+d)/4$ and $t=c^2E$. Then $s,c$ are odd, $s+2c=r$, $s^2+D=4c^2$ and $0<c<P$. Therefore $v_P(t)=1$ and $t\in T$.

The vectors

$$
ce,\qquad \frac{-se+n\times e}{2},\qquad \frac{-se-n\times e}{2}
$$

are integral, perpendicular to $n$ and have squared norm $t$. Taking multiplicities $s,c,c$ gives an odd zero sum of length $r$. [Frame.lean](PlanarCycles/Frame.lean) assembles the data, and [Construction.lean](PlanarCycles/Construction.lean) proves integrality, the norms, the sum and the length.

If a competing list had odd length $k<r$, every prime dividing its squarefree normal parameter $D'$ would be at most $k$. Each would make $-E$ a square, so each would divide $d$. Squarefreeness implies $D'\mid d$, contrary to $D'\ge11$ and $d\le7$. The same lower bound survives multiplication of $t$ by any odd square. Halving handles even scales, and clearing denominators handles rational steps. Scaling the exhibited list gives the matching upper bound.

Finally, [PrimeMinimum.lean](PlanarCycles/PrimeMinimum.lean) chooses the next $P$ larger than the preceding $t$. The new squared norm is divisible by $P$ to exponent one and every preceding value has exponent zero there. Positive square multiples therefore cannot agree. [Realization.lean](PlanarCycles/Realization.lean) converts this separation to a nonsquare ratio in $\mathbb Q$.

## 5. Prescribe the squarefree part

Use the same $d,D,s,c$ as above. The proof of Theorem B has two independent inputs. Their precise interface explains why an odd denominator does not interfere with the squarefree part.

### Arithmetic and geometry

[RefinedSelection.lean](PlanarCycles/RefinedSelection.lean) chooses $m$ odd with $2m\in T$. The small-prime condition from Step 1 holds at $2m$. In particular, if an odd prime $q<r$ makes $-2m$ a square, then $q$ divides a fixed integer between one and seven. We can require a prime $P$ above any given bound, including $r$, and take $m=P$ for $r\not\equiv1\pmod8$ or $m=pP$ for $r\equiv1\pmod8$, with distinct odd primes $p,P$.

Here is how the extra congruences are obtained. In the two-prime case choose $p>r$ in the class $11$ modulo $24$ and in a nonsquare class modulo $r$. Its Jacobi symbols at $3$ and $r$ are both $-1$, so its symbol at $D=3r$ is $1$. Set $a=p$ in this case and $a=1$ otherwise. We now choose $P>\max(a,r)$, also in the class $11$ modulo $24$, with $m=aP$. For every prime $3<q\le r$, prescribe a nonzero residue for $m$ equal to $-2$ if $q\mid D$, and making $-2m$ a nonsquare otherwise. Division by $a$ translates these into reduced classes for $P$. The class of $P$ modulo $3$ already gives the required condition at $3$. The Chinese remainder theorem and Dirichlet's theorem provide $P$ above any additional bound.

Since $m\equiv-2\pmod D$ and $D\equiv3\pmod8$, the Jacobi symbol of $m$ at $D$ equals $1$. Since the symbol of $a$ at $D$ is $1$ and $m=aP$, the symbol of $P$ at $D$ is $1$ as well. Hence each prime factor $z$ of $m$ has symbol $1$ at $D$. Quadratic reciprocity gives $(2D/z)=1$, while $z\equiv3\pmod8$ gives $(-2/z)=1$. Combining the roots modulo the distinct factors gives the two congruences below.

In summary we have $\gcd(m,D)=1$, $D\mid m+2$ and witnesses for
$$
w^2\equiv -2\pmod m,\qquad 2x^2\equiv D\pmod m.
$$

[Perpendicular.lean](PlanarCycles/Perpendicular.lean) uses these hypotheses and $D\equiv3\pmod8$ to produce integer vectors $n,e$ and an odd positive integer $L$ with
$$
|n|^2=D,\qquad n\cdot e=0,\qquad |e|^2=L^2(2m).
$$

In detail, two applications of the conic lemma in [ThreeSquares.lean](PlanarCycles/ThreeSquares.lean) give
$$
A^2+2B^2=mC^2,\qquad mx^2+2y^2=Dz^2,\qquad Cz\ne0.
$$
The vectors $(Ax,Bx+Cy,Bx-Cy)$ and $(2B,-A,-A)$ are perpendicular. Their squared norms are $(Cz)^2D$ and $2mC^2$. The three-square theorem in residue class $3$ modulo $8$ supplies an integral $n$ of squared norm $D$. A reflection sends the first vector to $Cz\,n$ and transports the second vector into the desired plane. When the normals already agree, the identity suffices. Clearing the denominator of the transported vector gives an integral vector. If the scale is even, all three coordinates are even by reduction modulo four. Repeated halving leaves an odd $L$.

### Keep the denominator in the square

Take $k=cL$ and $t=2mk^2$. Both $c$ and $L$ are odd, so $t\in T$. The three vectors and multiplicities from Step 4 give an integer list at $t$ of length $r$. Dividing them by $k$ gives a rational list at $2m$ of the same length.

The lower bound uses the local tests at $2m$. At an odd multiple $v$ of the scale, the squared norm equals $(vk)^2(2m)$. The conic descent in Step 1 applies even to primes dividing $vk$. There is no need to test whether $-L^2(2m)$ is a nonsquare at those primes. Halving and clearing denominators give the remaining lower bounds. [RefinedMinimum.lean](PlanarCycles/RefinedMinimum.lean) proves both minima at $t$ and every positive integer dilation, and the rational minimum at $2m$.

### Separate the square classes

The one-prime and two-prime factorizations give $\operatorname{Squarefree}(2m)$ and $v_P(2m)=1$. Hence
$$
v_P(t)=1+2v_P(k).
$$

This valuation is odd even if $P$ divides $L$. Choosing $P$ above the preceding $t$ gives strict growth and separates the new value from all previous ones, whose valuations at $P$ vanish. The public theorem states both factorizations explicitly, including the squarefree property and the nonsquare ratio of any two different terms. No step requires $L=1$.

## Sources

* Jonathan Radeck, *Odd coplanar vector cycles in three dimensions*, iis:2612.02141, especially Sections 2–4 and 8. See the [companion repository](https://github.com/JonRad2001/coplanar-odd-cycles). The cross product construction follows the project's working proof sketch *Ebene ungerade Gitterwege* (`Beweisidee.md`, 31 December 2026), by Jonathan Radeck with GPT-6.3 Astra. This outline supplies the argument in English, so the working draft is unnecessary to use or check the library.
* Brouwer, Joe and Noble, [*Odd vector cycles in* $\mathbb Z^m$](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf), INTEGERS 24A (2024), pages 2 and 14.
* Jonathan Radeck, [*Symmetric pentagons and induced cycles in rational three-space*](https://isitsolved.com/journal/2612.02140/symmetric-pentagons-and-induced-cycles-in-rational-three), iis:2612.02140. Adapted Lean arguments come from [TriangleObstruction.lean](https://github.com/JonRad2001/rational-pentagons/blob/8f41c635137b7f8339780b5175a85ea4de44fc74/TriangleObstruction.lean), [ShortCycles.lean](https://github.com/JonRad2001/rational-pentagons/blob/8f41c635137b7f8339780b5175a85ea4de44fc74/ShortCycles.lean) and [RationalFrames.lean](https://github.com/JonRad2001/rational-pentagons/blob/8f41c635137b7f8339780b5175a85ea4de44fc74/RationalFrames.lean). See [NOTICE](NOTICE) for attribution.
