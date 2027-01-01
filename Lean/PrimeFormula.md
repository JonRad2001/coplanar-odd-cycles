# The prime formula and the bound in Theorem A

A walk is an odd list of coplanar vectors in three dimensions, each of squared length $t$, with sum zero. Repetitions count. Write $f(t)$ and $f_{\mathbb Q}(t)$ for the lattice and rational minima. At $t=10$ [no lattice walk exists](../Coplanar.pdf#page=3), yet seven rational steps suffice. A normal of squared length $5\cdot7$ gives a walk whose length is the larger prime.

## The threshold in Theorem C

For an odd prime $p$, call an odd prime $q$ eligible if $-2p$ is a square modulo $q$. Zero counts, so $p$ itself qualifies. For $i=3,5,7$ let $a_i$ be the least eligible prime congruent to $i$ modulo eight, or $\infty$ for an empty class. [Section 7](../Coplanar.pdf#page=7) gives

$$
f_{\mathbb Q}(2p)=\min\bigl(a_3,\max(a_5,a_7)\bigr).
$$

A rational walk of length **at most** $k$ exists exactly when the eligible primes up to $k$ include one of type $3$ or one each of types $5$ and $7$. This says $a_3\le k$ or $\max(a_5,a_7)\le k$. The first successful threshold is the displayed minimum. [Rational existence](PlanarCycles/RationalExistence.lean) ensures it is finite. In Lean, [`theorem_C`](PlanarCycles/TheoremC.lean) gives the threshold equivalence and [`theorem_C_formula`](PlanarCycles/PrimeFormula.lean) gives the equality with the minimum above.

Modulo $3,5,7$, the residues of $-10$ are $2,0,4$, giving $f_{\mathbb Q}(10)=7$. Those of $-22$ are $2,3,6$, all nonsquares. The first eligible prime is $11$, giving $f_{\mathbb Q}(22)=11$. For $p=3$ we have $a_3=3$ and $f_{\mathbb Q}(6)=3$.

The [finite test `minimum_iff_scan`](PlanarCycles/PrimeExamples.lean) certifies an exact minimum $k$ by checking that the threshold holds at $k$ and fails at $k-1$. For each prime $q$ we need only test $0\le x\le\lfloor q/2\rfloor$ since $x$ and $-x$ have the same square.

## What every walk forces

Take a rational walk of length $k$ at $t=2p$. A least common denominator is odd, since a sum of three squares divisible by four forces all three entries even. Modulo two the types are $(0,1,1),(1,0,1),(1,1,0)$. Their counts have equal parity by closure, hence all are odd. The primitive integral normal $N$, orthogonal to all three types modulo two, has three odd coordinates. Write $|N|^2=D\ell^2$ with $D$ squarefree. Then $D\equiv3\pmod8$.

As in the [proof of Theorem B](Proof.md#1-restrict-every-competing-list), rational vectors $v,w$ in the plane satisfy $v\times w\in\mathbb Q N$, hence

$$
|v|^2|w|^2=(v\cdot w)^2+D Y^2,\qquad Y\in\mathbb Q.
$$

For every prime $q\mid D$, rational $X,Y$ with $X^2+D Y^2\in\mathbb Z$ can be reduced modulo $q$. Indeed, if $q$ divides a common denominator, it divides the first numerator and then the second by squarefreeness. Cancel until the denominator is a unit.

* Fix the first step $v$. For every step $w$, divide by $t^2$ before reducing to get $(v\cdot w)/t\equiv\pm1\pmod q$, even for $q=p$. Summing shows $q$ divides a sum of $k$ signs, an odd nonzero integer of absolute value at most $k$.
* Choose $j$ with $q\nmid N_j$ and take $w=N\times e_j$ for a coordinate vector $e_j$. Since $|w|^2\equiv-N_j^2\pmod q$, the identity gives $-2p\equiv((v\cdot w)/N_j)^2\pmod q$.

Every prime factor of $D$ is eligible and at most $k$. Their product is $3$ modulo eight. In the absence of type $3$, this requires both $5$ and $7$, since each squares to $1$ and $5\cdot7\equiv3\pmod8$.

## Constructing a walk at the threshold

If $a_3$ is finite, take $(r,d)=(a_3,1)$. If $a_5,a_7$ are finite, take them in decreasing order as $(r,d)$. In either case $D=dr$ is squarefree and $D\equiv3\pmod8$. We seek a walk of length $r$.

Dirichlet's theorem in the reduced class $-(D+2)$ modulo $8D$ supplies a prime $h\equiv3\pmod8$ with $h\equiv-2\pmod D$. To pass from $2h$ to $2p$ up to squares, [solve the conic](PlanarCycles/TransferConic.lean)

$$
x^2+D y^2=hpz^2,\qquad x,y,z\in\mathbb Z,\quad z\ne0.
$$

For the Jacobi symbol $J(a,b)$, with $J(a,1)=1$, reciprocity and $D\equiv3\pmod8$ give

$$
J(-D,h)=J(h,D)=J(-2,D)=1.
$$

If $h=p$, take $(x,y,z)=(p,0,1)$. Now suppose $h\ne p$. Since $hp\equiv-2p\pmod D$, eligibility and the Chinese remainder theorem give a square root of $hp$ modulo the squarefree $D$.

For pairwise coprime positive integers $A,B,C$, the [conic lemma](PlanarCycles/ThreeSquares.lean) gives an integral solution of $AX^2+BY^2=CZ^2$ with $Z\ne0$ if $BC$ is a nonsquare and $BC,CA,-AB$ are squares modulo $A,B,C$, respectively. In both cases below $h$ occurs exactly once in $BC$.

**If $p\nmid D$**, $hp$ is a unit square modulo $D$. Hence $J(-D,p)=J(p,D)=J(h,D)=1$. Combine the roots of $-D$ modulo $h$ and $p$. The lemma applies to $(1,D,hp)$.

**If $D=pV$**, squarefreeness gives $p\nmid V$, so $hp$ is a unit square modulo $V$. Exactly one of $p,V$ is $1$ modulo four. Hence $J(V,p)=J(p,V)=J(h,V)$ and

$$
J(Vh,p)=J(h,V)J(h,p)=J(h,D)=1.
$$

The lemma now applies to $(p,V,h)$, using $Vh,hp,-D$ in that order. Multiplying $pX^2+VY^2=hZ^2$ by $p$ gives $(x,y,z)=(pX,Y,Z)$. This includes $V=1$.

## Changing the squared length

Since $h\equiv3\pmod8$, $-2$ is a square modulo $h$. So is $-D$, hence also their quotient $D/2$. The [construction in Step 5](Proof.md#5-prescribe-the-squarefree-part) uses these roots in [perpendicular_scaled](PlanarCycles/Perpendicular.lean) to obtain integral $n,e$ with $|n|^2=D$, $n\cdot e=0$ and $|e|^2=2hL^2$ for odd $L>0$.

Orthogonality of $e$ and $n\times e$ gives

$$
F=xe+y(n\times e),\qquad |F|^2=2hL^2(x^2+D y^2)=2p(Lhz)^2.
$$

Halve $(F,Lh|z|)$ while the scale is even, obtaining $(g,u)$ with $|g|^2=2pu^2$ and $u$ positive and odd. Put $s=(r-d)/2$, $c=(r+d)/4$. Since $dr\equiv3\pmod8$, both are positive odd integers and $s^2+D=4c^2$. Take

$$
cg,\qquad \frac{-sg+n\times g}{2},\qquad \frac{-sg-n\times g}{2}
$$

with multiplicities $s,c,c$. Since $n$ has three odd coordinates and $g$ has two, $n\times g\equiv g\pmod2$. All steps are integral with squared length $2p(cu)^2$. The sum vanishes and $s+2c=r$. [Dividing by $cu$](PlanarCycles/ConicWalk.lean) gives [the required walk](PlanarCycles/EligibleWalk.lean) at $2p$. This proof allows the extra factor $u$. The fixed scale $c$ in §7 uses a [separate lattice argument](../Coplanar.pdf#page=6).

**At $p=5$**, take $D=35$, $h=523$. We have $5\cdot6^2+7\cdot7^2=523$, so $(x,y,z)=(30,7,1)$. With $n=(5,3,-1)$ and $e=(14,-27,-11)$ we get $F=523(0,-1,-3)$. Here $(s,c)=(1,3)$. Cancelling $523$ gives the [lattice example at $90$](../Coplanar.pdf#page=4). Dividing by three gives seven rational steps at $10$.

## Where primality matters

For a walk at $2m$ with $m$ odd and composite, the coordinate-vector test still makes every prime divisor of $D$ eligible. Eligibility alone need not suffice. At $m=5\cdot37$, the threshold gives seven. The only eligible primes up to seven are $5$ and $7$. A walk that short would have $D\mid35$ and $D\equiv3\pmod8$, forcing $D=35$. For a step $v$ and a primitive normal $N$ we would have

$$
|N\times v|^2=35\ell^2\cdot370=(5\ell)^2\cdot14\cdot37.
$$

Apply the same coordinate-vector test to $(N\times v)/(5\ell)$ in the plane. It would make $-14\cdot37\equiv2\pmod5$ a square. Thus seven steps are impossible. The [addendum](../Composite.md) gives an eleven-step walk and shows how to make the error arbitrarily large.

## Two steps in Theorem A

**[Rational existence](PlanarCycles/RationalExistence.lean).** For any positive odd $m$, choose a prime $D>m+3$ in the reduced class $4m-1$ modulo $8m$. Then $D\equiv3\pmod8$ and $-D\equiv1\pmod m$. Take $h$ as above. Since $h\ge D-2>m$, we have $\gcd(h,m)=1$. Now $J(m,D)=J(-D,m)=1=J(h,D)$, so $hm$ is a square modulo the prime $D$. Combine the root of $-D$ modulo $h$ with the explicit root $1$ modulo $m$. For composite $m$, the Jacobi symbol alone would not suffice. The conic lemma applies to $(1,D,hm)$ since $h$ occurs once in $Dhm$. Use $(r,d)=(D,1)$. This gives a rational walk at $2m$.

**[The strict lattice bound](PlanarCycles/TheoremA.lean).** Let $t\in T$, so $t\equiv2\pmod4$ and some odd prime congruent to $2$ modulo three occurs to odd exponent in $t$. If $D=3$, [reflection into the plane $x+y+z=0$](Proof.md#1-restrict-every-competing-list) makes $t/2$ a rational Eisenstein norm, whose valuation at that prime must be even. Thus $D\ge11$. The sign argument works for every such $t$. At length at most five it forces $D\mid15$, contradicting $D\equiv3\pmod8$ and $D\ge11$. Thus $f_{\mathbb Q}(t)\ge7$ throughout $T$.

Given a lattice walk, choose a [coplanar triple](PlanarCycles/Criterion.lean) $a,b,c$ of distinct parity types. In place of the [area estimate](../Coplanar.pdf#page=3), use the three dot products $x=a\cdot b$, $y=b\cdot c$, $z=c\cdot a$. The Gram determinant vanishes, so

$$
(t+|x|)\big(y^2+z^2-t(t-|x|)\big)=|x|(y^2+z^2)+2xyz\ge0.
$$

Here $2|yz|\le y^2+z^2$. Thus $S=x^2+y^2+z^2\ge3t^2/4+(|x|-t/2)^2$. If $2|x|=t$, the sum or difference of two steps has squared length $t$, giving a forbidden triangle. Hence $4S>3t^2$.

Write $b\times c,c\times a,a\times b$ as $\alpha,\beta,\gamma$ times $N/\ell$. Each is an integral multiple of the primitive $N$ and reduces to $(1,1,1)$ modulo two. Since $\ell$ is odd, so are the coefficients. Expanding by minors gives $\alpha a+\beta b+\gamma c=0$. Reversing signs gives a walk of length $k=|\alpha|+|\beta|+|\gamma|$, [possibly longer than necessary](../Coplanar.pdf#page=9). Cauchy–Schwarz gives

$$
Dk^2\le3D(\alpha^2+\beta^2+\gamma^2)=3(3t^2-S)<27t^2/4.
$$

Since $D\ge11$, this gives $44k^2<27t^2$. Whenever the lattice minimum exists, $7\le f_{\mathbb Q}(t)\le f(t)\le k$.

[Lean supplement](README.md) · [Theorem B](Proof.md) · [Sources and attribution](NOTICE)

Project led by Jonathan Radeck. Guide prepared by GPT-6.3 Astra in Codex.
