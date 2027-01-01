# Odd coplanar vector cycles in three dimensions

Lean 4.33.1 supplement to Jonathan Radeck's [preprint of 31 December 2026](../Coplanar.pdf), [iis:2612.02141](https://isitsolved.com/journal/2612.02141/odd-coplanar-vector-cycles-in-three-dimensions).

We write $f(t)$ for the least odd length of a list of coplanar integer vectors of squared norm $t$ with zero sum. The corresponding minimum for rational vectors is $f_{\mathbb Q}(t)$. Repetitions count.

## Main statements

Import [PlanarCycles](PlanarCycles.lean) for the full library. All names below are in the `PlanarCycles` namespace.

| Result | Lean declaration |
| --- | --- |
| A. Lattice criterion, with bounds on $T$ | [`theorem_A`](PlanarCycles/TheoremA.lean) |
| Rational existence at every positive $t\equiv2\pmod4$ | [`rational_existence`](PlanarCycles/RationalExistence.lean) |
| B. Prescribed prime minima in distinct square classes | [`theorem_B`](PlanarCycles/TheoremB.lean) |
| C. Direct formula for $f_{\mathbb Q}(2p)$ | [`theorem_C_formula`](PlanarCycles/PrimeFormula.lean) |
| C. Equivalent threshold for each length bound | [`theorem_C`](PlanarCycles/TheoremC.lean) |
| C. Finite test for an exact minimum | [`minimum_iff_scan`](PlanarCycles/PrimeExamples.lean) |
| Addendum. Arbitrarily large errors at composite inputs | [`composite_unbounded_gap_infinite`](PlanarCycles/CompositeGap.lean) |
| Addendum. Prescribed rational minima at $10P$ | [`composite_exact_minimum`](PlanarCycles/CompositeExact.lean) |

See the [guide to A and C](PrimeFormula.md), the [proof of B](Proof.md) and the [addendum on composite inputs](../Composite.md) ([PDF](../Composite.pdf), [BibTeX](../Supplement.bib)).

### A. Existence and bounds

For positive $t\equiv2\pmod4$, a lattice walk exists precisely when [three lattice vectors](PlanarCycles/Criterion.lean) of squared norm $t$ can be chosen with determinant zero and distinct reductions modulo two. Such a triple gives an odd list of length at most $3t$. A rational walk exists for every $t=2m$ with $m$ odd and positive, including composite $m$.

Let $T$ consist of positive $t\equiv2\pmod4$ in which some odd prime $p\equiv2\pmod3$ has odd exponent. On $T$, the [lower bound of seven](PlanarCycles/Short.lean) also holds [over the rationals](PlanarCycles/Rational.lean). If a lattice minimum exists, Theorem A gives

$$
7\le f_{\mathbb Q}(t)\le f(t),\qquad 44f(t)^2<27t^2.
$$

The [Gram determinant argument](PrimeFormula.md#two-steps-in-theorem-a) sharpens the [earlier bound](PlanarCycles/Bounds.lean) $f(t)<t$. For $t=2p\in T$ with $p$ prime there is [no lattice walk](PlanarCycles/Prime.lean).

### B. Prescribing a prime minimum

**For every prime $r\ge 7$, infinitely many distinct rational square classes contain a positive integer $t\in T$ with $f(t)=f_{\mathbb Q}(t)=r$.** Both minima remain $r$ at $u^2t$ for every positive integer $u$. If $u$ is odd, $u^2t$ also lies in $T$.

Theorem B specifies the squarefree part of $t$. Here $k$ is a positive odd integer.

| Residue of $r$ | Squared norm $t$ | Squarefree part |
| --- | --- | --- |
| $r\not\equiv1\pmod8$ | $2Pk^2$ | $2P$ |
| $r\equiv1\pmod8$ | $2pPk^2$ | $2pP$ |

Here $P>r$ is an odd prime. In the second row, $p$ is another odd prime distinct from $P$. The formal statement also gives the rational minimum $r$ at the squarefree part itself.

The proof combines [prime selection](PlanarCycles/RefinedSelection.lean), a [perpendicular vector](PlanarCycles/Perpendicular.lean) and [control of the minimum](PlanarCycles/RefinedMinimum.lean). A [second construction](PlanarCycles/Realization.lean) gives distinct square classes without prescribing the entire squarefree part. Here [`prime_minimum_scaled`](PlanarCycles/PrimeMinimum.lean) supplies an arbitrarily large prime $P\equiv2\pmod3$ with $v_P(t)=1$.

### C. The prime formula

For each odd prime $p$, including $3$, an odd prime $q$ is eligible when $-2p$ is a square modulo $q$. The [local predicate](PlanarCycles/Construction.lean) asks for $x^2+2py^2\equiv0\pmod q$ with $q\nmid y$. Dividing by $y^2$ gives the square test. The square may be zero, so this includes $q=p$.

For $i=3,5,7$ let $a_i$ be the least eligible prime congruent to $i$ modulo eight, or $\infty$ when the class is empty. The statement of [Section 7](../Coplanar.pdf#page=7) is

$$
f_{\mathbb Q}(2p)=\min\bigl(a_3,\max(a_5,a_7)\bigr).
$$

Here `a p i` takes values in `WithTop ℕ`, the natural numbers with an extra value for infinity. For odd prime $p$ the minimum is finite, prime and never $1$ modulo eight. By [`qwalk_le_iff_primeThreshold`](PlanarCycles/TheoremC.lean), a rational walk of length at most $k$ exists exactly when the eligible primes up to $k$ meet class $3$ or both classes $5$ and $7$.

The [finite scan](PlanarCycles/PrimeExamples.lean) tests these conditions directly. For odd prime $p$, `QMinimum (2 * p) k` holds exactly when `primeScan p k` succeeds and `primeScan p (k - 1)` fails. The file proves the rational minima $3,7,11,31,67$ at squared lengths $6,10,22,58,7522$, respectively.

The [conic argument](PlanarCycles/TransferConic.lean) covers both $p\mid D$ and $p\nmid D$ for the squarefree normal parameter $D$. It lets us [change the squared length](PlanarCycles/ConicWalk.lean) and [construct a walk](PlanarCycles/EligibleWalk.lean) at either finite candidate. See the [example at $p=5$](PrimeFormula.md#changing-the-squared-length).

### Composite inputs

The [addendum of 1 January 2027](../Composite.md) asks what happens if one substitutes $m=5P$ for the odd prime in C. For $P=37$, the expression gives seven while [`composite_counterexample`](PlanarCycles/CompositeExample.lean) proves $f_{\mathbb Q}(370)=11$. The [family](PlanarCycles/CompositeFamily.lean) $m=(1050j+3)^2+176$ gives the same discrepancy at $2m$ for all integers $j\ge0$ and contains [arbitrarily large blocks](PlanarCycles/CompositeSeparation.lean) of distinct rational square classes.

For every integer $B\ge0$, infinitely many primes $P\equiv37\pmod{210}$ give squarefree $m=5P$, $10P\in T$ and a value of seven from the expression, with $f_{\mathbb Q}(10P)>B+7$. The [second test modulo five](PlanarCycles/CompositeBound.lean) forces every walk of length $k$ to have an eligible prime $7<q\le k$.

Fix a prime $r$ congruent to $11$ or $19$ modulo $40$. We can [choose infinitely many primes](PlanarCycles/CompositeExactProgression.lean) $P>r$ in the same progression with $P\equiv-2\pmod r$ and no eligible prime strictly between seven and $r$. The expression still gives seven. A [matching construction](PlanarCycles/CompositeExactUpper.lean) gives $r$ steps, proving $f_{\mathbb Q}(10P)=r$. Both target classes contain [infinitely many primes](PlanarCycles/CompositeExact.lean).

## Definitions and scope

We use the odd-length reading of [Brouwer, Joe and Noble, Question 2, p. 14](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=14), as indicated by the preceding sentence and the example at 10. Page 2 defines $T$.

* [Walk, Minimum and Triple](PlanarCycles/Criterion.lean) use triples of integers. A walk is a list of odd length with all squared norms equal, three zero coordinate sums and one nonzero normal perpendicular to every entry. Its length counts entries, including repetitions. The plane passes through the origin. There are no distinctness conditions on steps or partial sums.
* [QWalk and QMinimum](PlanarCycles/Rational.lean) use rational triples and a rational normal. Both minimum predicates require a witness of the stated length and a lower bound for every allowed list. They assign no placeholder value to an empty family.
* [InT](PlanarCycles/Prime.lean) expresses the condition on $T$ above. The scaled minimum predicates also make sense outside $T$.
* [rational_square_iff](PlanarCycles/Realization.lean) proves that for positive integers $a,b$, the ratio $a/b$ is a rational square exactly when $a x^2=b y^2$ for some positive integers $x,y$.

Any affine plane containing the steps contains their average, which is zero. Two independent steps give a normal by their cross product. In rank one, cross a nonzero step with a coordinate vector outside its line. In rank zero, any coordinate vector works.

### Scope of the constructions

In B and C the construction allows an extra odd factor in the scale. This preserves the squarefree part. The fixed scale in Section 7 relies on a [separate lattice argument](../Coplanar.pdf#page=6). The full admissibility criterion and lattice argument in Sections 5 and 6 are outside this formalization.

## Exact examples

| $t$ | $f(t)=f_{\mathbb Q}(t)$ | Proof |
| ---: | ---: | --- |
| 90 | 7 | [Integer list](PlanarCycles/Short.lean) and [rational_minimum_ninety](PlanarCycles/Rational.lean) |
| 198 | 11 | [minimum_198](PlanarCycles/Examples.lean) |
| 2050 | 13 | [minimum_2050](PlanarCycles/Examples.lean) |
| 2550 | 17 | [minimum_2550](PlanarCycles/Examples.lean) |
| 4750 | 19 | [minimum_4750](PlanarCycles/Examples.lean) |

For composite inputs the lattice results use scaled squared lengths.

| Rational minimum | Lattice minimum | Lean declaration |
| --- | --- | --- |
| $f_{\mathbb Q}(370)=11$ | $f(3^2\cdot370)=11$ | [`composite_counterexample` and `composite_minimum_3330`](PlanarCycles/CompositeExample.lean) |
| $f_{\mathbb Q}(636670)=19$ | $f(5^2\cdot636670)=19$ | [`composite_minimum_19`](PlanarCycles/CompositeExamples.lean) |
| $f_{\mathbb Q}(257777470)=59$ | $f(15^2\cdot257777470)=59$ | [`composite_minimum_59`](PlanarCycles/CompositeExamples.lean) |

[Download PrimeWalks.html](https://github.com/JonRad2001/coplanar-odd-cycles/releases/download/supplement-20270101/PrimeWalks.html) and open it locally in a browser for all 668 odd primes through 4999 and the three composite examples. The [HTML data check](../verify_prime_walks.py) and the [addendum check](../check_composite.py) run independently of Lean.

## Build and verification

Run the following commands in `Lean/`. Use [Lean 4.33.1](lean-toolchain), Git and the revisions in the [manifest](lake-manifest.json), including Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Receipt.lean
lake env lean ReceiptC.lean
lake env leanchecker -v PlanarCycles
```

The last four commands produce three axiom reports and replay the library with Lean's own kernel.

* [Audit.lean](Audit.lean) covers the explicitly named library declarations.
* [Receipt.lean](Receipt.lean) preserves the original selection for Theorem B.
* [ReceiptC.lean](ReceiptC.lean) selects 16 theorems on A, C and composite inputs for local checking. This selection has no external confirmation.

### Serial verification

[verify.py](verify.py) uses Python 3.10 or later, Git and the compiled dependencies. It checks the Lean version and pinned Git revisions, inspects sources and imports, compiles the library serially and checks all three reports. It verifies the theorem names and declaring modules in both selections. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Add `--replay` to replay all project modules, including compiler-generated declarations.

```sh
python verify.py --replay
```

By default the build is temporary. To keep it, supply a new or empty directory with `--build-to`. To repeat the checks without recompiling the library, use `--built` on that directory in a separate run.

```sh
python verify.py --build-to objects --replay
python verify.py --built objects --replay
```

A successful `--build-to` run records a source and configuration digest. The `--built` option checks that digest when present. You can also use `--built .lake/build/lib/lean` after a current Lake build. With unstamped objects the script cannot check whether they match the sources.

Use `--lean` and `--packages` to select the Lean executable and the directory of compiled dependency checkouts. On Windows, `--wait 300` allows up to five minutes per launch for available memory. The optional `--shared-windows` adds a higher memory threshold and checks for concurrent Lean and leanchecker processes.

### Scope of the records

[Verification.txt](Verification.txt) records local checks for the revision it identifies. The [external receipt](https://isitsolved.com/lean/receipts/5c2939e63ef8) reports acceptance of Theorem B and the other original selections **only at [commit `70ed3fb`](https://github.com/JonRad2001/coplanar-odd-cycles/tree/70ed3fb6715dfe02d1478ec2051a1978fdedc12c)**. It does not cover later changes or certify the interpretation of Question 2.

## Sources and license

Jonathan Radeck leads the project. GPT-6.3 Astra in Codex prepared the integrated formalization. The earlier conic and triangle arguments are credited in [NOTICE](NOTICE) and [Proof.md](Proof.md). See the [Apache License 2.0](LICENSE).
