# Odd coplanar vector cycles in three dimensions

[Preprint v1](Coplanar.pdf) · 31 December 2026 · [iis:2612.02141](https://isitsolved.com/journal/2612.02141/odd-coplanar-vector-cycles-in-three-dimensions) · [LaTeX source](Coplanar.tex) · [Lean supplement](Lean/README.md)

Led by [Jonathan Radeck](https://github.com/JonRad2001)

We study [Question 2 of Brouwer, Joe and Noble, p. 14](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=14). What is the smallest odd number of coplanar vectors of squared length $t$ that sum to zero? We require odd length because the sentence introducing the question and its example at $t=10$ both use it. Without this condition any vector and its negative would give a two-step return. Repetitions count. We write $f(t)$ for the lattice minimum in $\mathbb Z^3$ and $f_{\mathbb Q}(t)$ for the rational minimum in $\mathbb Q^3$.

## Addendum of 1 January 2027

[Read the addendum](Composite.md) · [Print version](Composite.pdf) · [BibTeX](Supplement.bib)

**The prime formula can underestimate the minimum by an arbitrarily large amount at composite inputs.** [Theorem C](Lean/PrimeFormula.md) computes $f_{\mathbb Q}(2p)$ for every odd prime $p$. The table shows what happens when we substitute a squarefree product $m=5P$ for $p$.

| Prime $P$ | Squared length $10P$ | Expression at $5P$ | Actual $f_{\mathbb Q}(10P)$ |
| ---: | ---: | ---: | ---: |
| 37 | 370 | 7 | 11 |
| 63667 | 636670 | 7 | 19 |
| 25777747 | 257777470 | 7 | 59 |

For every integer $B\ge0$, [infinitely many primes](Lean/PlanarCycles/CompositeGap.lean) $P\equiv37\pmod{210}$ make the expression equal to seven while $f_{\mathbb Q}(10P)>B+7$. We can also [prescribe the minimum](Lean/PlanarCycles/CompositeExact.lean). For each prime $r$ congruent to $11$ or $19$ modulo $40$, infinitely many primes $P>r$ give $f_{\mathbb Q}(10P)=r$ while the expression still gives seven.

A second square test modulo five rules out seven steps for these composite inputs. The addendum gives the proof and all three walks. The Lean files cover [11 steps](Lean/PlanarCycles/CompositeExample.lean) and [19 and 59 steps](Lean/PlanarCycles/CompositeExamples.lean). [check_composite.py](check_composite.py) verifies the examples.

This addendum accompanies v1. The preprint is unchanged. The addendum has not been peer reviewed and makes no claim of priority.

## Seven steps or nine?

At $t=66$, consider four vectors in the plane $x+3y+5z=0$.

```text
a = ( 8, -1, -1)     b = (-5, -5,  4)
c = (-1,  7, -4)     d = (-7,  4, -1)
```

All four have squared length 66. On the lattice, $3a+3b+2c+d=0$ gives nine steps. Allowing rational coordinates adds the step $w=(-5/3,-20/3,13/3)$ of the same squared length. Now $a+3c+3w=0$ takes seven steps. Section 9 proves minimality in both cases, so $f(66)=9$ and $f_{\mathbb Q}(66)=7$.

## The three results in the preprint

Let $T$ consist of the positive integers $t\equiv2\pmod4$ with $v_p(t)$ odd for some odd prime $p\equiv2\pmod3$.

**[A. Existence and bounds](Lean/PlanarCycles/TheoremA.lean).** For positive $t\equiv2\pmod4$ the lattice minimum exists exactly when there are three lattice vectors of squared length $t$, one of each parity type $011,101,110$, with determinant zero. A [rational walk](Lean/PlanarCycles/RationalExistence.lean) exists for every positive $t\equiv2\pmod4$. On $T$ the rational minimum is at least seven. If the lattice minimum exists there, then

$$
7\le f_{\mathbb Q}(t)\le f(t),\qquad 44f(t)^2<27t^2.
$$

**[B. Prescribing a prime minimum](Lean/PlanarCycles/TheoremB.lean).** For each prime $r\ge7$, infinitely many distinct rational square classes contain a $t\in T$ with $f(t)=f_{\mathbb Q}(t)=r$. Both minima remain $r$ under any positive integral dilation of the steps. The construction gives squarefree part $2P$ if $r\not\equiv1\pmod8$ and $2pP$ otherwise. Here $P>r$ is prime and $p$ is a distinct odd prime. The rational minimum already equals $r$ at the squarefree part itself.

**[C. The rational minimum at twice a prime](Lean/PlanarCycles/PrimeFormula.lean).** For any odd prime $p$, call an odd prime $q$ eligible if $-2p$ is a square modulo $q$, including zero. For $i=3,5,7$ let $a_i$ be the least eligible prime congruent to $i$ modulo eight. Use $\infty$ for an empty class. Then

$$
f_{\mathbb Q}(2p)=\min\bigl(a_3,\max(a_5,a_7)\bigr).
$$

For example, $f_{\mathbb Q}(10)=7$ and $f_{\mathbb Q}(22)=11$. The lattice minimum is undefined at both inputs. More generally, [Section 3](Coplanar.pdf#page=3) rules out lattice walks at $2p\in T$ for prime $p$, giving infinitely many such cases.

The [prime formula guide](Lean/PrimeFormula.md) explains the conic construction for C and the algebraic bound for A. The [prime realization guide](Lean/Proof.md) treats B.

## Explore the walks

[Download PrimeWalks.html](https://github.com/JonRad2001/coplanar-odd-cycles/releases/download/supplement-20270101/PrimeWalks.html) and open the saved file in a browser. It works offline. The same [self-contained file](PrimeWalks.html) is in this repository. Choose any of the 668 odd primes $p\le4999$ to see the first eligible primes and follow a shortest rational walk at $2p$. The largest minimum in this range is $67$, attained only at $p=3761$. A separate view shows the three composite cases above, with minima $11,19,59$.

## Reproduce the examples

Run these commands in the repository root with Python 3.10 or later. They use only the standard library.

```sh
python check.py
python check_composite.py
python verify_prime_walks.py
```

* [check.py](check.py) tests the preprint examples and searches for shorter lattice walks. It compares the criterion in Section 5 with direct enumeration for 2,511 pairs, of which 811 are admissible.
* [check_composite.py](check_composite.py) checks the eligible primes, the extra test at five and the three explicit walks in the addendum.
* [verify_prime_walks.py](verify_prime_walks.py) reads the data in the adjacent HTML file. It checks the prime and composite examples, including eligibility, step lengths, coplanarity and return to the origin, using integer arithmetic.

## Rebuild the PDFs

For the [four-page addendum](Composite.pdf), run the following command twice in the repository root. The [source](Composite.tex) includes the drawing of the 59-step walk.

~~~sh
pdflatex -no-shell-escape -halt-on-error Composite.tex
~~~

### Original preprint

Use Python 3.10 or later, pypdf, ReportLab and pdfLaTeX with the packages listed in [Coplanar.tex](Coplanar.tex). From the repository root run

```sh
python build.py
```

[build.py](build.py) runs pdfLaTeX three times, checks the log and page count, adds the running heads and page numbers, and writes [Coplanar.pdf](Coplanar.pdf). The diagrams are drawn in TikZ. Two builds with Python 3.13.17, pypdf 7.1.0, ReportLab 5.1.3 and MiKTeX 25.12 gave identical files. Other toolchains may produce different bytes.

## Lean supplement and verification

The [Lean guide](Lean/README.md) links the statements of A, B and C to their proofs and the results for composite inputs. Its [verification instructions](Lean/README.md#build-and-verification) cover all three local reports. Use [verify.py](Lean/verify.py) with `--build-to` to keep a fresh build or `--built` to check existing objects. [Verification.txt](Lean/Verification.txt) records the local checks for the revision it identifies.

The [external receipt](https://isitsolved.com/lean/receipts/5c2939e63ef8) reports acceptance of Theorem B and the other theorems selected in [Receipt.lean](Lean/Receipt.lean) **only at [commit `70ed3fb`](https://github.com/JonRad2001/coplanar-odd-cycles/tree/70ed3fb6715dfe02d1478ec2051a1978fdedc12c)**. [ReceiptC.lean](Lean/ReceiptC.lean) is a second local selection covering A, C and composite inputs. It has no external confirmation.

## Scope and credits

The [earlier study](https://isitsolved.com/journal/2612.02140/symmetric-pentagons-and-induced-cycles-in-rational-three) treats rational cycles without a coplanarity constraint. Its Lean results concern that problem. In the present supplement the construction for C allows an additional odd factor in the denominator. The exact scale in [Section 7](Coplanar.pdf#page=7) uses a further lattice argument.

Jonathan Radeck leads the project. Section 10 credits GPT-6.3 Astra in Codex for the proofs, examples, manuscript and checks, and Gemini 4 Neon for additional AI checks of the initial prime-value argument and the manuscript. GPT-6.3 Astra in Codex also prepared the addendum, interactive examples and expanded Lean proofs. The [Lean project notice](Lean/NOTICE) identifies the earlier code used in the supplement.
