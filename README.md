# Odd coplanar vector cycles in three dimensions

[Preprint v1](Coplanar.pdf) · [Cite iis:2612.02141](https://isitsolved.com/journal/2612.02141/odd-coplanar-vector-cycles-in-three-dimensions) · [Lean proofs](Lean/README.md) · 31 December 2026 · [LaTeX source](Coplanar.tex)

Led by [Jonathan Radeck](https://github.com/JonRad2001)

The paper studies [Question 2 of Brouwer, Joe and Noble, p. 14](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=14). For a squared step length $t$, how few coplanar vectors can sum to zero if their number must be odd? Repetitions count. We write $f(t)$ for the lattice minimum in $\mathbb Z^3$ and $f_{\mathbb Q}(t)$ for the rational minimum in $\mathbb Q^3$.

## Seven steps or nine?

At $t=66$, take four steps in the plane $x+3y+5z=0$.

```text
a = ( 8, -1, -1)     b = (-5, -5,  4)
c = (-1,  7, -4)     d = (-7,  4, -1)
```

All four have squared length 66. On the lattice, $3a+3b+2c+d=0$ gives nine steps. Allowing rational coordinates adds the step $w=(-5/3,-20/3,13/3)$ of the same squared length. Now $a+3c+3w=0$ takes seven steps. Section 9 proves minimality in both cases, so $f(66)=9$ and $f_{\mathbb Q}(66)=7$.

## Reproduce the checks

Run [check.py](check.py) with Python 3.10 or later. It uses only the standard library.

```sh
python check.py
```

The script verifies the examples, enumerates candidate planes and tests all shorter odd lengths in the lattice examples of Section 10. For the arithmetic criterion in Section 5 it compares 2,511 pairs against direct enumeration. Exactly 811 are admissible. A successful run ends with `All checks passed.`

## Rebuild the PDF

Use Python 3.10 or later, pypdf, ReportLab and pdfLaTeX with the packages listed in [Coplanar.tex](Coplanar.tex). From the repository root run

```sh
python build.py
```

[build.py](build.py) runs pdfLaTeX three times, checks the log and page count, adds the running heads and page numbers, and writes [Coplanar.pdf](Coplanar.pdf). The diagrams are drawn in TikZ. Two builds with Python 3.13.17, pypdf 7.1.0, ReportLab 5.1.3 and MiKTeX 25.12 gave identical files. Other toolchains may produce different bytes.

## External verification of Theorem B

The [public Lean receipt](https://isitsolved.com/lean/receipts/5c2939e63ef8) reports **ACCEPTED** for [Theorem B](https://github.com/JonRad2001/coplanar-odd-cycles/blob/70ed3fb6715dfe02d1478ec2051a1978fdedc12c/Lean/PlanarCycles/TheoremB.lean) and fifteen other selected declarations. It identifies the [exact commit](https://github.com/JonRad2001/coplanar-odd-cycles/tree/70ed3fb6715dfe02d1478ec2051a1978fdedc12c) and its dependency map. The receipt concerns the Lean statements, including both prescribed squarefree parts. It leaves the full formula in Theorem C and the paper's correspondence to the question in the literature for separate review.

## Lean verification

[The Lean 4.33.1 supplement](Lean/README.md) proves Theorem B, including its prescription of the squarefree part. For each prime $r\ge7$ there are infinitely many distinct rational square classes of $t\in T$ with $f(t)=f_{\mathbb Q}(t)=r$. Both minima remain $r$ under any positive integral dilation of the steps. In the [formal statement of Theorem B](Lean/PlanarCycles/TheoremB.lean) the squarefree part is $2P$ if $r\not\equiv 1\pmod{8}$ and $2pP$ if $r\equiv 1\pmod{8}$. Here $P>r$ is prime and $p$ is a distinct odd prime. The rational minimum already equals $r$ at the squarefree part itself.

The library also proves the three-vector criterion for $t\equiv2\bmod 4$, the lower bound seven on $T$, and infinitely many cases with no lattice walk. See the [proof outline](Lean/Proof.md), [statements selected for checking](Lean/Receipt.lean) and [local verification record](Lean/Verification.txt). Run the instructions from the [Lean project](Lean/README.md) in the `Lean` subdirectory.

## Scope

The [earlier study](https://isitsolved.com/journal/2612.02140/symmetric-pentagons-and-induced-cycles-in-rational-three) treats rational cycles without a coplanarity constraint. Its Lean results concern that problem. The [preprint](Coplanar.pdf) and its finite checks stand as released. The formal supplement covers [selected results](Lean/README.md) and leaves several statements open in Lean, including the complete formula of Theorem C. Section 10 details the contributions of GPT-6.3 Astra in Codex and the additional AI checks by Gemini 4 Neon.
