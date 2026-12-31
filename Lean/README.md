# Odd coplanar vector cycles in three dimensions

Lean 4.33.1 formalization of the prime realization result and related theorems from Jonathan Radeck's paper *Odd coplanar vector cycles in three dimensions*, **iis:2612.02141**. The [proof outline](Proof.md) describes the route used here and the differences from the paper.

**For every prime $r\ge 7$, infinitely many distinct rational square classes contain a positive integer $t\in T$ with $f(t)=f_{\mathbb Q}(t)=r$.** Both minima remain $r$ at $u^2t$ for every positive integer $u$. If $u$ is odd, $u^2t$ also lies in $T$.

Theorem B also prescribes the entire squarefree part of each $t$. There is an odd positive integer $k$ with one of the following factorizations.

| Residue of $r$ | Squared norm $t$ | Squarefree part |
| --- | --- | --- |
| $r\not\equiv1\pmod8$ | $2Pk^2$ | $2P$ |
| $r\equiv1\pmod8$ | $2pPk^2$ | $2pP$ |

Here $P>r$ is an odd prime. In the second row, $p$ is another odd prime distinct from $P$. The formal statement also gives the rational minimum $r$ at the squarefree part itself.

We write $f(t)$ for the least odd length of a list of coplanar integer vectors of squared norm $t$ with zero sum. The corresponding minimum for rational vectors is $f_{\mathbb Q}$. Repeated steps are allowed.

## Main statements

Import `PlanarCycles` or just [PlanarCycles.TheoremB](PlanarCycles/TheoremB.lean). The only hypotheses on the requested minimum are that $r$ is prime and $7\le r$.

```lean
import PlanarCycles

#check PlanarCycles.theorem_B
#check PlanarCycles.prime_realization
#check PlanarCycles.prime_realization_scaled
#check PlanarCycles.prime_square_classes
```

| Theorem in the namespace `PlanarCycles` | Conclusion |
| --- | --- |
| [theorem_B](PlanarCycles/TheoremB.lean) | The entire Theorem B statement with both squarefree parts, strict growth and all positive integer dilations. |
| `prime_realization` | There is a common $t\in T$ realizing both minima. |
| `prime_realization_scaled` | A single choice of $t$ works at every positive integer scale. |
| `prime_square_classes` | There is a strictly increasing sequence of such $t$ with all these scaling properties. For $i\ne j$ the ratio $t_i/t_j$ is not a square in $\mathbb Q$. |
| [prime_minimum_scaled](PlanarCycles/PrimeMinimum.lean) | For any prescribed bound $N$, one can also require a prime $P>\max(N,r)$ with $P\equiv2\pmod3$ and $v_P(t)=1$. |

The proof of `theorem_B` combines [prime selection](PlanarCycles/RefinedSelection.lean), an [integral normal and a perpendicular vector](PlanarCycles/Perpendicular.lean), and [control of the denominator and the minimum](PlanarCycles/RefinedMinimum.lean). All three steps are proved in Lean. The other four results use an independent construction in [Realization.lean](PlanarCycles/Realization.lean) and [PrimeMinimum.lean](PlanarCycles/PrimeMinimum.lean). The prime of valuation exactly one in that construction need not serve as the separating prime in the refined proof.

## Definitions and scope

The problem is the odd-length reading of [Brouwer, Joe and Noble, *Odd vector cycles in* $\mathbb Z^m$, Question 2, page 14](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=14). The sentence before the question and its example at 10 indicate the odd-length condition. Page 2 defines $T$.

* [Walk, Minimum and Triple](PlanarCycles/Criterion.lean) use triples of integers. A walk is a list of odd length with all squared norms equal, three zero coordinate sums and one nonzero normal perpendicular to every entry. Its length counts entries, including repetitions. The plane passes through the origin. There are no distinctness conditions on steps or partial sums.
* [QWalk and QMinimum](PlanarCycles/Rational.lean) use rational triples and a rational normal. Both minimum predicates require a witness of the stated length and a lower bound for every allowed list. They assign no placeholder value to an empty family.
* [InT](PlanarCycles/Prime.lean) requires $t\equiv2\pmod4$ and an odd valuation at some odd prime $p\equiv2\pmod3$. The scaled minimum predicates also make sense outside $T$. Membership in $T$ implies positivity.
* [rational_square_iff](PlanarCycles/Realization.lean) proves that for positive integers $a,b$, the ratio $a/b$ is a rational square exactly when $a x^2=b y^2$ for some positive integers $x,y$.

The normal convention agrees with ordinary coplanarity. A nonempty zero-sum list has barycenter zero, so any affine plane containing its entries passes through zero. Two independent steps give a normal by their cross product. In rank one, cross a nonzero step with a coordinate vector outside its line. In rank zero, any nonzero coordinate vector works. These observations explain the model. The formal statements use the normal definitions directly.

### Connection to the paper

| Part of the preprint | Formal coverage |
| --- | --- |
| Theorem A | [Three-vector criterion](PlanarCycles/Criterion.lean), explicit construction of length at most $3t$, [strict bound $f(t)<t$](PlanarCycles/Bounds.lean) whenever $t\in T$ and the lattice minimum exists, and the [lower bound seven](PlanarCycles/Short.lean) for every such odd list, [also over the rationals](PlanarCycles/Rational.lean). |
| Theorem B | All conclusions, including the prescribed squarefree part. The formal proof allows a further odd denominator in the perpendicular vector. |
| Further results | [Nonexistence for $t=2m\in T$ with $m$ prime, and unboundedly many such cases](PlanarCycles/Prime.lean). The short examples below give exact minima over both domains. |

**Limits.** Theorem B specifies the squarefree part. Our proof gives $k=cL$ with $c=(r+d)/4$ and $L$ an odd positive integer. It does not assert that $L$ can be taken to be one. The universal existence of the rational minimum on $T$, the stronger numerical upper bound in Theorem A, the full admissibility and lattice arguments of Sections 5 and 6, the formula in Theorem C, and the remaining example searches are outside this library. This is a partial formalization of the paper.

## Exact examples

| $t$ | $f(t)=f_{\mathbb Q}(t)$ | Proof |
| ---: | ---: | --- |
| 90 | 7 | [Integer list](PlanarCycles/Short.lean) and [rational_minimum_ninety](PlanarCycles/Rational.lean) |
| 198 | 11 | [minimum_198](PlanarCycles/Examples.lean) |
| 2050 | 13 | [minimum_2050](PlanarCycles/Examples.lean) |
| 2550 | 17 | [minimum_2550](PlanarCycles/Examples.lean) |
| 4750 | 19 | [minimum_4750](PlanarCycles/Examples.lean) |

## Build and verification

Run the following commands in this directory, the repository's `Lean/` subdirectory. The toolchain is pinned to Lean 4.33.1 and the [manifest](lake-manifest.json) pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its eight dependencies. A fresh setup needs the Lean toolchain, Git and access to those dependencies.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Receipt.lean
lake env leanchecker -v PlanarCycles
```

The default target covers the root and all its submodules. [Receipt.lean](Receipt.lean) identifies 16 selected public theorems with their declaring modules. The serial check also verifies those module assignments. [Audit.lean](Audit.lean) prints axiom dependencies for all explicitly named library declarations. The Lean distribution's leanchecker replays project modules with the imported dependencies. It uses Lean's own kernel.

For a separate serial check, [verify.py](verify.py) uses Python 3.10 or later, Git, the specified Lean installation and an existing compiled dependency cache. It verifies all nine Git revisions, compiles the library into a new temporary directory, checks both reports and can replay all project modules.

```sh
python verify.py --replay
```

Pass `--lean /path/to/lean --packages /path/to/.lake/packages` to select another local installation of the pinned tools and dependencies. For a faster audit of existing objects after a successful Lake build, add `--built .lake/build/lib/lean`. This option skips compilation and requires objects corresponding to the current source. On Windows the script waits for a memory reserve of 5 GiB of available commit and 2 GiB of physical memory. The optional `--wait 300` allows up to five minutes per launch. On a shared Windows host, `--shared-windows` additionally checks for 8500 MiB of available commit and fewer than two active Lean or leanchecker processes using Windows PowerShell.

The audit permits only `propext`, `Classical.choice` and `Quot.sound`. It counts explicit source declarations. Compiler-generated auxiliaries are covered by replay at the module level. See the [verification record](Verification.txt) for the local check.

## Sources and license

Jonathan Radeck leads the project. GPT-6.3 Astra in Codex prepared the integrated formalization. The earlier conic and triangle arguments are credited in [NOTICE](NOTICE) and [Proof.md](Proof.md). See the [Apache License 2.0](LICENSE).
