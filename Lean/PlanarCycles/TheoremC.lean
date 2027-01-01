import PlanarCycles.ThresholdMinimum
import PlanarCycles.EligibleWalk

/-!
# The rational minimum at twice an odd prime

The threshold formulation treats an empty residue class as having
infinite minimum. It does not require the existence of either class
5 or class 7 separately.
-/

namespace PlanarCycles

/-- A rational planar walk of length at most `k` exists exactly when an
eligible prime in class 3, or eligible primes in both classes 5 and 7,
occur by `k`. All classes are taken modulo 8. -/
theorem qwalk_le_iff_primeThreshold {p k : ℕ} (hp : p.Prime) (ho : Odd p) :
    (∃ L : List QVec, QWalk (2 * p) L ∧ L.length ≤ k) ↔ PrimeThreshold p k :=
  qwalk_le_iff_primeThreshold_of_eligible_walk (fun hr => eligible_walk hp ho hr) ho

/-- Theorem C. The rational minimum is prime, is not 1 modulo 8, and
has the sublevel sets of `min(a₃, max(a₅, a₇))`, where `aᵢ` is the least
eligible prime in class `i` whenever the class is nonempty. -/
theorem theorem_C {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ k : ℕ, QMinimum (2 * p) k ∧ k.Prime ∧ k % 8 ≠ 1 ∧
      ∀ n : ℕ, k ≤ n ↔ PrimeThreshold p n :=
  theorem_C_of_eligible_walk (fun hr => eligible_walk hp ho hr) ho

end PlanarCycles
