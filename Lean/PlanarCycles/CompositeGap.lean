import PlanarCycles.PrimeFormula
import PlanarCycles.CompositeExample
import PlanarCycles.RationalExistence
import PlanarCycles.CompositeProgression
import PlanarCycles.CompositeBound

/-!
# An unbounded gap for squarefree composite parameters

For m = 5P with P congruent to 37 modulo 210, the prime formula evaluated
at m gives seven. By excluding all further eligible primes up to a prescribed
bound, the progression forces every rational planar walk at squared length
2m to exceed that bound. The rational minimum is nevertheless finite.
-/

namespace PlanarCycles

/-- The min-max expression stays at seven while the rational minimum
exceeds any prescribed bound, even for squarefree products of two primes. -/
theorem composite_unbounded_gap (B : ℕ) :
    ∃ P k : ℕ, P.Prime ∧ max B 7 < P ∧ P % 210 = 37 ∧
      Squarefree (5 * P) ∧ ¬ Nat.Prime (5 * P) ∧ InT (10 * P) ∧
      min (a (5 * P) 3) (max (a (5 * P) 5) (a (5 * P) 7)) = (7 : WithTop ℕ) ∧
      QMinimum (10 * P) k ∧ B < k :=
  let ⟨P, hP, hlt, hres, hexcl⟩ := composite_progression B
  have ha : 5 * P % 1050 = 185 := by omega
  have h5 : Nat.Prime 5 := by decide
  have hs : Squarefree (5 * P) := Nat.squarefree_mul_iff.mpr
    ⟨(Nat.coprime_primes h5 hP).mpr (by omega), h5.squarefree, hP.squarefree⟩
  have ht : InT (10 * P) :=
    (congrArg InT (Nat.mul_assoc 5 2 P)).mpr
      (inert_once h5 (by decide) (by decide) (by omega) (by omega) (by omega))
  have hf := (prime_formula_eq_iff (p := 5 * P) (k := 7)).mpr
    (fun n => (composite_threshold (k := n) ha).symm)
  let ⟨k, hk⟩ := rational_existence ht.1
  let ⟨L, hL, hlen⟩ := hk.1
  ⟨P, k, hP, hlt, hres, hs, Nat.not_prime_mul h5.ne_one hP.ne_one, ht, hf.symm,
    hk, (composite_bound hres hexcl hL).trans_eq hlen⟩

/-- For every B there are infinitely many such primes P for which the
finite minimum exceeds the value predicted by the formula by more than B. -/
theorem composite_unbounded_gap_infinite (B : ℕ) :
    Set.Infinite {P : ℕ | P.Prime ∧ max B 7 < P ∧ P % 210 = 37 ∧
      Squarefree (5 * P) ∧ ¬ Nat.Prime (5 * P) ∧ InT (10 * P) ∧
      min (a (5 * P) 3) (max (a (5 * P) 5) (a (5 * P) 7)) = (7 : WithTop ℕ) ∧
      ∃ k : ℕ, QMinimum (10 * P) k ∧ B + 7 < k} :=
  Set.infinite_of_not_bddAbove <| not_bddAbove_iff.mpr fun M =>
    let ⟨P, k, hP, hlt, hres, hs, hnp, ht, hf, hk, hb⟩ :=
      composite_unbounded_gap (max M (B + 7))
    ⟨P, ⟨hP, by omega, hres, hs, hnp, ht, hf, k, hk, (le_max_right _ _).trans_lt hb⟩,
      by omega⟩

end PlanarCycles
