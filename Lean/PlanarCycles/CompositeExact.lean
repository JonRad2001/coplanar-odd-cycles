import PlanarCycles.PrimeFormula
import PlanarCycles.CompositeExample
import PlanarCycles.CompositeBound
import PlanarCycles.CompositeExactProgression
import PlanarCycles.CompositeExactUpper

/-!
# Prescribed rational minima with the prime formula fixed at seven

For each prime r congruent to 11 or 19 modulo 40 there are infinitely
many squarefree composite parameters 5P with rational minimum r at
squared step length 10P. The min-max expression for primes evaluated
at 5P is always seven on these examples.
-/

namespace PlanarCycles

/-- For every target prime in either of the two indicated residue classes,
infinitely many P give the prescribed minimum at 10P while the formula
evaluated at 5P stays at seven. -/
theorem composite_exact_minimum {r : ℕ} (hr : r.Prime) (hclass : r % 40 = 11 ∨ r % 40 = 19) :
    Set.Infinite {P : ℕ | P.Prime ∧ r < P ∧ P % 210 = 37 ∧
      Squarefree (5 * P) ∧ ¬ Nat.Prime (5 * P) ∧ InT (10 * P) ∧
      min (a (5 * P) 3) (max (a (5 * P) 5) (a (5 * P) 7)) = (7 : WithTop ℕ) ∧
      QMinimum (10 * P) r} := by
  have hr7 : 7 < r := by omega
  have h8 : r % 8 = 3 := by omega
  have h5 : r % 5 = 1 ∨ r % 5 = 4 := by omega
  refine Set.infinite_of_not_bddAbove (not_bddAbove_iff.mpr fun N => ?_)
  obtain ⟨P, hp, hlt, hres, hdiv, hexcl⟩ := composite_exact_progression hr hr7 N
  have ho : Odd P := Nat.odd_iff.mpr (by omega)
  have hs : Squarefree (5 * P) := Nat.squarefree_mul_iff.mpr
    ⟨(Nat.coprime_primes Nat.prime_five hp).mpr (by omega), Nat.prime_five.squarefree, hp.squarefree⟩
  have ht : InT (10 * P) :=
    (congrArg InT (Nat.mul_assoc 5 2 P)).mpr
      (inert_once Nat.prime_five (by decide) (by decide) (by omega) (by omega) (by omega))
  have ha : 5 * P % 1050 = 185 := by omega
  have hf := (prime_formula_eq_iff (p := 5 * P) (k := 7)).mpr
    (fun n => (composite_threshold (k := n) ha).symm)
  refine ⟨P, ⟨hp, (le_max_right _ _).trans_lt hlt, hres, hs,
    Nat.not_prime_mul Nat.prime_five.ne_one hp.ne_one, ht, hf.symm,
    composite_exact_upper hr h8 h5 hp ho hdiv, ?_⟩, (le_max_left _ _).trans_lt hlt⟩
  intro L hL
  exact Nat.le_of_pred_lt (composite_bound hres hexcl hL)

/-- Each of the two target classes in `composite_exact_minimum` contains
infinitely many primes, by Dirichlet's theorem. -/
theorem composite_exact_targets {i : ℕ} (hi : i = 11 ∨ i = 19) :
    Set.Infinite {r : ℕ | r.Prime ∧ r % 40 = i} := by
  rcases hi with rfl | rfl
  · exact Nat.infinite_setOfPred_prime_and_modEq (by decide : 40 ≠ 0)
      (by decide : Nat.Coprime 11 40)
  · exact Nat.infinite_setOfPred_prime_and_modEq (by decide : 40 ≠ 0)
      (by decide : Nat.Coprime 19 40)

end PlanarCycles
