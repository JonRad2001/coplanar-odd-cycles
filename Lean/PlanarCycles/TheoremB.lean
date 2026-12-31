import PlanarCycles.RefinedMinimum
import PlanarCycles.Perpendicular
import PlanarCycles.RefinedSelection

/-!
# Theorem B of Odd coplanar vector cycles in three dimensions

The squarefree part is prescribed. The two branches give explicit
factorizations including the odd square, and certify squarefreeness.
The extra odd denominator in the perpendicular construction is allowed
to carry factors of the selected primes.
-/

namespace PlanarCycles

/-- Theorem B (iis:2612.02141), including the squarefree-part refinement.
A strictly increasing sequence realizes both minima at the requested
prime. Its members have pairwise nonsquare ratios in ℚ. Positive integer
dilations preserve both minima, and odd dilations preserve membership in T.
The rational minimum also holds at the squarefree part itself. -/
theorem theorem_B {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      (∀ i, InT (t i) ∧ Minimum (t i) r ∧ QMinimum (t i) r ∧
        (∀ u : ℕ, 0 < u → Minimum (u^2 * t i) r ∧ QMinimum (u^2 * t i) r ∧
          (Odd u → InT (u^2 * t i))) ∧
        ∃ P k : ℕ, P.Prime ∧ Odd P ∧ r < P ∧ 0 < k ∧ Odd k ∧
          ((r % 8 ≠ 1 ∧ Squarefree (2*P) ∧ t i = 2*P*k^2 ∧ QMinimum (2*P) r) ∨
           (r % 8 = 1 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≠ P ∧
            Squarefree (2*p*P) ∧ t i = 2*p*P*k^2 ∧ QMinimum (2*p*P) r))) ∧
      ∀ i j, i ≠ j → ¬ IsSquare ((t i : ℚ) / t j) := by
  refine odd_valuation_sequence (Good := fun t =>
    InT t ∧ Minimum t r ∧ QMinimum t r ∧
      (∀ u : ℕ, 0 < u → Minimum (u^2 * t) r ∧ QMinimum (u^2 * t) r ∧
        (Odd u → InT (u^2 * t))) ∧
      ∃ P k : ℕ, P.Prime ∧ Odd P ∧ r < P ∧ 0 < k ∧ Odd k ∧
        ((r % 8 ≠ 1 ∧ Squarefree (2*P) ∧ t = 2*P*k^2 ∧ QMinimum (2*P) r) ∨
         (r % 8 = 1 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≠ P ∧
          Squarefree (2*p*P) ∧ t = 2*p*P*k^2 ∧ QMinimum (2*p*P) r))) ?_
  intro N
  obtain ⟨d, m, P, hd, _, hlt, hD, hm, hc, hdiv, h1, h2, ht, hsmall, hP, hgt, hshape⟩ :=
    choose_refined hr hr7 (max r N)
  have hrP : r < P := (le_max_left _ _).trans_lt hgt
  have hnP : N < P := (le_max_right _ _).trans_lt hgt
  have hP2 : P ≠ 2 := by omega
  obtain ⟨L, n, e, hL, hn, he, hne⟩ := perpendicular_scaled hD hm hc hdiv h1 h2
  obtain ⟨k, hk, ho, hrat, htk, hscale⟩ :=
    refined_frame_minima hr hr7 hd hlt hD ht hsmall hL hn he hne
  obtain ⟨hsq, hv⟩ := refined_factors hm ho hP hP2
    (hshape.imp (fun h => h.2) (fun h => h.2))
  refine ⟨2*m*k^2, P, ⟨htk, ?_, ?_, hscale, P, k, hP, hP.odd_of_ne_two hP2, hrP, hk, ho, ?_⟩,
    Nat.mul_pos (Nat.mul_pos (by decide) hm.pos) (pow_pos hk 2), hP, hnP, hv⟩
  · simpa using (hscale 1 Nat.one_pos).1
  · simpa using (hscale 1 Nat.one_pos).2.1
  · rcases hshape with ⟨hr8, rfl⟩ | ⟨hr8, p, hp, hpP, rfl⟩
    · exact Or.inl ⟨hr8, hsq, rfl, hrat⟩
    · have hp2 : p ≠ 2 := by
        intro h
        rw [h, Nat.odd_iff] at hm
        omega
      refine Or.inr ⟨hr8, p, hp, hp.odd_of_ne_two hp2, hpP, ?_⟩
      rw [mul_assoc 2 p P]
      exact ⟨hsq, rfl, hrat⟩

end PlanarCycles
