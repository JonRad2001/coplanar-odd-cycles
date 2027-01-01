import PlanarCycles.SharpBound
import PlanarCycles.RationalExistence

/-!
# Theorem A of Odd coplanar vector cycles in three dimensions

The determinant criterion decides whether the integral minimum exists.
For squared lengths in T, the rational minimum is at least seven.
Whenever the integral minimum exists, it lies between the rational
minimum and the strict upper bound, given here in squared form.
-/

namespace PlanarCycles

open scoped Classical in
/-- Minimize over lengths of all integral walks, without restricting
the number of different directions. -/
theorem minimum_iff_exists_walk {t : ℕ} : (∃ k : ℕ, Minimum t k) ↔ ExistsWalk t :=
  ⟨fun ⟨_, ⟨L, hL, _⟩, _⟩ => ⟨L, hL⟩,
   fun ⟨L, hL⟩ =>
    have hex : ∃ k : ℕ, ∃ M : List Vec, Walk t M ∧ M.length = k := ⟨L.length, L, hL, rfl⟩
    ⟨Nat.find hex, Nat.find_spec hex, fun M hM => Nat.find_min' hex ⟨M, hM, rfl⟩⟩⟩

/-- Separate the existence of a rational minimum from the comparison
of minima. Every integral walk lifts to a rational walk of the same length. -/
theorem theorem_A_of_rational_existence {t : ℕ} (ht : t % 4 = 2)
    (hex : ∃ k : ℕ, QMinimum t k) :
    ((∃ k : ℕ, Minimum t k) ↔ ∃ a b c, Triple t a b c) ∧
    (InT t → ∃ k : ℕ, QMinimum t k ∧ 7 ≤ k ∧
      ∀ j : ℕ, Minimum t j → k ≤ j ∧ 44 * j^2 < 27 * t^2) :=
  ⟨minimum_iff_exists_walk.trans (criterion ht),
   fun hT =>
    let ⟨k, hk⟩ := hex
    let ⟨_, hL, hlen⟩ := hk.1
    ⟨k, hk, (rational_seven_le hT hL).trans_eq hlen, fun _ hj =>
      let ⟨_, hM, hlenM⟩ := hj.1
      ⟨(hk.2 _ (lift_walk hM)).trans_eq ((List.length_map (rational 1)).trans hlenM),
        sharp_minimum hT hj⟩⟩⟩

/-- Theorem A. The strict upper bound is the square of the inequality
`j < 3√3 / (2√11) * t`, after clearing the denominator. -/
theorem theorem_A {t : ℕ} (ht : t % 4 = 2) :
    ((∃ k : ℕ, Minimum t k) ↔ ∃ a b c, Triple t a b c) ∧
    (InT t → ∃ k : ℕ, QMinimum t k ∧ 7 ≤ k ∧
      ∀ j : ℕ, Minimum t j → k ≤ j ∧ 44 * j^2 < 27 * t^2) :=
  theorem_A_of_rational_existence ht (rational_existence ht)

end PlanarCycles
