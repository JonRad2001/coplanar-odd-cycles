import PlanarCycles.CompositeParameter
import PlanarCycles.CompositeExample

/-!
# An infinite family beyond the prime hypothesis

All parameters in the family are composite. Each gives threshold seven
in the prime test and rational minimum eleven. The integral minimum is
also eleven after multiplying the squared step length by nine.
-/

namespace PlanarCycles

/-- The lower bound at `2*m` applies to every integral walk at `18*m`
after dividing its vectors by three. -/
theorem composite_scaled_minimum (n : ℕ) : Minimum (18*compositeParameter n) 11 := by
  refine ⟨composite_scaled_walk n, ?_⟩
  intro L hL
  rw [composite_scale n] at hL
  have hw := (rational_walk_iff (by decide : 0 < 3)).mpr hL
  exact (composite_lower (compositeParameter_mod n) hw).trans_eq (List.length_map _)

/-- The prime threshold and the rational minimum differ at every member
of this strictly increasing family, starting with `m = 185`. -/
theorem composite_family (n : ℕ) :
    ¬ (compositeParameter n).Prime ∧
    (∀ k : ℕ, PrimeThreshold (compositeParameter n) k ↔ 7 ≤ k) ∧
    QMinimum (2*compositeParameter n) 11 :=
  ⟨compositeParameter_not_prime n, fun _ => composite_threshold (compositeParameter_mod n),
    ⟨composite_upper n, fun _ => composite_lower (compositeParameter_mod n)⟩⟩

/-- Infinitely many distinct odd composite parameters in the stated class
exhibit the gap, with both minima witnessed at the indicated scales. -/
theorem infinite_composite_threshold_gap :
    Set.Infinite {m : ℕ | Odd m ∧ ¬ m.Prime ∧ InT (2*m) ∧
      (∀ k : ℕ, PrimeThreshold m k ↔ 7 ≤ k) ∧ QMinimum (2*m) 11 ∧ Minimum (18*m) 11} := by
  refine (Set.infinite_range_of_injective compositeParameter_strictMono.injective).mono ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨hn, ht, hq⟩ := composite_family n
  exact ⟨compositeParameter_odd n, hn, compositeParameter_inT n, ht, hq,
    composite_scaled_minimum n⟩

end PlanarCycles
