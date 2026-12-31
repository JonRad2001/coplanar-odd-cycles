import PlanarCycles.PrimeMinimum

/-!
# Simultaneous prime minima in distinct rational square classes

The formulation here uses the ratio in ℚ directly. Internally, the
separating prime is used after clearing that ratio's denominator.
-/

namespace PlanarCycles

/-- Two positive integers are in the same rational square class exactly
when suitable positive square multiples agree. -/
theorem rational_square_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsSquare ((a : ℚ) / b) ↔
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ a * x^2 = b * y^2 := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨z, hz⟩
    have hd : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    have he : (a : ℚ) / b = ((z.num : ℚ) / z.den)^2 := by
      rw [z.num_div_den, hz]
    rw [div_pow, div_eq_div_iff hb' (pow_ne_zero 2 hd), mul_comm _ (b : ℚ)] at he
    have hi : (a : ℤ) * (z.den : ℤ)^2 = (b : ℤ) * z.num^2 := by exact_mod_cast he
    have hn : a * z.den^2 = b * z.num.natAbs^2 := by
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
        congrArg Int.natAbs hi
    have hp : 0 < z.num.natAbs := by
      have hpos := Nat.mul_pos ha (pow_pos z.den_pos 2)
      rw [hn] at hpos
      by_contra! h
      rw [show z.num.natAbs = 0 by omega] at hpos
      simp at hpos
    exact ⟨z.den, z.num.natAbs, z.den_pos, hp, hn⟩
  · rintro ⟨x, y, hx, _, he⟩
    have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    refine ⟨(y : ℚ) / x, ?_⟩
    rw [div_pow, div_eq_div_iff hb' (pow_ne_zero 2 hx'), mul_comm _ (b : ℚ)]
    exact_mod_cast he

/-- Every prime at least seven is attained simultaneously as the
integer and rational odd coplanar minimum, at the same t in T. -/
theorem prime_realization {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) :
    ∃ t : ℕ, InT t ∧ Minimum t r ∧ QMinimum t r := by
  obtain ⟨t, _, ht, _, _, _, hi, hq⟩ := prime_minimum hr hr7 0
  exact ⟨t, ht, hi, hq⟩

/-- Both minima persist at all positive integral dilations of the steps.
At odd dilations the squared length stays in T as well. -/
theorem prime_realization_scaled {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) :
    ∃ t : ℕ, InT t ∧ Minimum t r ∧ QMinimum t r ∧
      ∀ u : ℕ, 0 < u → Minimum (u^2 * t) r ∧ QMinimum (u^2 * t) r ∧
        (Odd u → InT (u^2 * t)) := by
  obtain ⟨t, _, ht, _, _, _, _, _, hscale⟩ := prime_minimum_scaled hr hr7 0
  exact ⟨t, ht, by simpa using (hscale 1 Nat.one_pos).1,
    by simpa using (hscale 1 Nat.one_pos).2.1, hscale⟩

/-- A strictly increasing sequence of squared lengths in T, no two of
which have a square ratio in ℚ. Each term realizes the same prescribed
prime minimum over both domains, also at all positive integral scales. -/
theorem prime_square_classes {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      (∀ i, InT (t i) ∧ Minimum (t i) r ∧ QMinimum (t i) r ∧
        ∀ u : ℕ, 0 < u → Minimum (u^2 * t i) r ∧ QMinimum (u^2 * t i) r ∧
          (Odd u → InT (u^2 * t i))) ∧
      ∀ i j, i ≠ j → ¬ IsSquare ((t i : ℚ) / t j) := by
  obtain ⟨t, hmono, ht, hsep⟩ := infinite_prime_minima hr hr7
  have hpos (i : ℕ) : 0 < t i := by
    have := (ht i).1.1
    omega
  exact ⟨t, hmono, ht, fun i j hij h =>
    hsep i j hij ((rational_square_iff (hpos i) (hpos j)).mp h)⟩

end PlanarCycles
