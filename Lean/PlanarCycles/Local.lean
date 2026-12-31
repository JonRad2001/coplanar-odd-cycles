import PlanarCycles.Rational

/-!
# Local choices of a vector in the image of the cross product

For n of nonzero squared norm modulo an odd prime q we find a vector
u = n × a of nonzero norm modulo q. The perpendicular vector n × u
gives a diagonal binary form. For the negative nonsquare condition,
only the case where the second coefficient is a square needs the
finite-field sum of two squares theorem.
-/

namespace PlanarCycles.Produce

theorem two_unit {q : ℕ} (hq : q.Prime) (ho : Odd q) : ¬ (q : ℤ) ∣ 2 := by
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    (Int.natCast_dvd_natCast.mp (show (q : ℤ) ∣ ((2 : ℕ) : ℤ) from h))
  exact absurd (he ▸ ho : Odd 2) (by decide)

/-- The three possible squared norms sum to twice the squared norm of n. -/
theorem unit_direction {q : ℕ} (hq : q.Prime) (ho : Odd q) {n : Vec}
    (hn : ¬ (q : ℤ) ∣ sq n) : ∃ a : Vec, ¬ (q : ℤ) ∣ sq (cross n a) := by
  by_contra h
  have all (a : Vec) : (q : ℤ) ∣ sq (cross n a) := by
    by_contra he
    exact h ⟨a, he⟩
  have hd : (q : ℤ) ∣ 2 * sq n := by
    rw [show 2 * sq n = sq (cross n ⟨1,0,0⟩) + sq (cross n ⟨0,1,0⟩) +
        sq (cross n ⟨0,0,1⟩) by
      simp only [sq, dot, cross, minor]
      ring]
    exact dvd_add (dvd_add (all _) (all _)) (all _)
  exact ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hd).elim (two_unit hq ho) hn

def input (n a : Vec) (x y : ℤ) : Vec :=
  diff (scale x a) (scale y (cross n a))

theorem input_image (n a : Vec) (x y : ℤ) :
    cross n (input n a x y) =
      diff (scale x (cross n a)) (scale y (cross n (cross n a))) := by
  simp only [input, cross, diff, scale, minor, Vec.mk.injEq]
  constructor
  · ring
  exact ⟨by ring, by ring⟩

theorem input_norm (n a : Vec) (x y : ℤ) :
    sq (cross n (input n a x y)) = sq (cross n a) * (x^2 + sq n * y^2) := by
  have hperp : dot n (cross n a) = 0 := (dot_comm _ _).trans (cross_left n a)
  have he : dot (scale x (cross n a)) (scale y (cross n (cross n a))) = 0 := by
    rw [dot_scale, dot_comm, dot_scale, cross_right, mul_zero, mul_zero]
  rw [input_image, sq_diff, he, sq_scale, sq_scale, cross_sq n (cross n a), hperp]
  ring

/-- If both -U and -U*D are squares then D is a square. In this last
case scale the second variable and represent a prescribed nonsquare. -/
theorem nonsquare_form {q : ℕ} [Fact q.Prime] (ho : Odd q) {U D : ZMod q}
    (hu : U ≠ 0) (hd : D ≠ 0) :
    ∃ x y : ZMod q, ¬ IsSquare (-(U * (x^2 + D*y^2))) := by
  by_cases hu' : IsSquare (-U)
  · by_cases hd' : IsSquare D
    · obtain ⟨k, hk⟩ := hd'.exists_sq
      have hk' : k ≠ 0 := by
        intro h
        apply hd
        rw [hk, h, zero_pow (by decide : 2 ≠ 0)]
      have hchar : ringChar (ZMod q) ≠ 2 := by
        rw [ZMod.ringChar_zmod_n]
        intro h
        exact absurd (h ▸ ho : Odd 2) (by decide)
      obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare hchar
      obtain ⟨x, y, he⟩ := ZMod.sq_add_sq q (-z / U)
      refine ⟨x, y / k, ?_⟩
      rw [hk, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hk'), he,
        mul_div_cancel₀ _ hu, neg_neg]
      exact hz
    · refine ⟨0, 1, fun h => hd' ?_⟩
      have h' : IsSquare ((-U)*D) := by simpa [neg_mul] using h
      have he := h'.div hu'
      rw [mul_div_cancel_left₀ D (neg_ne_zero.mpr hu)] at he
      exact he
  · exact ⟨1, 0, by simpa using hu'⟩

theorem avoid_prime {q : ℕ} (hq : q.Prime) (ho : Odd q) {n : Vec}
    (hn : ¬ (q : ℤ) ∣ sq n) :
    ∃ w : Vec, ¬ IsSquare (-(sq (cross n w) : ZMod q)) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := unit_direction hq ho hn
  have hu : (sq (cross n a) : ZMod q) ≠ 0 :=
    fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hd : (sq n : ZMod q) ≠ 0 :=
    fun h => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  obtain ⟨x, y, hxy⟩ := nonsquare_form ho hu hd
  refine ⟨input n a x.val y.val, ?_⟩
  rw [input_norm]
  push_cast
  simpa only [ZMod.natCast_zmod_val] using hxy

/-- Of the two lifts z and z+p at least one has valuation exactly one. -/
theorem simple_lift {p D z : ℤ} (hp : Prime p) (h₂ : ¬ p ∣ 2)
    (hd : ¬ p ∣ D) (hz : p ∣ z^2 + D) :
    ∃ x : ℤ, p ∣ x^2 + D ∧ ¬ p^2 ∣ x^2 + D := by
  by_cases he : p^2 ∣ z^2 + D
  · have hn : ¬ p ∣ z := by
      intro h
      have h' := dvd_sub hz (dvd_pow h (by decide : 2 ≠ 0))
      rw [add_sub_cancel_left] at h'
      exact hd h'
    refine ⟨z+p, ?_, ?_⟩
    · obtain ⟨b, hb⟩ := hz
      exact ⟨b + 2*z + p, by linear_combination hb⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha⟩ := he
      have h : p ∣ 2*z :=
        ⟨b-a-1, mul_left_cancel₀ hp.ne_zero (by linear_combination hb - ha)⟩
      exact (hp.dvd_or_dvd h).elim h₂ hn
  · exact ⟨z, hz, he⟩

theorem exact_prime {P : ℕ} (hp : P.Prime) (ho : Odd P) {n : Vec}
    (hn : ¬ (P : ℤ) ∣ sq n) (hs : ∃ z : ℤ, (P : ℤ) ∣ z^2 + sq n) :
    ∃ w : Vec, (P : ℤ) ∣ sq (cross n w) ∧ ¬ (P : ℤ)^2 ∣ sq (cross n w) := by
  obtain ⟨a, ha⟩ := unit_direction hp ho hn
  obtain ⟨z, hz⟩ := hs
  have pp := Nat.prime_iff_prime_int.mp hp
  obtain ⟨x, hx, hx'⟩ := simple_lift pp (two_unit hp ho) hn hz
  refine ⟨input n a x 1, ?_⟩
  rw [input_norm, one_pow, mul_one]
  exact ⟨dvd_mul_of_dvd_right hx _, fun h => hx' (pp.pow_dvd_of_dvd_mul_left 2 ha h)⟩

end PlanarCycles.Produce
