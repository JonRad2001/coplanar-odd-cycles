import PlanarCycles.Rational

/-! # Finite certificates for additional minima -/

namespace PlanarCycles

theorem finite_test {b r E : ℕ} (hb : 0 < b) (hb' : b ≤ 7)
    (test : ∀ p : Fin r, p.val.Prime → p.val % 2 = 1 →
      ∀ i : Fin p.val, p.val ∣ i.val ^ 2 + E → p.val ∣ b) :
    SmallPrimeCondition r E := by
  refine ⟨b, hb, hb', ?_⟩
  intro p hp ho hlt hsq
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hy, hx⟩ := hsq
  have hy' : (y : ZMod p) ≠ 0 := fun h => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h)
  let a := (x : ZMod p) / y
  have ha : a ^ 2 + (E : ZMod p) = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    push_cast at hx
    dsimp [a]
    field_simp
    linear_combination hx
  apply test ⟨p,hlt⟩ hp (Nat.odd_iff.mp ho) ⟨a.val, a.val_lt⟩
  change p ∣ a.val ^ 2 + E
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val]
  exact ha

theorem inert_once {p k : ℕ} (hp : p.Prime) (ho : Odd p) (hp₃ : p % 3 = 2)
    (hk : k ≠ 0) (hd : ¬ p ∣ k) (hm : p * k % 4 = 2) : InT (p*k) := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨hm, p, hp, ho, hp₃, ?_⟩
  rw [padicValNat.mul hp.ne_zero hk, padicValNat.self hp.one_lt, padicValNat.eq_zero_of_not_dvd hd]
  decide

theorem certified_minimum {s c E : ℕ} {n e : Vec} (h : Frame s c E n e)
    (ht : InT (c^2 * E)) (hr : SmallPrimeCondition (s + 2*c) E) :
    Minimum (c^2 * E) (s + 2*c) ∧ QMinimum (c^2 * E) (s + 2*c) :=
  ⟨frame_minimum h ht hr, frame_rational_minimum h ht hr⟩

theorem minimum_198 : Minimum 198 11 ∧ QMinimum 198 11 := by
  have h : Frame 5 3 22 ⟨3,1,1⟩ ⟨2,-3,-3⟩ :=
    ⟨by decide, by decide, by decide, by decide, ⟨by decide, by decide, by decide⟩,
      by decide, by decide⟩
  exact certified_minimum h
    (inert_once (p := 11) (k := 18) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (finite_test (b := 1) (by decide) (by decide) (by decide))

theorem minimum_2050 : Minimum 2050 13 ∧ QMinimum 2050 13 := by
  have h : Frame 3 5 82 ⟨9,3,1⟩ ⟨1,0,-9⟩ :=
    ⟨by decide, by decide, by decide, by decide, ⟨by decide, by decide, by decide⟩,
      by decide, by decide⟩
  exact certified_minimum h
    (inert_once (p := 41) (k := 50) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (finite_test (b := 7) (by decide) (by decide) (by decide))

theorem minimum_2550 : Minimum 2550 17 ∧ QMinimum 2550 17 := by
  have h : Frame 7 5 102 ⟨7,1,1⟩ ⟨2,-7,-7⟩ :=
    ⟨by decide, by decide, by decide, by decide, ⟨by decide, by decide, by decide⟩,
      by decide, by decide⟩
  exact certified_minimum h
    (inert_once (p := 17) (k := 150) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (finite_test (b := 3) (by decide) (by decide) (by decide))

theorem minimum_4750 : Minimum 4750 19 ∧ QMinimum 4750 19 := by
  have h : Frame 9 5 190 ⟨3,3,1⟩ ⟨9,-10,3⟩ :=
    ⟨by decide, by decide, by decide, by decide, ⟨by decide, by decide, by decide⟩,
      by decide, by decide⟩
  have ht : InT 190 :=
    inert_once (p := 5) (k := 38) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  exact certified_minimum h (ht.scale_odd (by decide : Odd 5))
    (finite_test (b := 5) (by decide) (by decide) (by decide))

end PlanarCycles
