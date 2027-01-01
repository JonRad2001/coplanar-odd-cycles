import PlanarCycles.PrimeThreshold
import PlanarCycles.Assemble
import PlanarCycles.Examples

/-!
# A composite obstruction to the prime formula

For parameters congruent to 185 modulo 1050, the eligible primes give
threshold seven, yet every rational walk has at least eleven steps.
The obstruction comes from the common prime 5 of the squared step length
and the squarefree normal parameter 35. Taking a cross product detects
a nonsquare even though the original eligibility test allows zero.

At 185 the bound is sharp. Each integral step has squared norm 3330.
Dividing its coordinates by three gives the rational witness at 370.
-/

namespace PlanarCycles

/-- If a prime of the normal parameter also divides the step parameter,
test the product after removing the common square. Crossing a step with
the normal multiplies its squared norm by that of the normal. The new
scale may itself be divisible by the prime. -/
theorem normal_cross_residue {q d l t c E : ℕ} (hq : q.Prime) (hd : q ∣ d)
    (hs : Squarefree d) {n v : Vec} (hn : sq n = (d : ℤ) * (l : ℤ) ^ 2)
    (hn' : 0 < sq n) (hc : 0 < c) (hv : sq v = ((c ^ 2 * t : ℕ) : ℤ))
    (hperp : dot n v = 0) (he : d * t = q ^ 2 * E) : NegSquare q E := by
  have hl : 0 < l := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hn
    exact hn'.ne' hn
  have hw : sq (cross n v) = (((q * l * c) ^ 2 * E : ℕ) : ℤ) := by
    have e : (d : ℤ) * t = (q : ℤ) ^ 2 * E := by exact_mod_cast he
    rw [cross_sq, hperp, hn, hv]
    push_cast
    linear_combination ((l : ℤ) * c) ^ 2 * e
  exact normal_residue hq hd hs hn hn' (Nat.mul_pos (Nat.mul_pos hq.pos hl) hc) hw
    ((dot_comm _ _).trans (cross_left n v))

/-- Below length eleven, every prime of the squarefree normal parameter
is one of 3, 5 and 7. Of the divisors of 105 only 35 is at least eleven
and congruent to three modulo eight. -/
theorem NormalData.eq_thirtyFive_of_short {M : List Vec} {n : Vec} {d l : ℕ}
    (hn : NormalData M n d l) (hlen : M.length < 11) : d = 35 := by
  have hd : d ∣ 105 := by
    apply squarefree_divides hn.squarefree (by decide)
    intro q hq hqd
    have test : ∀ p : Fin 11, p.val.Prime → p.val % 2 = 1 → p.val ∣ 105 := by decide
    exact test ⟨q, (hn.factor q hq hqd).trans_lt hlen⟩ hq (Nat.odd_iff.mp (hn.odd_prime hq hqd))
  have hlarge := hn.large
  have hres := hn.residue
  obtain ⟨k, hk⟩ := hd
  have hkle : 11 * k ≤ 105 := hk.symm ▸ Nat.mul_le_mul_right k hlarge
  have hmod : 105 % 8 = 3 * (k % 8) % 8 := by rw [hk, Nat.mul_mod, hres]
  have hk3 : k = 3 := by omega
  subst k
  omega

/-- A common certificate for the obstructions at 3 and 5. -/
theorem not_negSquare_of_two {q E : ℕ} (hq : q.Prime) (he : q ∣ E + 2)
    (htest : ∀ z : ZMod q, z ^ 2 ≠ 2) : ¬ NegSquare q E := by
  intro h
  obtain ⟨z, hz⟩ := (Produce.negsquare_cast hq h).exists_sq
  have he' := (ZMod.natCast_eq_zero_iff _ _).mpr he
  rw [Nat.cast_add, Nat.cast_ofNat] at he'
  exact htest z (hz.symm.trans (neg_eq_of_add_eq_zero_right he'))

/-- The factor 5 occurs exactly once in the squared step length.
For a short walk the normal parameter would be 35. The rotated step
then forces the impossible square root of 2 modulo 5. -/
theorem composite_lower {a : ℕ} (ha : a % 1050 = 185) {L : List QVec}
    (h : QWalk (2 * a) L) : 11 ≤ L.length := by
  have ht : InT (2 * a) := by
    rw [show 2 * a = 5 * (2 * a / 5) by omega]
    exact inert_once (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  obtain ⟨c, hc, M, hm, hlen⟩ := clear_walk h
  have ht' := ht.scale_odd hc
  obtain ⟨n, d, l, hn⟩ := walk_normal ht' hm
  by_contra! hshort
  have hd := hn.eq_thirtyFive_of_short (hlen.trans_lt hshort)
  subst d
  obtain ⟨v, hv, _⟩ := representatives ht'.1 hm
  have he : 35 * (2 * a) = 5 ^ 2 * (14 * (a / 5)) := by omega
  have hs := normal_cross_residue (by decide : Nat.Prime 5) (by decide) hn.squarefree
    hn.norm hn.positive hc.pos (hm.norm v hv) (hn.perp v hv) he
  exact not_negSquare_of_two (by decide) (by omega) (by decide) hs

/-- The eligibility test allows zero modulo 5 and one modulo 7.
The class 3 contributes nothing below seven. -/
theorem composite_threshold {a k : ℕ} (ha : a % 1050 = 185) :
    PrimeThreshold a k ↔ 7 ≤ k := by
  constructor
  · rintro (⟨q, hq, h8, he, hk⟩ | ⟨_, q, _, h8, _, hk⟩)
    · by_contra! h
      have hq3 : q = 3 := by omega
      subst q
      exact not_negSquare_of_two hq (by omega) (by decide) he
    · omega
  intro hk
  have h5 : NegSquare 5 (2 * a) := by
    refine ⟨0, 1, by decide, ?_⟩
    simp only [zero_pow (by decide : 2 ≠ 0), one_pow, mul_one, zero_add]
    omega
  have h7 : NegSquare 7 (2 * a) := by
    refine ⟨1, 1, by decide, ?_⟩
    simp only [one_pow, mul_one]
    omega
  exact .inr ⟨⟨5, by decide, rfl, h5, by omega⟩, ⟨7, by decide, rfl, h7, hk⟩⟩

/-- The frame has five copies of (27,45,-24), three of (-49,-20,23)
and three of (4,-55,17). All are perpendicular to (1,1,3). Dividing
any integral walk at 3330 by three transfers the lower bound at 370. -/
theorem composite_minimum_3330 : Minimum 3330 11 := by
  have hf : Frame 5 3 370 ⟨1,1,3⟩ ⟨9,15,-8⟩ :=
    ⟨by decide, by decide, by decide, by decide, ⟨by decide, by decide, by decide⟩,
      by decide, by decide⟩
  refine ⟨⟨_, frame_walk hf, frame_length _ _ _ _⟩, ?_⟩
  intro L hL
  have hw : QWalk (2 * 185) (L.map (rational 3)) :=
    (rational_walk_iff (by decide : 0 < 3)).mpr hL
  simpa only [List.length_map] using composite_lower rfl hw

/-- At the composite parameter 185 the prime threshold is seven but
the rational minimum is eleven. No integral minimum at 370 is asserted. -/
theorem composite_counterexample :
    (¬ Nat.Prime 185) ∧ (∀ k : ℕ, PrimeThreshold 185 k ↔ 7 ≤ k) ∧ QMinimum 370 11 := by
  obtain ⟨L, hL, hlen⟩ := composite_minimum_3330.1
  refine ⟨Nat.not_prime_mul (a := 5) (b := 37) (by decide) (by decide),
    fun _ => composite_threshold rfl, ⟨⟨L.map (rational 3), ?_, ?_⟩, ?_⟩⟩
  · exact (rational_walk_iff (by decide : 0 < 3)).mpr hL
  · exact (List.length_map _).trans hlen
  · exact fun _ h => composite_lower (a := 185) rfl h

end PlanarCycles
