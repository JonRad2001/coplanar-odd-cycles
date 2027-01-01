import PlanarCycles.Bounds

/-!
# The strict upper bound for an integral planar walk

The Gram identity gives a sum of squares in the three scalar products.
Excluding the equilateral case makes the inequality strict. Combining it
with the common squarefree part of the cross products gives the bound
of Theorem A using only integer arithmetic.
-/

namespace PlanarCycles

namespace SharpBound

/-- After orienting two vectors so that `x ≥ 0`, the Gram identity
expresses the excess over the lower bound as a sum of two squares
with nonnegative weights. The first term is strictly positive. -/
theorem gram_of_nonneg {t x y z : ℤ} (ht : 0 < t) (hx : 0 ≤ x) (hne : 2*x ≠ t)
    (hg : t^3 + 2*x*y*z = t*(x^2 + y^2 + z^2)) :
    3*t^2 < 4*(x^2 + y^2 + z^2) :=
  have htx := add_pos_of_pos_of_nonneg ht hx
  have hp : 0 < (t+x) * (4*(x^2 + y^2 + z^2) - 3*t^2) := calc
    0 < (t+x)*(2*x-t)^2 + 4*x*(y+z)^2 :=
      add_pos_of_pos_of_nonneg (mul_pos htx (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
        (mul_nonneg (mul_nonneg (by decide) hx) (sq_nonneg _))
    _ = _ := by linear_combination 4 * hg
  sub_pos.mp (pos_of_mul_pos_right hp htx.le)

/-- Reversing the middle vector negates both `x` and `y`. The two
possible equality cases are excluded by the triangle obstruction. -/
theorem gram_strict {t : ℕ} (ht : InT t) {a b c : Vec} (h : Triple t a b c) :
    3*(t : ℤ)^2 < 4*(dot a b ^ 2 + dot b c ^ 2 + dot c a ^ 2) :=
  have ht4 := ht.1
  have ht₀ : 0 < (t : ℤ) := by omega
  let ⟨m, hm⟩ : ∃ m : ℕ, t = 2*m := ⟨t/2, by omega⟩
  have hne : ¬ (dot a b = (m : ℤ) ∨ dot a b = -(m : ℤ)) :=
    no_triangle_pair (m := m) (hm ▸ ht) (hm ▸ h.na) (hm ▸ h.nb)
  (le_total 0 (dot a b)).elim
    (fun hx => gram_of_nonneg ht₀ hx (by omega) (triple_gram h))
    fun hx =>
      have hg : (t : ℤ)^3 + 2*(-dot a b)*(-dot b c)*dot c a =
          t*((-dot a b)^2 + (-dot b c)^2 + dot c a ^ 2) := by
        simpa only [mul_neg, neg_mul, neg_neg, neg_sq] using triple_gram h
      by simpa only [neg_sq] using gram_of_nonneg ht₀ (neg_nonneg.mpr hx) (by omega) hg

/-- Three-term Cauchy inequality for the actual list length, including
the sign changes encoded by the signed coefficients. -/
theorem length_sq_le (i j k : ℤ) :
    (↑(i.natAbs + j.natAbs + k.natAbs : ℕ) : ℤ)^2 ≤ 3*(i^2 + j^2 + k^2) :=
  have aux (x y z : ℤ) : (x+y+z)^2 ≤ 3*(x^2 + y^2 + z^2) := by
    linarith only [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]
  by simpa only [Int.natCast_add, Int.natAbs_pow_two] using
    aux i.natAbs j.natAbs k.natAbs

/-- The sum of the three squared cross products is strictly less
than `9*t^2/4`. Its common squarefree factor is at least eleven. -/
theorem coefficient_bound {t d : ℕ} {a b c : Vec} {i j k : ℤ}
    (ht : InT t) (h : Triple t a b c) (hd : 11 ≤ d)
    (hi : sq (cross b c) = (d : ℤ)*i^2)
    (hj : sq (cross c a) = (d : ℤ)*j^2)
    (hk : sq (cross a b) = (d : ℤ)*k^2) :
    44*(i.natAbs + j.natAbs + k.natAbs)^2 < 27*t^2 :=
  have hsum : (d : ℤ)*(i^2 + j^2 + k^2) =
      3*(t : ℤ)^2 - (dot a b ^ 2 + dot b c ^ 2 + dot c a ^ 2) := calc
    _ = sq (cross b c) + sq (cross c a) + sq (cross a b) := by
      rw [hi, hj, hk, mul_add, mul_add]
    _ = ((t : ℤ)*t - dot b c ^ 2) + (t*t - dot c a ^ 2) + (t*t - dot a b ^ 2) := by
      rw [cross_sq, cross_sq, cross_sq, h.na, h.nb, h.nc]
    _ = _ := by ring
  have hd' := mul_le_mul_of_nonneg_right (show (11 : ℤ) ≤ d by omega)
    (add_nonneg (add_nonneg (sq_nonneg i) (sq_nonneg j)) (sq_nonneg k))
  have hbound : 44*(↑(i.natAbs + j.natAbs + k.natAbs : ℕ) : ℤ)^2 < 27*(t : ℤ)^2 := by
    linear_combination 44 * length_sq_le i j k + 12 * hd' + 12 * hsum + 3 * gram_strict ht h
  by exact_mod_cast hbound

end SharpBound

/-- The construction of `short_construction` with the joint estimate on
the three coefficients. Squaring the length avoids real square roots. -/
theorem sharp_construction {t : ℕ} (ht : InT t) {a b c : Vec} (h : Triple t a b c) :
    ∃ L, Walk t L ∧ 44 * L.length^2 < 27 * t^2 :=
  have hp := sq_pos_minor h.ab
  have h8 := norm_mod_eight ht.1 h
  let ⟨d, l, he, hd, hr, hl⟩ := square_class hp h8
  have hd₃ : d ≠ 3 := fun e =>
    normal_obstruction ht (n := cross a b) (Int.natCast_pos.mpr hl).ne'
      (by simpa only [e, Nat.cast_ofNat] using he) h.na (cross_left a b)
  have hd₁ : 11 ≤ d := by omega
  have hl₁ : (l : ℤ) % 2 = 1 :=
    have hn₂ : ¬ (2 : ℤ) ∣ sq (cross a b) := by omega
    have hl₂ : ¬ (2 : ℤ) ∣ l := fun h₂ =>
      hn₂ (he.symm ▸ dvd_mul_of_dvd_right (dvd_pow h₂ (by decide : 2 ≠ 0)) (d : ℤ))
    by omega
  have hab := h.ab
  have hw : minor a b ≠ 0 := by omega
  have hdep : det c a b = 0 := det_plane hp.ne' h.dep (cross_left a b) (cross_right a b)
  let ⟨i, hi, hi'⟩ := ratio_integral hd hw (N := sq (cross b c))
    (x := (l : ℤ)*minor b c) ((cross_ratio h.dep).trans
      (by linear_combination minor b c ^ 2 * he))
  let ⟨j, hj, hj'⟩ := ratio_integral hd hw (N := sq (cross c a))
    (x := (l : ℤ)*minor c a) ((cross_ratio hdep).symm.trans
      (by linear_combination minor c a ^ 2 * he))
  have hi₁ := odd_coefficient hab hl₁ h.bc hi
  have hj₁ := odd_coefficient hab hl₁ h.ca hj
  have rel (f : Vec → ℤ) (hf : ∀ v, f (opposite v) = -f v)
      (hf' : total f (construct a b c) = 0) :
      i * f a + j * f b + (l : ℤ) * f c = 0 :=
    have hs := (total_construct f hf a b c).symm.trans hf'
    mul_left_cancel₀ hw (by linear_combination (l : ℤ) * hs + f a * hi + f b * hj)
  have hc := construct_closed h.dep
  ⟨combine a b c i j l, combine_walk h.na h.nb h.nc hp.ne' (cross_left a b)
    (cross_right a b) h.dep (by omega) (rel Vec.x (fun _ => rfl) hc.1)
    (rel Vec.y (fun _ => rfl) hc.2.1) (rel Vec.z (fun _ => rfl) hc.2.2),
    by simpa only [combine_length] using SharpBound.coefficient_bound ht h hd₁ hi' hj' he⟩

/-- A shortest integral walk satisfies the same strict inequality. -/
theorem sharp_minimum {t k : ℕ} (ht : InT t) (hk : Minimum t k) :
    44 * k^2 < 27 * t^2 :=
  let ⟨L, hL, _⟩ := hk.1
  let ⟨_, _, _, h⟩ := (criterion ht.1).mp ⟨L, hL⟩
  let ⟨M, hM, hb⟩ := sharp_construction ht h
  (Nat.mul_le_mul_left 44 (Nat.pow_le_pow_left (hk.2 M hM) 2)).trans_lt hb

end PlanarCycles
