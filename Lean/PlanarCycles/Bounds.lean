import PlanarCycles.Short

/-!
# Shortening the explicit construction in T

A common squarefree part d of the three squared cross products gives
new integral signed coefficients. The bound is strict because d ≥ 11.
-/

namespace PlanarCycles

def combine (a b c : Vec) (i j k : ℤ) : List Vec :=
  copies i a ++ copies j b ++ copies k c

theorem combine_length (a b c : Vec) (i j k : ℤ) :
    (combine a b c i j k).length = i.natAbs + j.natAbs + k.natAbs := by
  simp only [combine, copies, List.length_append, List.length_replicate]

theorem combine_total (f : Vec → ℤ) (hf : ∀ v, f (opposite v) = -f v)
    (a b c : Vec) (i j k : ℤ) :
    total f (combine a b c i j k) = i * f a + j * f b + k * f c := by
  simp only [combine, total_append, total_copies f hf]

theorem combine_walk {t : ℕ} {a b c n : Vec} {i j k : ℤ}
    (ha : sq a = t) (hb : sq b = t) (hc : sq c = t)
    (hn : sq n ≠ 0) (h₁ : dot n a = 0) (h₂ : dot n b = 0) (h₃ : dot n c = 0)
    (ho : (i.natAbs + j.natAbs + k.natAbs) % 2 = 1)
    (hx : i*a.x + j*b.x + k*c.x = 0) (hy : i*a.y + j*b.y + k*c.y = 0)
    (hz : i*a.z + j*b.z + k*c.z = 0) :
    Walk t (combine a b c i j k) := by
  have hs : ∀ v ∈ combine a b c i j k, sq v = t ∧ dot n v = 0 := by
    intro v hv
    simp only [combine, List.mem_append] at hv
    rcases hv with (hv|hv)|hv
    · exact copy_step ha h₁ hv
    · exact copy_step hb h₂ hv
    · exact copy_step hc h₃ hv
  refine ⟨by rw [combine_length]; exact ho, fun v hv => (hs v hv).1, ?_,
    n, hn, fun v hv => (hs v hv).2⟩
  unfold Closed
  rw [combine_total Vec.x (fun _ => rfl), combine_total Vec.y (fun _ => rfl),
    combine_total Vec.z (fun _ => rfl)]
  exact ⟨hx, hy, hz⟩

theorem squarefree_cancel {d w x : ℕ} (hd : Squarefree d) (hw : w ≠ 0)
    (h : w ^ 2 ∣ d * x ^ 2) : w ∣ x := by
  by_cases hx : x = 0
  · rw [hx]
    exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd hw hx]
  intro p
  have he := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hw)
    (mul_ne_zero hd.ne_zero (pow_ne_zero 2 hx))).mpr h p
  rw [Nat.factorization_mul hd.ne_zero (pow_ne_zero 2 hx),
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at he
  have := hd.natFactorization_le_one p
  omega

theorem ratio_integral {d : ℕ} (hd : Squarefree d) {w x N : ℤ} (hw : w ≠ 0)
    (he : w ^ 2 * N = d * x ^ 2) :
    ∃ k : ℤ, w * k = x ∧ N = d * k ^ 2 := by
  have hdiv : w ^ 2 ∣ (d : ℤ) * x ^ 2 := ⟨N, he.symm⟩
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast,
    Int.natAbs_pow] at hdiv
  obtain ⟨k, hk⟩ := Int.natAbs_dvd_natAbs.mp (squarefree_cancel hd (by omega) hdiv)
  refine ⟨k, hk.symm, ?_⟩
  rw [hk] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hw)
  linear_combination he

theorem cross_ratio {a b c : Vec} (h : det a b c = 0) :
    minor a b ^ 2 * sq (cross b c) = minor b c ^ 2 * sq (cross a b) := by
  have hx : minor a b * (cross b c).x = minor b c * (cross a b).x := by
    simp only [det, dot, cross, minor] at h ⊢
    linear_combination b.y * h
  have hy : minor a b * (cross b c).y = minor b c * (cross a b).y := by
    simp only [det, dot, cross, minor] at h ⊢
    linear_combination -b.x * h
  have hz : minor a b * (cross b c).z = minor b c * (cross a b).z := mul_comm _ _
  unfold sq dot
  linear_combination
    (minor a b * (cross b c).x + minor b c * (cross a b).x) * hx +
    (minor a b * (cross b c).y + minor b c * (cross a b).y) * hy +
    (minor a b * (cross b c).z + minor b c * (cross a b).z) * hz

theorem coefficient_bound {a b : Vec} {d t : ℕ} {k : ℤ}
    (hd : 11 ≤ d) (ha : sq a = t) (hb : sq b = t)
    (he : sq (cross a b) = (d : ℤ) * k ^ 2) (hk : k ≠ 0) :
    3 * k.natAbs < t := by
  rw [cross_sq, ha, hb] at he
  have hd' : (11 : ℤ) ≤ d := by omega
  have hlt : (3 * k) ^ 2 < (t : ℤ) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hd' (sq_nonneg k),
      he, sq_nonneg (dot a b), sq_pos_of_ne_zero hk]
  have ht : (0 : ℤ) ≤ t := by omega
  have hlo : -(t : ℤ) < 3 * k := by
    by_contra! h
    nlinarith only [h, ht, hlt]
  have hhi : 3 * k < (t : ℤ) := by
    by_contra! h
    nlinarith only [h, ht, hlt]
  omega

theorem odd_coefficient {w k l u : ℤ} (hw : w % 2 = 1) (hl : l % 2 = 1)
    (hu : u % 2 = 1) (h : w * k = l * u) : k % 2 = 1 := by
  have hh := congrArg (fun z : ℤ => z % 2) h
  change w * k % 2 = l * u % 2 at hh
  rw [Int.mul_emod, Int.mul_emod l, hw, hl, hu] at hh
  omega

theorem short_construction {t : ℕ} (ht : InT t) {a b c : Vec} (h : Triple t a b c) :
    ∃ L, Walk t L ∧ L.length < t := by
  have hp := sq_pos_minor h.ab
  have h8 := norm_mod_eight ht.1 h
  obtain ⟨d, l, he, hd, hr, hl⟩ := square_class hp h8
  have hd₃ : d ≠ 3 := by
    intro heq
    rw [heq] at he
    exact normal_obstruction ht (l := l) (by omega) he h.na (cross_left a b)
  have hd₁ : 11 ≤ d := by omega
  have hl₁ : (l : ℤ) % 2 = 1 := by
    by_contra h₀
    have hl₂ : (2 : ℤ) ∣ l := by omega
    have hn₂ : (2 : ℤ) ∣ sq (cross a b) := by
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_pow hl₂ (by decide : 2 ≠ 0)) _
    omega
  have hw : minor a b ≠ 0 := by have := h.ab; omega
  have hd' : det c a b = 0 := by
    have H := h.dep
    simp only [det, dot, cross, minor] at H ⊢
    linear_combination H
  obtain ⟨i, hi, hi'⟩ := ratio_integral hd hw (N := sq (cross b c))
    (x := (l : ℤ)*minor b c) (by rw [cross_ratio h.dep, he]; ring)
  obtain ⟨j, hj, hj'⟩ := ratio_integral hd hw (N := sq (cross c a))
    (x := (l : ℤ)*minor c a) (by rw [← cross_ratio hd', he]; ring)
  have hi₁ := odd_coefficient h.ab hl₁ h.bc hi
  have hj₁ := odd_coefficient h.ab hl₁ h.ca hj
  have ha := coefficient_bound hd₁ h.nb h.nc hi' (by omega)
  have hb := coefficient_bound hd₁ h.nc h.na hj' (by omega)
  have hc := coefficient_bound hd₁ h.na h.nb he (by omega)
  have rel (f : Vec → ℤ) (hf : ∀ v, f (opposite v) = -f v)
      (hf' : total f (construct a b c) = 0) :
      i * f a + j * f b + (l : ℤ) * f c = 0 := by
    rw [total_construct f hf] at hf'
    apply mul_left_cancel₀ hw
    linear_combination (l : ℤ) * hf' + f a * hi + f b * hj
  have hc' := construct_closed h.dep
  exact ⟨combine a b c i j l, combine_walk h.na h.nb h.nc hp.ne' (cross_left a b)
    (cross_right a b) h.dep (by omega) (rel Vec.x (fun _ => rfl) hc'.1)
    (rel Vec.y (fun _ => rfl) hc'.2.1) (rel Vec.z (fun _ => rfl) hc'.2.2),
    by rw [combine_length]; omega⟩

theorem strict_criterion {t : ℕ} (ht : InT t) :
    ExistsWalk t ↔ ∃ L, Walk t L ∧ L.length < t := by
  constructor
  · intro h
    obtain ⟨a, b, c, ht'⟩ := (criterion ht.1).mp h
    exact short_construction ht ht'
  · rintro ⟨L, h, _⟩
    exact ⟨L, h⟩

end PlanarCycles
