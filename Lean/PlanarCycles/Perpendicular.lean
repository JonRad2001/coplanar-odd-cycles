import PlanarCycles.Rational
import PlanarCycles.ThreeSquares

/-!
# An integral perpendicular vector with odd scale

The two conics give a rational orthogonal pair. We transport the second
direction to the plane of an integral normal of the same squared length,
keeping the scale explicit. Common powers of two can then be removed.
-/

namespace PlanarCycles
namespace Perpendicular

/-- Transport a perpendicular vector between normals of equal length.
For `u = w - v`, the integer `k = w · u` equals half the squared length of
`u`. When `k ≠ 0`, multiplying the reflection across the plane normal to
`u` by `k` clears its denominator. -/
theorem transport {v w e : Vec} (hv : sq v = sq w) (hve : dot v e = 0) :
    ∃ (k : ℤ) (f : Vec), k ≠ 0 ∧ sq f = k ^ 2 * sq e ∧ dot w f = 0 := by
  let u := diff w v
  let k := sq w - dot w v
  have hw : dot w u = k := dot_diff w w v
  have he : dot e u = dot w e := by
    unfold u
    rw [dot_diff, dot_comm e v, hve, sub_zero, dot_comm e w]
  have hu : sq u = 2 * k := by
    unfold u k
    rw [sq_diff, hv]
    ring
  by_cases hk : k = 0
  · -- In this case u has zero length, so its scalar product with e vanishes.
    have hpos : 0 ≤ sq (cross e u) :=
      add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    rw [cross_sq, hu, he, hk] at hpos
    exact ⟨1, e, one_ne_zero, by simp, (sq_nonpos_iff _).mp (by linarith only [hpos])⟩
  · refine ⟨k, diff (scale k e) (scale (dot w e) u), hk, ?_, ?_⟩
    · rw [sq_diff, sq_scale, sq_scale, dot_scale, dot_comm (scale k e), dot_scale,
        dot_comm u e, he, hu]
      ring
    · rw [dot_diff, dot_scale, dot_scale, hw]
      ring

/-- Remove powers of two from the scale while keeping the normal fixed. -/
theorem odd_scale {n : Vec} {t L : ℕ} (hL : 0 < L) {e : Vec}
    (he : sq e = ((L ^ 2 * t : ℕ) : ℤ)) (hn : dot n e = 0) :
    ∃ (u : ℕ) (f : Vec), Odd u ∧ sq f = ((u ^ 2 * t : ℕ) : ℤ) ∧ dot n f = 0 := by
  induction L using Nat.strong_induction_on generalizing e with
  | h L ih =>
    by_cases ho : Odd L
    · exact ⟨L, e, ho, he, hn⟩
    rw [Nat.odd_iff] at ho
    have hL₂ : L = 2 * (L / 2) := by omega
    have hs : L ^ 2 * t = 2 ^ 2 * ((L / 2) ^ 2 * t) := by
      calc
        _ = (2 * (L / 2)) ^ 2 * t := congrArg (fun z => z ^ 2 * t) hL₂
        _ = _ := by ring
    rw [hs] at he
    have hh := halve_step he
    have he' : sq (half e) = (((L / 2) ^ 2 * t : ℕ) : ℤ) := by
      apply mul_left_cancel₀ (show (2 : ℤ) ^ 2 ≠ 0 by decide)
      rw [← sq_scale, hh, he, Int.natCast_mul, Int.natCast_pow, Nat.cast_ofNat]
    have hn' : dot n (half e) = 0 := by
      rw [← hh, dot_scale] at hn
      omega
    exact ih (L / 2) (by omega) (by omega) he' hn'

end Perpendicular

/-- Two modular roots give an integral normal of squared length `D` and a
perpendicular vector of squared length `2m` times an odd square. -/
theorem perpendicular_scaled {D m : ℕ} (hD : D % 8 = 3) (hm : Odd m)
    (hc : IsCoprime (m : ℤ) D) (hd : (D : ℤ) ∣ (m : ℤ) + 2)
    (h1 : ∃ t : ℤ, (m : ℤ) ∣ t^2 + 2)
    (h2 : ∃ r : ℤ, (m : ℤ) ∣ 2*r^2 - D) :
    ∃ (L : ℕ) (n e : Vec), Odd L ∧ sq n = D ∧ sq e = (↑(L^2 * (2*m) : ℕ) : ℤ) ∧ dot n e = 0 := by
  obtain ⟨t, ht⟩ := h1
  obtain ⟨r, hr⟩ := h2
  have hDo : Odd D := Nat.odd_iff.mpr (by omega)
  obtain ⟨A, B, C, hC, h₁⟩ := ThreeSquares.conic_two (a := 1) odd_one hm
    (by rw [Nat.cast_one]; exact isCoprime_one_left) 0 t (by simp) (by simpa using ht)
  rw [Nat.cast_one, one_mul] at h₁
  obtain ⟨x, y, z, hz, h₂⟩ := ThreeSquares.conic_two hm hDo hc r 1 hr (by simpa using hd)
  obtain ⟨a, b, c, habc⟩ := three_squares_three_mod_eight hD
  let n : Vec := ⟨a, b, c⟩
  let v : Vec := ⟨A * x, B * x + C * y, B * x - C * y⟩
  let e : Vec := ⟨2 * B, -A, -A⟩
  have hn : sq n = D := by simpa only [n, sq, dot, pow_two] using habc
  have hv : sq v = sq (scale (C * z) n) := by
    rw [sq_scale, hn]
    simp only [v, sq, dot]
    linear_combination x ^ 2 * h₁ + C ^ 2 * h₂
  have he : sq e = C ^ 2 * ((2 * m : ℕ) : ℤ) := by
    simp only [e, sq, dot, Int.natCast_mul, Nat.cast_ofNat]
    linear_combination 2 * h₁
  have hve : dot v e = 0 := by
    simp only [v, e, dot]
    ring
  obtain ⟨k, f, hk, hf, hperp⟩ := Perpendicular.transport hv hve
  rw [dot_comm, dot_scale, dot_comm f n] at hperp
  have hnf := (mul_eq_zero.mp hperp).resolve_left (mul_ne_zero hC hz)
  have hf' : sq f = (((k * C).natAbs ^ 2 * (2 * m) : ℕ) : ℤ) := by
    rw [Int.natCast_mul, Int.natCast_pow, Int.natAbs_pow_two, hf, he]
    ring
  obtain ⟨L, g, hL, hg, hng⟩ :=
    Perpendicular.odd_scale (Int.natAbs_pos.mpr (mul_ne_zero hk hC)) hf' hnf
  exact ⟨L, n, g, hL, hn, hg, hng⟩

end PlanarCycles
