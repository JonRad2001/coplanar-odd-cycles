/-
Copyright (c) 2026 Jonathan Radeck. Released under the Apache 2.0 license.
See LICENSE and NOTICE.

The conic proof and the extraction of modular roots are adapted from
ShortCycles.lean in Jonathan Radeck's rational-pentagons (Lean text by
Claude Opus 5.6). The choice of an orthogonal frame is based on
RationalFrames.lean in the same project.
https://github.com/JonRad2001/rational-pentagons
Revision 8f41c635137b7f8339780b5175a85ea4de44fc74.

Changes include a narrower conic criterion, a different prime progression
and an integral descent for the three coordinates of the resulting vector.
-/

import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Three squares in the residue class 3 modulo 8

A prime in the class `-(D + 2)` modulo `8D` gives two soluble conics.
They provide orthogonal directions of squared lengths 2 and `p` and
a rational vector of squared length `D`. We keep all denominators explicit
and remove them by reflection in a plane through the origin.
-/

namespace PlanarCycles
namespace ThreeSquares

open scoped NumberTheorySymbols

/-! ## Small solutions of ternary congruences -/

theorem box (m : ℕ) (hm : 0 < m) :
    m ≤ (Nat.sqrt (m - 1) + 1) ^ 2 ∧ ∀ i : Fin (Nat.sqrt (m - 1) + 1), (i : ℕ) ^ 2 < m := by
  constructor
  · have := Nat.lt_succ_sqrt (m - 1)
    rw [sq]; simp only [Nat.succ_eq_add_one] at this; omega
  · intro i
    have h1 : (i : ℕ) ≤ Nat.sqrt (m - 1) := Nat.lt_succ_iff.mp i.2
    have h2 := Nat.sqrt_le' (m - 1)
    have h3 : (i : ℕ) ^ 2 ≤ Nat.sqrt (m - 1) ^ 2 := Nat.pow_le_pow_left h1 2
    omega

theorem sq_sub_lt {m : ℕ} {i j : ℕ} (hi : i ^ 2 < m) (hj : j ^ 2 < m) :
    ((i : ℤ) - j) ^ 2 < m := by
  have hi' : (i : ℤ) ^ 2 < m := by exact_mod_cast hi
  have hj' : (j : ℤ) ^ 2 < m := by exact_mod_cast hj
  have h1 : (0 : ℤ) ≤ i := by positivity
  have h2 : (0 : ℤ) ≤ j := by positivity
  rcases le_total (i : ℤ) j with h | h <;> nlinarith

theorem dvd_of_zmod {m : ℕ} {i j k l : ℕ} {r : ℤ}
    (h : (i : ZMod m) - r * (j : ZMod m) = (k : ZMod m) - r * (l : ZMod m)) :
    (m : ℤ) ∣ ((i : ℤ) - k) - r * ((j : ℤ) - l) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  linear_combination h

/-- A small multiple of `a * b * c` gives a solution. -/
theorem conic_of_dvd {a b c x y z : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx2 : x ^ 2 < b * c) (hy2 : y ^ 2 < a * c) (hz2 : z ^ 2 < a * b)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (h : a * b * c ∣ a * x ^ 2 + b * y ^ 2 - c * z ^ 2) :
    ∃ x y z : ℤ, z ≠ 0 ∧ a * x ^ 2 + b * y ^ 2 = c * z ^ 2 := by
  obtain ⟨k, hk⟩ := h
  have hP : 0 < a * b * c := by positivity
  have b1 : a * x ^ 2 < a * b * c := by
    have := mul_lt_mul_of_pos_left hx2 ha; linarith
  have b2 : b * y ^ 2 < a * b * c := by
    have := mul_lt_mul_of_pos_left hy2 hb; linarith
  have b3 : c * z ^ 2 < a * b * c := by
    have := mul_lt_mul_of_pos_left hz2 hc; linarith
  have c1 : 0 ≤ a * x ^ 2 := by positivity
  have c2 : 0 ≤ b * y ^ 2 := by positivity
  have c3 : 0 ≤ c * z ^ 2 := by positivity
  have k1 : -1 < k := lt_of_mul_lt_mul_left (by linarith) hP.le
  have k2 : k < 2 := lt_of_mul_lt_mul_left (by linarith) hP.le
  have k3 : k = 0 ∨ k = 1 := by omega
  rcases k3 with rfl | rfl
  · have hs : a * x ^ 2 + b * y ^ 2 = c * z ^ 2 := by linear_combination hk
    refine ⟨x, y, z, ?_, hs⟩
    rintro rfl
    norm_num at hs
    rcases hne with hx | hy | hz
    · exact (ne_of_gt (by positivity)) hs
    · exact (ne_of_gt (by positivity)) hs
    · exact hz rfl
  · refine ⟨x * z + b * y, y * z - a * x, z ^ 2 + a * b, by positivity, ?_⟩
    linear_combination (z ^ 2 + a * b) * hk

/-- The case of Legendre's conic criterion where the first box bound is strict. -/
theorem legendre_conic {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : IsCoprime (a : ℤ) b) (hac : IsCoprime (a : ℤ) c) (hbc : IsCoprime (b : ℤ) c)
    (hns : ¬ IsSquare (b * c)) (r s t : ℤ)
    (h1 : (a : ℤ) ∣ b * r ^ 2 - c) (h2 : (b : ℤ) ∣ c * s ^ 2 - a) (h3 : (c : ℤ) ∣ a * t ^ 2 + b) :
    ∃ x y z : ℤ, z ≠ 0 ∧ a * x ^ 2 + b * y ^ 2 = c * z ^ 2 := by
  have := NeZero.of_pos ha
  have := NeZero.of_pos hb
  have := NeZero.of_pos hc
  obtain ⟨X1, X2⟩ := box (b * c) (by positivity)
  obtain ⟨Y1, Y2⟩ := box (a * c) (by positivity)
  obtain ⟨Z1, Z2⟩ := box (a * b) (by positivity)
  generalize hX : Nat.sqrt (b * c - 1) + 1 = X at X1 X2
  generalize hY : Nat.sqrt (a * c - 1) + 1 = Y at Y1 Y2
  generalize hZ : Nat.sqrt (a * b - 1) + 1 = Z at Z1 Z2
  have hcard : a * (b * c) < X * (Y * Z) := by
    have hXlt : b * c < X ^ 2 :=
      lt_of_le_of_ne X1 (fun h => hns ⟨X, by rw [h, sq]⟩)
    apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
    calc
      (a * (b * c)) ^ 2 = (b * c) * ((a * c) * (a * b)) := by ring
      _ < X ^ 2 * (Y ^ 2 * Z ^ 2) :=
        Nat.mul_lt_mul_of_lt_of_le' hXlt (Nat.mul_le_mul Y1 Z1) (by positivity)
      _ = (X * (Y * Z)) ^ 2 := by ring
  let f : Fin X × Fin Y × Fin Z → ZMod a × ZMod b × ZMod c := fun q =>
    (((q.2.1 : ℕ) : ZMod a) - r * ((q.2.2 : ℕ) : ZMod a),
     ((q.2.2 : ℕ) : ZMod b) - s * ((q.1 : ℕ) : ZMod b),
     ((q.1 : ℕ) : ZMod c) - t * ((q.2.1 : ℕ) : ZMod c))
  obtain ⟨p, q, hpq, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simpa [Fintype.card_prod, ZMod.card] using hcard)
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = ((p.1 : ℕ) : ℤ) - (q.1 : ℕ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = ((p.2.1 : ℕ) : ℤ) - (q.2.1 : ℕ) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = ((p.2.2 : ℕ) : ℤ) - (q.2.2 : ℕ) := ⟨_, rfl⟩
  have hx2 : x ^ 2 < (b * c : ℕ) := by rw [hx]; exact sq_sub_lt (X2 _) (X2 _)
  have hy2 : y ^ 2 < (a * c : ℕ) := by rw [hy]; exact sq_sub_lt (Y2 _) (Y2 _)
  have hz2 : z ^ 2 < (a * b : ℕ) := by rw [hz]; exact sq_sub_lt (Z2 _) (Z2 _)
  have hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hpq
    obtain ⟨h4, h5, h6⟩ := hcon
    ext
    · omega
    · omega
    · omega
  simp only [f, Prod.mk.injEq] at hf
  obtain ⟨f1, f2, f3⟩ := hf
  have g1 : (a : ℤ) ∣ y - r * z := by rw [hy, hz]; exact dvd_of_zmod f1
  have g2 : (b : ℤ) ∣ z - s * x := by rw [hx, hz]; exact dvd_of_zmod f2
  have g3 : (c : ℤ) ∣ x - t * y := by rw [hx, hy]; exact dvd_of_zmod f3
  have d1 : (a : ℤ) ∣ a * x ^ 2 + b * y ^ 2 - c * z ^ 2 := by
    obtain ⟨k, hk⟩ := g1
    obtain ⟨m, hm⟩ := h1
    exact ⟨x ^ 2 + b * k * (y + r * z) + m * z ^ 2, by
      linear_combination b * (y + r * z) * hk + z ^ 2 * hm⟩
  have d2 : (b : ℤ) ∣ a * x ^ 2 + b * y ^ 2 - c * z ^ 2 := by
    obtain ⟨k, hk⟩ := g2
    obtain ⟨m, hm⟩ := h2
    exact ⟨y ^ 2 - c * k * (z + s * x) - m * x ^ 2, by
      linear_combination -c * (z + s * x) * hk - x ^ 2 * hm⟩
  have d3 : (c : ℤ) ∣ a * x ^ 2 + b * y ^ 2 - c * z ^ 2 := by
    obtain ⟨k, hk⟩ := g3
    obtain ⟨m, hm⟩ := h3
    exact ⟨-z ^ 2 + a * k * (x + t * y) + m * y ^ 2, by
      linear_combination a * (x + t * y) * hk + y ^ 2 * hm⟩
  have hdvd : (a * b * c : ℤ) ∣ a * x ^ 2 + b * y ^ 2 - c * z ^ 2 :=
    (IsCoprime.mul_left hac hbc).mul_dvd (hab.mul_dvd d1 d2) d3
  push_cast at hx2 hy2 hz2
  exact conic_of_dvd (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc)
    hx2 hy2 hz2 hne hdvd

/-! ## A prime and the two modular roots -/

theorem modular_root {p : ℕ} (hp : p.Prime) {n : ℤ} (h : J(n | p) = 1) :
    ∃ t : ℤ, (p : ℤ) ∣ t ^ 2 - n := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨t, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  linear_combination -hr

theorem two_coprime {n : ℕ} (h : Odd n) : IsCoprime (2 : ℤ) n := by
  exact_mod_cast Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr h)

/-- The single class `-(D + 2)` gives both residues. Taking `p > D`
also makes the coprimality of the two odd coefficients immediate. -/
theorem auxiliary_prime {D : ℕ} (hD : D % 8 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ IsCoprime (p : ℤ) D ∧ (D : ℤ) ∣ (p : ℤ) + 2 := by
  have hodd : Odd D := Nat.odd_iff.mpr (by omega)
  have hc : IsCoprime ((D : ℤ) + 2) D := by
    simpa only [mul_one] using (two_coprime hodd).mul_add_left_left 1
  have hc8 : IsCoprime ((D : ℤ) + 2) 8 := by
    have hc' : Nat.Coprime (D + 2) 8 :=
      Nat.Coprime.pow_right 3 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr hc'
  obtain ⟨p, hlt, hp, he⟩ := Nat.forall_exists_prime_gt_and_zmodEq D (q := D * 8)
    (a := -((D : ℤ) + 2)) (by have := hodd.pos; positivity)
    (by push_cast; exact (hc.mul_right hc8).neg_left)
  have hm : (D : ℤ) * 8 ∣ (p : ℤ) + D + 2 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, sub_neg_eq_add, add_assoc] using he.symm.dvd
  have h8 : (8 : ℤ) ∣ (p : ℤ) + D + 2 := dvd_trans (dvd_mul_left _ _) hm
  obtain ⟨k, hk⟩ := dvd_trans (dvd_mul_right _ _) hm
  exact ⟨p, hp, by omega, Nat.isCoprime_iff_coprime.mpr
    (Nat.coprime_of_lt_prime hodd.pos.ne' hlt hp), k - 1, by linear_combination hk⟩

theorem jacobi_neg_two {n : ℕ} (hn : n % 8 = 3) : J(-2 | n) = 1 := by
  have ho : n % 2 = 1 := by omega
  rw [jacobiSym.at_neg_two (Nat.odd_iff.mpr ho), ZMod.χ₈'_nat_eq_if_mod_eight, ho, hn]
  norm_num

/-- Reciprocity applies to the Jacobi symbol even when `D` has repeated factors. -/
theorem jacobi_two_mul {p D : ℕ} (hp : p % 8 = 3) (hD : D % 8 = 3)
    (hd : (D : ℤ) ∣ (p : ℤ) + 2) : J(2 * D | p) = 1 := by
  have hmod : (p : ℤ) ≡ -2 [ZMOD D] :=
    (Int.modEq_of_dvd (by simpa using hd : (D : ℤ) ∣ (p : ℤ) - -2)).symm
  have hp2 : p % 2 = 1 := by omega
  rw [jacobiSym.mul_left, jacobiSym.at_two (Nat.odd_iff.mpr hp2), ZMod.χ₈_nat_eq_if_mod_eight,
      jacobiSym.quadratic_reciprocity_three_mod_four (a := D) (b := p) (by omega) (by omega),
      jacobiSym.mod_left' hmod.eq, jacobi_neg_two hD, hp2, hp]
  norm_num

/-- Divide a square root of `2D` by 2 modulo the odd prime `p`. -/
theorem half_root {p D : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hD : D % 8 = 3) (hd : (D : ℤ) ∣ (p : ℤ) + 2) :
    ∃ r : ℤ, (p : ℤ) ∣ 2 * r ^ 2 - D := by
  obtain ⟨s, k, hk⟩ := modular_root hp (jacobi_two_mul hp8 hD hd)
  obtain ⟨u, v, huv⟩ := two_coprime (n := p) (Nat.odd_iff.mpr (by omega))
  refine ⟨u * s, 2 * u ^ 2 * k - v * (2 * u + 1) * D, ?_⟩
  linear_combination 2 * u ^ 2 * hk + (2 * u + 1) * D * huv

/-! ## The two conics, both with middle coefficient 2 -/

theorem conic_two {a c : ℕ} (ha : Odd a) (hc : Odd c) (hac : IsCoprime (a : ℤ) c)
    (r t : ℤ) (hr : (a : ℤ) ∣ 2 * r ^ 2 - c) (ht : (c : ℤ) ∣ a * t ^ 2 + 2) :
    ∃ x y z : ℤ, z ≠ 0 ∧ a * x ^ 2 + 2 * y ^ 2 = c * z ^ 2 := by
  have hns : ¬ IsSquare (2 * c) := by
    rintro ⟨n, hn⟩
    have h : 2 ∣ n * n := by rw [← hn]; exact dvd_mul_right _ _
    have he := (Nat.prime_two.dvd_mul.mp h).elim id id
    have h4 : 4 ∣ 2 * c := by rw [hn]; exact Nat.mul_dvd_mul he he
    have := Nat.odd_iff.mp hc
    omega
  have hs : (2 : ℤ) ∣ (c : ℤ) - a := by
    have := Nat.odd_iff.mp ha
    have := Nat.odd_iff.mp hc
    omega
  simpa only [Nat.cast_ofNat] using
    legendre_conic (b := 2) ha.pos (by decide) hc.pos
      (by simpa using (two_coprime ha).symm) hac (by simpa using two_coprime hc)
      hns r 1 t (by simpa using hr) (by simpa using hs) (by simpa using ht)

/-- Combine the orthogonal vectors `(A, B, B) / C` and `(0, 1, -1)`.
Multiplying through by `C * z` keeps the calculation over the integers. -/
theorem scaled_representation {D : ℕ} (hD : D % 8 = 3) :
    ∃ L : ℕ, 0 < L ∧ ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = D * (L : ℤ) ^ 2 := by
  obtain ⟨p, hp, hp8, hcop, hd⟩ := auxiliary_prime hD
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hDo : Odd D := Nat.odd_iff.mpr (by omega)
  obtain ⟨t, ht⟩ := modular_root hp (jacobi_neg_two hp8)
  obtain ⟨A, B, C, hC, h₁⟩ := conic_two (a := 1) odd_one hpo
    (by rw [Nat.cast_one]; exact isCoprime_one_left) 0 t (by simp) (by simpa using ht)
  obtain ⟨r, hr⟩ := half_root hp hp8 hD hd
  obtain ⟨x, y, z, hz, h₂⟩ := conic_two hpo hDo hcop r 1 hr (by simpa using hd)
  refine ⟨(C * z).natAbs, Int.natAbs_pos.mpr (mul_ne_zero hC hz),
    A * x, B * x + C * y, B * x - C * y, ?_⟩
  rw [Int.natAbs_pow_two]
  rw [Nat.cast_one] at h₁
  linear_combination x ^ 2 * h₁ + C ^ 2 * h₂

/-! ## Integral descent -/

/-- Use the balanced remainder, including either sign of the original coordinate. -/
theorem balance (v : ℤ) {L : ℕ} (hL : 0 < L) :
    ∃ a x : ℤ, v = a + L * x ∧ 4 * a ^ 2 ≤ (L : ℤ) ^ 2 := by
  refine ⟨v.bmod L, v.bdiv L, (Int.bmod_add_bdiv v L).symm, ?_⟩
  have lo := Int.le_bmod (x := v) hL
  have hi := Int.bmod_lt (x := v) hL
  have h₁ : 0 ≤ (L : ℤ) - 2 * v.bmod L := by omega
  have h₂ : 0 ≤ (L : ℤ) + 2 * v.bmod L := by omega
  linarith only [mul_nonneg h₁ h₂]

/-- Write the numerator as `u + Lw`, with `u = (a,b,c)` balanced and `w = (x,y,z)`.
Its squared length shows that `|u|² = Lk`. If `u` is nonzero, reflecting the
rational point across the plane perpendicular to `u` gives the numerator
`k w + (|w|² - D) u` with strictly smaller positive denominator `k`. -/
theorem descend {D : ℤ} {L : ℕ} (hL : 0 < L)
    (h : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = D * (L : ℤ) ^ 2) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = D := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    obtain ⟨v₁, v₂, v₃, hv⟩ := h
    obtain ⟨a, x, rfl, ha⟩ := balance v₁ hL
    obtain ⟨b, y, rfl, hb⟩ := balance v₂ hL
    obtain ⟨c, z, rfl, hc⟩ := balance v₃ hL
    have hpos : (0 : ℤ) < L := by exact_mod_cast hL
    let q := x ^ 2 + y ^ 2 + z ^ 2 - D
    let k := -(2 * (a * x + b * y + c * z) + L * q)
    have hq : x ^ 2 + y ^ 2 + z ^ 2 - D = q := rfl
    have he : k + 2 * (a * x + b * y + c * z) + L * q = 0 := by unfold k; ring
    have hk : a ^ 2 + b ^ 2 + c ^ 2 = L * k := by
      linear_combination hv - (L : ℤ) ^ 2 * hq - (L : ℤ) * he
    rcases le_or_gt k 0 with hk0 | hk0
    · have hzero := hk.le.trans (mul_nonpos_of_nonneg_of_nonpos hpos.le hk0)
      have ha0 : a = 0 := (sq_nonpos_iff a).mp (by linarith only [hzero, sq_nonneg b, sq_nonneg c])
      have hb0 : b = 0 := (sq_nonpos_iff b).mp (by linarith only [hzero, sq_nonneg a, sq_nonneg c])
      have hc0 : c = 0 := (sq_nonpos_iff c).mp (by linarith only [hzero, sq_nonneg a, sq_nonneg b])
      refine ⟨x, y, z, ?_⟩
      rw [ha0, hb0, hc0] at hv
      apply mul_left_cancel₀ (pow_ne_zero 2 hpos.ne')
      linear_combination hv
    · have hlt : k < (L : ℤ) := by
        refine lt_of_mul_lt_mul_left ?_ hpos.le
        linarith only [ha, hb, hc, hk, sq_pos_of_pos hpos]
      refine ih k.toNat (by omega) (by omega)
        ⟨k * x + q * a, k * y + q * b, k * z + q * c, ?_⟩
      rw [Int.toNat_of_nonneg hk0.le]
      linear_combination k ^ 2 * hq + q ^ 2 * hk + q * k * he

end ThreeSquares

open ThreeSquares in
/-- Every natural number congruent to 3 modulo 8 is a sum of three integer squares. -/
theorem three_squares_three_mod_eight {D : ℕ} (hD : D % 8 = 3) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (D : ℤ) := by
  obtain ⟨L, hL, h⟩ := scaled_representation hD
  exact descend hL h

end PlanarCycles

