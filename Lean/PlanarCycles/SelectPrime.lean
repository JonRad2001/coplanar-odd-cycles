import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Data.Int.ModEq

/-!
# A prime for a prescribed plane

The auxiliary prime lies in the class 5 modulo 12. For a normal of
squared length 3r the two negative Jacobi symbols cancel. In the
remaining cases we use the class 1 modulo the squared length.
-/

open scoped NumberTheorySymbols

namespace PlanarCycles

/-- Combine a reduced class modulo q with the class 5 modulo 12. -/
theorem plane_progression {q a : ℕ} (hq : q.Coprime 12) (hq0 : q ≠ 0)
    (ha : a.Coprime q) (N : ℕ) :
    ∃ P : ℕ, P.Prime ∧ N < P ∧ P % 4 = 1 ∧ P % 3 = 2 ∧ P ≡ a [MOD q] :=
  let ⟨k, hk, hk'⟩ := Nat.chineseRemainder hq a 5
  have hu : k.Coprime (q * 12) :=
    Nat.coprime_mul_iff_right.mpr ⟨hk.gcd_eq.trans ha, hk'.gcd_eq.trans (by decide)⟩
  let ⟨P, hn, hp, he⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (Nat.mul_ne_zero hq0 (by decide)) hu
  have h12 : P ≡ 5 [MOD 12] := (he.of_dvd (dvd_mul_left _ _)).trans hk'
  ⟨P, hp, hn, h12.of_dvd (by decide : 4 ∣ 12), h12.of_dvd (by decide : 3 ∣ 12),
    (he.of_dvd (dvd_mul_right _ _)).trans hk⟩

/-- An odd prime has a reduced residue with Jacobi symbol minus one. -/
theorem plane_nonsquare_class {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∃ a : ℕ, a.Coprime r ∧ J(a | r) = -1 :=
  letI : Fact r.Prime := ⟨hr⟩
  have hc : ringChar (ZMod r) ≠ 2 := ne_of_eq_of_ne (ZMod.ringChar_zmod_n r) hr2
  let ⟨u, hu⟩ := quadraticChar_exists_neg_one' hc
  ⟨(u : ZMod r).val, ZMod.val_coe_unit_coprime u,
    (jacobiSym.legendreSym.to_jacobiSym r _).symm.trans
      (by simpa only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val] using hu)⟩

/-- The factor d is determined by the four odd residues of r modulo eight. -/
theorem plane_factor {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 7 ∧ d < r ∧ (d * r) % 8 = 3 ∧ (d = 3 ∨ d.Coprime 12) :=
  have ho := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have cases : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
  match cases with
  | .inl h => ⟨3, by decide, by decide, by omega, by omega, .inl rfl⟩
  | .inr (.inl h) => ⟨1, by decide, by decide, by omega, by omega, .inr (by decide)⟩
  | .inr (.inr (.inl h)) => ⟨7, by decide, by decide, by omega, by omega, .inr (by decide)⟩
  | .inr (.inr (.inr h)) => ⟨5, by decide, by decide, by omega, by omega, .inr (by decide)⟩

/-- In the exceptional case the class modulo r offsets the symbol at 3. -/
theorem plane_symbol_prime {r d : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hd : 0 < d) (hc : d = 3 ∨ d.Coprime 12) (N : ℕ) :
    ∃ P : ℕ, P.Prime ∧ N < P ∧ P % 4 = 1 ∧ P % 3 = 2 ∧ J(P | d * r) = 1 :=
  have h12 : r.Coprime (3 * 4) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨Nat.coprime_of_lt_prime (by decide) (by omega) hr,
       Nat.coprime_of_lt_prime (by decide) (by omega) hr⟩
  match hc with
  | .inl h3 =>
    let ⟨a, ha, hj⟩ := plane_nonsquare_class hr (by omega)
    let ⟨P, hp, hn, hp4, hp3, he⟩ := plane_progression h12 hr.ne_zero ha N
    have hjr : J(P | r) = -1 := (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr he)).trans hj
    have he3 : P ≡ 2 [MOD 3] := hp3
    have hj3 : J(P | 3) = -1 :=
      (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr he3)).trans (by norm_num)
    ⟨P, hp, hn, hp4, hp3, by rw [h3, jacobiSym.mul_right' _ (by decide) hr.ne_zero, hj3, hjr,
      neg_mul_neg, one_mul]⟩
  | .inr h =>
    let ⟨P, hp, hn, hp4, hp3, he⟩ :=
      plane_progression (Nat.coprime_mul_iff_left.mpr ⟨h, h12⟩)
        (Nat.mul_ne_zero hd.ne' hr.ne_zero) (Nat.coprime_one_left _) N
    ⟨P, hp, hn, hp4, hp3, (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr he)).trans
      (by simp)⟩

/-- Reciprocity transfers the symbol at dr to a root of minus dr modulo P. -/
theorem plane_root {d r P : ℕ} (h8 : (d * r) % 8 = 3) (hp : P.Prime)
    (hp4 : P % 4 = 1) (hj : J(P | d * r) = 1) :
    ∃ z : ℤ, (P : ℤ) ∣ z^2 + (d : ℤ) * r :=
  letI : Fact P.Prime := ⟨hp⟩
  have ho : Odd (d * r) := Nat.odd_iff.mpr (by omega)
  have hpodd : Odd P := Nat.odd_iff.mpr (by omega)
  have hneg : J(-(↑(d * r : ℕ) : ℤ) | P) = 1 := by
    rw [jacobiSym.neg _ hpodd, ZMod.χ₄_nat_one_mod_four hp4, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' ho hp4, hj]
  let ⟨x, hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one hneg
  let ⟨z, hz⟩ := ZMod.intCast_surjective x
  have he : (z : ZMod P)^2 = -((d : ZMod P) * r) := by
    simpa only [pow_two, hz, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using hx.symm
  ⟨z, (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp
    (by rw [Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      he, neg_add_cancel])⟩

/-- Choose the squared normal dr and an arbitrarily large prime for the plane. -/
theorem select_plane_prime {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) (N : ℕ) :
    ∃ d P : ℕ, 0 < d ∧ d ≤ 7 ∧ d < r ∧ (d*r)%8 = 3 ∧ P.Prime ∧ r < P ∧
      N < P ∧ P%3 = 2 ∧ ∃ z : ℤ, (P : ℤ) ∣ z^2 + (d : ℤ)*r :=
  let ⟨d, hd, hd7, hdr, h8, hc⟩ := plane_factor hr hr7
  let ⟨P, hp, hn, hp4, hp3, hj⟩ := plane_symbol_prime hr hr7 hd hc (max r N)
  ⟨d, P, hd, hd7, hdr, h8, hp, (le_max_left _ _).trans_lt hn,
    (le_max_right _ _).trans_lt hn, hp3, plane_root h8 hp hp4 hj⟩

end PlanarCycles
