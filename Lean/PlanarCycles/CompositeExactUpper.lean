import PlanarCycles.TransferConic
import PlanarCycles.ConicWalk

/-!
# Prescribed prime lengths at squared step length ten times a prime

For a prime `r` congruent to 3 modulo 8 and to either 1 or 4 modulo 5,
the form `x^2 + r*y^2` represents 5 over the rationals. Composing with
a representation of `h*P` gives the transfer conic for `5*P`.
The conclusion supplies a walk of length `r`.
-/

open scoped NumberTheorySymbols

namespace PlanarCycles
namespace CompositeExactUpper

/-- For odd `r` in either nonzero square class modulo 5, reciprocity
gives Jacobi symbol one for 5 over `r`. -/
theorem five_symbol {r : ℕ} (ho : Odd r) (h5 : r % 5 = 1 ∨ r % 5 = 4) :
    J((5 : ℕ) | r) = 1 := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (by decide) ho]
  rcases h5 with h1 | h4
  · have h : r ≡ 1 [MOD 5] := h1
    exact (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h).eq).trans (jacobiSym.one_left 5)
  · have h : r ≡ 4 [MOD 5] := h4
    exact (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h).eq).trans
      (jacobiSym.at_four (by decide))

/-- The two modular roots for the conic with coefficients `1,r,5`
come from the same Jacobi symbol. -/
theorem five_conic {r : ℕ} (hr : r.Prime) (h8 : r % 8 = 3)
    (h5 : r % 5 = 1 ∨ r % 5 = 4) :
    ∃ x y z : ℤ, z ≠ 0 ∧ x^2 + (r : ℤ)*y^2 = 5*z^2 := by
  have hc : Nat.Coprime 5 r := (Nat.coprime_primes Nat.prime_five hr).mpr (by omega)
  have hj := five_symbol (Nat.odd_iff.mpr (by omega : r % 2 = 1)) h5
  have hn : J(-(r : ℤ) | 5) = 1 :=
    (TransferConic.negative_symbol h8 (by decide : Odd (5 : ℕ))).trans hj
  obtain ⟨s, hs⟩ := TransferConic.divide_root (b := 1) hc.isCoprime
    (by simpa only [mul_one] using ThreeSquares.modular_root hr hj)
  obtain ⟨t, ht⟩ := ThreeSquares.modular_root Nat.prime_five hn
  simpa only [Int.natCast_one, Nat.cast_ofNat, one_mul] using
    ThreeSquares.legendre_conic (a := 1) (b := r) (c := 5)
      Nat.one_pos hr.pos (by decide)
      (Nat.coprime_one_left r).isCoprime (Nat.coprime_one_left 5).isCoprime
      hc.symm.isCoprime (TransferConic.nonsquare hr hc.symm) 0 s t
      (by simp) (by simpa only [Int.natCast_one] using hs)
      (by simpa only [Int.natCast_one, one_mul, sub_neg_eq_add] using ht)

/-- Composition of two representations by the same binary form.
The new denominator is the product of the original denominators. -/
theorem multiply_norms {r a b : ℤ}
    (ha : ∃ x y z : ℤ, z ≠ 0 ∧ x^2 + r*y^2 = a*z^2)
    (hb : ∃ x y z : ℤ, z ≠ 0 ∧ x^2 + r*y^2 = b*z^2) :
    ∃ x y z : ℤ, z ≠ 0 ∧ x^2 + r*y^2 = a*b*z^2 := by
  obtain ⟨u, v, w, hw, hu⟩ := ha
  obtain ⟨x, y, z, hz, hx⟩ := hb
  refine ⟨u*x - r*v*y, u*y + v*x, w*z, mul_ne_zero hw hz, ?_⟩
  calc
    _ = (u^2 + r*v^2) * (x^2 + r*y^2) := by ring
    _ = _ := by rw [hu, hx]; ring

end CompositeExactUpper

open CompositeExactUpper in
/-- If `r` divides `P+2`, the local test for `P` has the root 2 at `r`.
An additional factor of 5 in the squared norm is supplied by composition. -/
theorem composite_exact_upper {r P : ℕ} (hr : r.Prime) (h8 : r % 8 = 3)
    (h5 : r % 5 = 1 ∨ r % 5 = 4) (hp : P.Prime) (ho : Odd P) (hdiv : r ∣ P + 2) :
    ∃ L : List QVec, QWalk (10 * P) L ∧ L.length = r := by
  have he (q : ℕ) (hq : q.Prime) (hqr : q ∣ r) : NegSquare q (2*P) := by
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
    obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mpr hdiv
    refine ⟨2, 1, (Nat.prime_iff_prime_int.mp hq).not_dvd_one, 2*k, ?_⟩
    push_cast at hk ⊢
    linear_combination 2 * hk
  rw [show 10 * P = 2 * (5 * P) from Nat.mul_assoc 2 5 P]
  refine walk_of_transfer_conic (d := 1) ((by decide : Odd (5 : ℕ)).mul ho)
    hr Nat.one_pos hr.one_lt (by simpa only [one_mul] using h8) ?_
  intro h hh hh8 hc hd
  simp only [one_mul] at hc hd ⊢
  have ht := transfer_conic hp ho h8 hr.squarefree he hh hh8 hc hd
  rw [Int.natCast_mul, Nat.cast_ofNat, mul_left_comm (h : ℤ) 5 (P : ℤ)]
  exact multiply_norms (five_conic hr h8 h5) ht

end PlanarCycles
