import PlanarCycles.CompositeProgression
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Prescribing the residue at the next prime

A prime supplied by `composite_progression (r - 1)` fixes all the required
residues below `r`. Its class modulo `(r - 1)!` is reduced. We can therefore
prescribe the residue at `r` independently and apply Dirichlet's theorem.
-/

namespace PlanarCycles

/-- The same numerator and denominator witness the negative-square
condition for congruent parameters. -/
theorem NegSquare.of_modEq {q a b : ℕ} (ha : NegSquare q a) (hab : a ≡ b [MOD q]) :
    NegSquare q b :=
  let ⟨x, y, hy, hx⟩ := ha
  have he := Int.natCast_modEq_iff.mpr hab
  ⟨x, y, hy, ((he.mul_right (y ^ 2)).add_left (x ^ 2)).dvd_iff.mp hx⟩

/-- Keep the class 37 modulo 210 and the nonsquares at all primes
strictly between 7 and `r`, while imposing `P ≡ -2` modulo `r`. -/
theorem composite_exact_progression {r : ℕ} (hr : r.Prime) (hr7 : 7 < r) (N : ℕ) :
    ∃ P : ℕ, P.Prime ∧ max N r < P ∧ P % 210 = 37 ∧ r ∣ P + 2 ∧
      ∀ q : ℕ, q.Prime → 7 < q → q ≤ r - 1 → ¬ NegSquare q (10 * P) :=
  let ⟨A, hA, hlt, h37, havoid⟩ := composite_progression (r - 1)
  let M := Nat.factorial (r - 1)
  have hM : 210 ∣ M :=
    dvd_trans (by decide : 210 ∣ Nat.factorial 7) (Nat.factorial_dvd_factorial (by omega))
  have hAM : A.Coprime M := hA.coprime_factorial_of_lt ((le_max_left _ _).trans_lt hlt)
  have hrM : r.Coprime M := hr.coprime_factorial_of_lt (by omega)
  have hunit : (r - 2).Coprime r :=
    (Nat.coprime_of_lt_prime (by omega : r - 2 ≠ 0) (by omega) hr).symm
  let ⟨a, har, haM⟩ := Nat.chineseRemainder hrM (r - 2) A
  have ha : a.Coprime (r * M) :=
    Nat.coprime_mul_iff_right.mpr ⟨har.gcd_eq.trans hunit, haM.gcd_eq.trans hAM⟩
  let ⟨P, hN, hp, he⟩ := Nat.forall_exists_prime_gt_and_modEq (max N r)
    (Nat.mul_ne_zero hr.ne_zero (Nat.factorial_ne_zero (r - 1))) ha
  have hPA : P ≡ A [MOD M] := (he.of_dvd (dvd_mul_left _ _)).trans haM
  have hPr : P ≡ r - 2 [MOD r] := (he.of_dvd (dvd_mul_right _ _)).trans har
  have hsum : P + 2 ≡ r [MOD r] :=
    (hPr.add_right 2).trans (congrArg (· % r) (Nat.sub_add_cancel hr.two_le))
  ⟨P, hp, hN, Eq.trans (hPA.of_dvd hM) h37, (hsum.dvd_iff (dvd_refl r)).mpr (dvd_refl r),
    fun q hq hq7 hqr hs =>
      havoid q hq hq7 hqr (hs.of_modEq ((hPA.of_dvd (Nat.dvd_factorial hq.pos hqr)).mul_left 10))⟩

end PlanarCycles
