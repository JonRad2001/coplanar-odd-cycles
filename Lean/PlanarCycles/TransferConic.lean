import PlanarCycles.ThreeSquares
import PlanarCycles.Construction

/-!
# Transferring the local square conditions to a conic

For an odd prime `p`, let `D` be squarefree and congruent to 3 modulo 8.
If `-2p` is a square modulo each prime dividing `D`, the auxiliary
prime `h` of the three-square construction gives a rational representation
of `h*p` by `x^2 + D*y^2`. The denominator is kept explicit.

The proof treats the shared factor `p ∣ D` separately. In that case the
symbol calculation takes place over `V = D/p`, which may equal one.
-/

open scoped NumberTheorySymbols

namespace PlanarCycles
namespace TransferConic

/-! ## Combining the local square roots -/

/-- Square roots modulo coprime moduli combine by the Chinese remainder theorem. -/
theorem combine_roots {a b : ℕ} {w : ℤ} (hc : a.Coprime b)
    (ha : ∃ x : ℤ, (a : ℤ) ∣ x^2 - w) (hb : ∃ y : ℤ, (b : ℤ) ∣ y^2 - w) :
    ∃ z : ℤ, (↑(a*b) : ℤ) ∣ z^2 - w := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨z, hza, hzb⟩ := Nat.chineseRemainder hc x.natAbs y.natAbs
  have ea : (z : ℤ)^2 ≡ x^2 [ZMOD a] := by
    simpa only [Int.natAbs_pow_two] using (Int.natCast_modEq_iff.mpr hza).pow 2
  have eb : (z : ℤ)^2 ≡ y^2 [ZMOD b] := by
    simpa only [Int.natAbs_pow_two] using (Int.natCast_modEq_iff.mpr hzb).pow 2
  refine ⟨z, ?_⟩
  rw [Int.natCast_mul]
  exact hc.isCoprime.mul_dvd ((ea.sub_right w).dvd_iff.mpr hx) ((eb.sub_right w).dvd_iff.mpr hy)

/-- Clear the invertible denominator of the local test and use `h ≡ -2`. -/
theorem local_root {p h q : ℕ} (hq : q.Prime) (he : NegSquare q (2*p))
    (hd : (q : ℤ) ∣ (h : ℤ) + 2) :
    ∃ t : ℤ, (q : ℤ) ∣ t^2 - (h : ℤ)*p := by
  obtain ⟨x, y, hy, k, hk⟩ := he
  have hcop : IsCoprime y (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact (hq.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hy)).symm
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨m, hm⟩ := hd
  rw [Int.natCast_mul, Nat.cast_ofNat] at hk
  refine ⟨u*x, u^2*k - p*m + 2*(p : ℤ)*v*(u*y + 1), ?_⟩
  linear_combination u^2 * hk - (p : ℤ) * hm - 2 * (p : ℤ) * (u*y + 1) * huv

/-- The product `h*p` is a square modulo the entire squarefree modulus.
The assertion also holds at a shared prime, where the residue is zero. -/
theorem eligible_root {p h V : ℕ} (hs : Squarefree V)
    (he : ∀ q : ℕ, q.Prime → q ∣ V → NegSquare q (2*p))
    (hd : (V : ℤ) ∣ (h : ℤ) + 2) :
    ∃ t : ℤ, (V : ℤ) ∣ t^2 - (h : ℤ)*p := by
  induction V using Nat.strong_induction_on with
  | h V ih =>
    by_cases h1 : V = 1
    · exact ⟨0, by simp [h1]⟩
    obtain ⟨q, hq, W, rfl⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨hcop, _, hW⟩ := Nat.squarefree_mul_iff.mp hs
    have hlt : W < q * W := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hW.ne_zero) hq.one_lt
    rw [Int.natCast_mul] at hd
    exact combine_roots hcop
      (local_root hq (he q hq (dvd_mul_right _ _)) (dvd_trans (dvd_mul_right _ _) hd))
      (ih W hlt hW (fun l hl hlW => he l hl (dvd_mul_of_dvd_right hlW _))
        (dvd_trans (dvd_mul_left _ _) hd))

/-! ## The Jacobi symbols at the two primes -/

/-- A square product of two units gives the same Jacobi symbol for both factors. -/
theorem equal_symbols {p h V : ℕ} (hp : p.Coprime V) (hh : h.Coprime V)
    (hr : ∃ t : ℤ, (V : ℤ) ∣ t^2 - (h : ℤ)*p) :
    J(p | V) = J(h | V) := by
  obtain ⟨t, ht⟩ := hr
  have hnonneg : 0 ≤ J(h | V) * J(p | V) := by
    rw [← jacobiSym.mul_left, jacobiSym.mod_left' (Int.modEq_of_dvd ht).eq, jacobiSym.pow_left]
    exact sq_nonneg _
  have hp' := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hp.isCoprime)
  have hh' := jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hh.isCoprime)
  rcases hp' with ep | ep <;> rcases hh' with eh | eh <;>
    rw [ep, eh] at hnonneg ⊢ <;> norm_num at hnonneg

/-- Reciprocity absorbs the sign of `-D` since `D` is 3 modulo 4. -/
theorem negative_symbol {D p : ℕ} (hD : D % 8 = 3) (ho : Odd p) :
    J(-(D : ℤ) | p) = J(p | D) := by
  have hD4 : D % 4 = 3 := by omega
  have hDo : Odd D := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ ho]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with hp | hp
  · rw [ZMod.χ₄_nat_one_mod_four hp, jacobiSym.quadratic_reciprocity_one_mod_four' hDo hp,
      one_mul]
  · rw [ZMod.χ₄_nat_three_mod_four hp, jacobiSym.quadratic_reciprocity_three_mod_four hD4 hp,
      neg_one_mul, neg_neg]

/-- At the auxiliary prime the congruence fixes the symbol over `D`. -/
theorem auxiliary_symbol {D h : ℕ} (hD : D % 8 = 3) (hd : (D : ℤ) ∣ (h : ℤ) + 2) :
    J(h | D) = 1 := by
  have hmod : (h : ℤ) ≡ -2 [ZMOD D] :=
    (Int.modEq_of_dvd (by simpa only [sub_neg_eq_add] using hd :
      (D : ℤ) ∣ (h : ℤ) - -2)).symm
  exact (jacobiSym.mod_left' hmod.eq).trans (ThreeSquares.jacobi_neg_two hD)

/-- For a shared factor `p`, exactly one of `p,V` is 1 modulo 4.
The two symbols can therefore be interchanged without a sign. -/
theorem shared_symbol {p V : ℕ} (ho : Odd p) (hD : (p*V) % 8 = 3) :
    J(V | p) = J(p | V) := by
  have hVo : Odd V := (show Odd (p*V) from Nat.odd_iff.mpr (by omega)).of_dvd_nat
    (dvd_mul_left _ _)
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with hp | hp
  · exact jacobiSym.quadratic_reciprocity_one_mod_four' hVo hp
  · have hm : (p*V) % 4 = 3 := by omega
    rw [Nat.mul_mod, hp] at hm
    exact jacobiSym.quadratic_reciprocity_one_mod_four (by omega) ho

/-! ## Applying the integral conic criterion -/

/-- Divide a square root of `a*b` by the unit `a` modulo `n`. -/
theorem divide_root {a b n : ℤ} (hc : IsCoprime a n) (hr : ∃ t : ℤ, n ∣ t^2 - a*b) :
    ∃ r : ℤ, n ∣ a*r^2 - b := by
  obtain ⟨u, v, huv⟩ := hc
  obtain ⟨t, k, hk⟩ := hr
  refine ⟨u*t, a*u^2*k - b*(u*a + 1)*v, ?_⟩
  linear_combination a*u^2 * hk + b*(u*a + 1) * huv

/-- A prime occurring only once ensures the strict box bound in the conic criterion. -/
theorem nonsquare {h m : ℕ} (hh : h.Prime) (hc : h.Coprime m) : ¬ IsSquare (h*m) := by
  rintro ⟨x, hx⟩
  have hd : h ∣ x*x := by rw [← hx]; exact dvd_mul_right _ _
  have hx' := (hh.dvd_mul.mp hd).elim id id
  have hs : h*h ∣ h*m := by rw [hx]; exact Nat.mul_dvd_mul hx' hx'
  exact hh.coprime_iff_not_dvd.mp hc (Nat.dvd_of_mul_dvd_mul_left hh.pos hs)

/-- If `p` is prime to `D`, the conic coefficients are `1, D, h*p`. -/
theorem coprime_case {p D h : ℕ} (hp : p.Prime) (ho : Odd p) (hD : D % 8 = 3)
    (hh : h.Prime) (hc : h.Coprime D) (hpD : p.Coprime D) (hhp : h.Coprime p)
    (hj : J(h | D) = 1) (hr : ∃ t : ℤ, (D : ℤ) ∣ t^2 - (h : ℤ)*p)
    (hn : ∃ t : ℤ, (h : ℤ) ∣ t^2 - -(D : ℤ)) :
    ∃ x y z : ℤ, z ≠ 0 ∧ x^2 + (D : ℤ)*y^2 = (h : ℤ)*p*z^2 := by
  have hprod : (h*p).Coprime D := Nat.coprime_mul_iff_left.mpr ⟨hc, hpD⟩
  have hns : ¬ IsSquare (D * (h*p)) := by
    rw [mul_left_comm]
    exact nonsquare hh (Nat.coprime_mul_iff_right.mpr ⟨hc, hhp⟩)
  have hjp : J(-(D : ℤ) | p) = 1 :=
    (negative_symbol hD ho).trans ((equal_symbols hpD hc hr).trans hj)
  obtain ⟨t, ht⟩ := combine_roots hhp hn (ThreeSquares.modular_root hp hjp)
  obtain ⟨s, hs⟩ := divide_root (b := 1) hprod.isCoprime
    (by simpa only [Int.natCast_mul, mul_one] using hr)
  simpa only [Int.natCast_one, Int.natCast_mul, one_mul] using
    ThreeSquares.legendre_conic (a := 1) (b := D) (c := h*p)
      Nat.one_pos (by omega) (Nat.mul_pos hh.pos hp.pos)
      (Nat.coprime_one_left D).isCoprime (Nat.coprime_one_left (h*p)).isCoprime
      hprod.isCoprime.symm hns 0 s t
      (by simp) (by simpa only [Int.natCast_one] using hs)
      (by simpa only [Int.natCast_one, one_mul, sub_neg_eq_add] using ht)

/-- If `D = p*V`, use the coefficients `p, V, h` and multiply the first
coordinate of the solution by `p`. This includes the case `V = 1`. -/
theorem shared_case {p V h : ℕ} (hp : p.Prime) (ho : Odd p) (hD : (p*V) % 8 = 3)
    (hs : Squarefree (p*V)) (hh : h.Prime) (hc : h.Coprime (p*V))
    (hj : J(h | p*V) = 1) (hr : ∃ t : ℤ, (↑(p*V) : ℤ) ∣ t^2 - (h : ℤ)*p)
    (hn : ∃ t : ℤ, (h : ℤ) ∣ t^2 - -(↑(p*V) : ℤ)) :
    ∃ x y z : ℤ, z ≠ 0 ∧ x^2 + (↑(p*V) : ℤ)*y^2 = (h : ℤ)*p*z^2 := by
  obtain ⟨hpV, _, hV⟩ := Nat.squarefree_mul_iff.mp hs
  obtain ⟨hhp, hhV⟩ := Nat.coprime_mul_iff_right.mp hc
  have hrV : ∃ t : ℤ, (V : ℤ) ∣ t^2 - (h : ℤ)*p := by
    obtain ⟨t, ht⟩ := hr
    exact ⟨t, dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)) ht⟩
  have hjp : J((V : ℤ)*h | p) = 1 := by
    rw [jacobiSym.mul_left, shared_symbol ho hD, equal_symbols hpV hhV hrV, mul_comm,
      ← jacobiSym.mul_right' _ hp.ne_zero hV.ne_zero]
    exact hj
  obtain ⟨r, hr'⟩ := divide_root hpV.symm.isCoprime (ThreeSquares.modular_root hp hjp)
  obtain ⟨s, hs'⟩ := divide_root hhV.isCoprime hrV
  obtain ⟨t, ht⟩ := divide_root (b := -(V : ℤ)) hhp.symm.isCoprime
    (by simpa only [Int.natCast_mul, mul_neg] using hn)
  have hns : ¬ IsSquare (V*h) := by rw [mul_comm]; exact nonsquare hh hhV
  obtain ⟨x, y, z, hz, heq⟩ := ThreeSquares.legendre_conic hp.pos
    (Nat.pos_of_ne_zero hV.ne_zero) hh.pos hpV.isCoprime hhp.symm.isCoprime
    hhV.symm.isCoprime hns r s t hr' hs' (by simpa only [sub_neg_eq_add] using ht)
  refine ⟨(p : ℤ)*x, y, z, hz, ?_⟩
  rw [Int.natCast_mul]
  linear_combination (p : ℤ) * heq

end TransferConic

open TransferConic in
/-- Each squarefree eligible normal parameter gives a rational representation
of `h*p` by `x^2 + D*y^2`, with nonzero integral denominator `z`. -/
theorem transfer_conic {p D h : ℕ} (hp : p.Prime) (ho : Odd p) (hD : D % 8 = 3)
    (hs : Squarefree D) (he : ∀ q : ℕ, q.Prime → q ∣ D → NegSquare q (2*p))
    (hh : h.Prime) (hh8 : h % 8 = 3) (hc : IsCoprime (h : ℤ) D)
    (hd : (D : ℤ) ∣ (h : ℤ) + 2) :
    ∃ x y z : ℤ, z ≠ 0 ∧ x^2 + (D : ℤ)*y^2 = (h : ℤ)*p*z^2 := by
  by_cases heq : h = p
  · subst h
    exact ⟨p, 0, 1, one_ne_zero, by ring⟩
  have hr := eligible_root hs he hd
  have hj := auxiliary_symbol hD hd
  have hho : Odd h := Nat.odd_iff.mpr (by omega)
  have hn := ThreeSquares.modular_root hh ((negative_symbol hD hho).trans hj)
  by_cases hpd : p ∣ D
  · obtain ⟨V, rfl⟩ := hpd
    exact shared_case hp ho hD hs hh hc.natCoprime hj hr hn
  · exact coprime_case hp ho hD hh hc.natCoprime (hp.coprime_iff_not_dvd.mpr hpd)
      ((Nat.coprime_primes hh hp).mpr heq) hj hr hn

end PlanarCycles
