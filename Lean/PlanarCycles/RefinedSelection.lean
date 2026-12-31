import PlanarCycles.Frame
import PlanarCycles.ThreeSquares
import PlanarCycles.SelectPrime

/-!
# Choosing a squarefree coefficient for the refined minimum

We use primes in the class 11 modulo 24. A second prime is needed
only when the prescribed minimum is 1 modulo 8. At primes dividing
the squared normal D we prescribe m = -2, and elsewhere below the
minimum we exclude the square class of -2m.
-/

open scoped NumberTheorySymbols

namespace PlanarCycles
namespace RefinedSelection

/-- The two requirements at a given odd prime are mutually exclusive. -/
def LocalClass (D q m : ℕ) : Prop :=
  (q ∣ D → q ∣ m + 2) ∧ (¬ q ∣ D → ¬ IsSquare (-((2 * m : ℕ) : ZMod q)))

/-- Pick the residue of the full product before dividing by its first factor. -/
theorem target_unit (D q : ℕ) [Fact q.Prime] (hq : 3 < q) :
    ∃ z : ZMod q, z ≠ 0 ∧ (q ∣ D → z = -2) ∧ (¬ q ∣ D → ¬ IsSquare (-2 * z)) :=
  have h₂ : (2 : ZMod q) ≠ 0 :=
    fun h => hq.not_ge ((Nat.le_of_dvd (by decide : 0 < 2)
      ((ZMod.natCast_eq_zero_iff 2 q).mp h)).trans (by decide))
  have hn := neg_ne_zero.mpr h₂
  if h : q ∣ D then
    ⟨-2, hn, fun _ => rfl, fun hn' => (hn' h).elim⟩
  else
    have hc : ringChar (ZMod q) ≠ 2 :=
      ne_of_eq_of_ne (ZMod.ringChar_zmod_n q) (ne_of_gt (lt_trans (by decide : 2 < 3) hq))
    let ⟨u, hu⟩ := FiniteField.exists_nonsquare hc
    have hu₀ : u ≠ 0 := fun e => hu ⟨0, e.trans (zero_mul 0).symm⟩
    ⟨u / -2, div_ne_zero hu₀ hn, fun h' => (h h').elim,
      fun _ hs => hu ((mul_div_cancel₀ u hn) ▸ hs)⟩

/-- Divide by the nonzero first factor to obtain a reduced class for P. -/
theorem local_choice {a q : ℕ} (D : ℕ) (hq : q.Prime) (hq3 : 3 < q)
    (ha : a.Coprime q) :
    ∃ b : ℕ, b.Coprime q ∧ ∀ P : ℕ, P ≡ b [MOD q] → LocalClass D q (a * P) :=
  letI : Fact q.Prime := ⟨hq⟩
  let ⟨z, hz, h₁, h₂⟩ := target_unit D q hq3
  have ha₀ : (a : ZMod q) ≠ 0 :=
    fun h => hq.coprime_iff_not_dvd.mp ha.symm ((ZMod.natCast_eq_zero_iff a q).mp h)
  let w := z / (a : ZMod q)
  have hw : w ≠ 0 := div_ne_zero hz ha₀
  have hb : w.val.Coprime q := (hq.coprime_iff_not_dvd.mpr fun h =>
    hw ((ZMod.natCast_zmod_val w).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))).symm
  ⟨w.val, hb, fun P hi =>
    have hP : (P : ZMod q) = w :=
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hi).trans (ZMod.natCast_zmod_val w)
    have he : ((a * P : ℕ) : ZMod q) = z :=
      (Nat.cast_mul a P).trans ((congrArg ((a : ZMod q) * ·) hP).trans (mul_div_cancel₀ z ha₀))
    ⟨fun h => (ZMod.natCast_eq_zero_iff _ _).mp
       ((Nat.cast_add (a*P) 2).trans ((congrArg (· + (2 : ZMod q)) (he.trans (h₁ h))).trans
         (neg_add_cancel _))),
      fun h hs =>
        have e : -((2 * (a*P) : ℕ) : ZMod q) = -2 * z :=
          (congrArg Neg.neg ((Nat.cast_mul 2 (a*P)).trans
            (congrArg ((2 : ZMod q) * ·) he))).trans (neg_mul (2 : ZMod q) z).symm
        h₂ h (e ▸ hs)⟩⟩

/-- A prime above 3 is coprime to 24. -/
theorem coprime24 {q : ℕ} (hq : q.Prime) (h : 3 < q) : q.Coprime 24 :=
  have h₃ : q.Coprime 3 := Nat.coprime_of_lt_prime (by decide) h hq
  have h₂ : q.Coprime 2 := Nat.coprime_of_lt_prime (by decide)
    (lt_trans (by decide : 2 < 3) h) hq
  Nat.coprime_mul_iff_right.mpr (show q.Coprime 3 ∧ q.Coprime (2^3) from ⟨h₃, h₂.pow_right 3⟩)

/-- The class 11 modulo 24 fixes both the parity symbol and inertness at 3. -/
theorem progression {q a : ℕ} (hq : q.Coprime 24) (hq0 : q ≠ 0)
    (ha : a.Coprime q) (N : ℕ) :
    ∃ P : ℕ, P.Prime ∧ N < P ∧ P % 8 = 3 ∧ P % 3 = 2 ∧ P ≡ a [MOD q] :=
  let ⟨k, hk, hk'⟩ := Nat.chineseRemainder hq a 11
  have hu : k.Coprime (q * 24) :=
    Nat.coprime_mul_iff_right.mpr ⟨hk.gcd_eq.trans ha, hk'.gcd_eq.trans (by decide)⟩
  let ⟨P, hn, hp, he⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (Nat.mul_ne_zero hq0 (by decide)) hu
  have h24 : P ≡ 11 [MOD 24] := (he.of_dvd (dvd_mul_left _ _)).trans hk'
  ⟨P, hp, hn, h24.of_dvd (by decide : 8 ∣ 24), h24.of_dvd (by decide : 3 ∣ 24),
    (he.of_dvd (dvd_mul_right _ _)).trans hk⟩

/-- Impose all conditions away from 2 and 3 simultaneously. -/
theorem product_prime {r a : ℕ} (D N : ℕ)
    (ha : ∀ q : ℕ, q.Prime → q ≤ r → a.Coprime q) :
    ∃ P : ℕ, P.Prime ∧ N < P ∧ P % 8 = 3 ∧ P % 3 = 2 ∧
      ∀ q : ℕ, q.Prime → 3 < q → q ≤ r → LocalClass D q (a * P) :=
  let t := (Finset.range (r+1)).filter (fun q => q.Prime ∧ 3 < q)
  have cond (q : ℕ) (h : q ∈ t) : q.Prime ∧ 3 < q := (Finset.mem_filter.mp h).2
  have bound (q : ℕ) (h : q ∈ t) := Nat.le_of_lt_succ
    (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  have choice (q : ℕ) : ∃ b : ℕ, q ∈ t → b.Coprime q ∧
      ∀ P : ℕ, P ≡ b [MOD q] → LocalClass D q (a * P) :=
    if h : q ∈ t then
      let ⟨b, hb⟩ := local_choice D (cond q h).1 (cond q h).2 (ha q (cond q h).1 (bound q h))
      ⟨b, fun _ => hb⟩
    else ⟨1, fun h' => (h h').elim⟩
  let f (q : ℕ) := (choice q).choose
  let k := Nat.chineseRemainderOfFinset f (fun q => q) t
    (fun q h => (cond q h).1.ne_zero)
    (fun i hi j hj h => (Nat.coprime_primes (cond i hi).1 (cond j hj).1).mpr h)
  have hcop : (∏ q ∈ t, q).Coprime 24 :=
    Nat.coprime_prod_left_iff.mpr fun q h => coprime24 (cond q h).1 (cond q h).2
  have hn : (∏ q ∈ t, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q h => (cond q h).1.ne_zero
  have hk : k.val.Coprime (∏ q ∈ t, q) :=
    Nat.coprime_prod_right_iff.mpr fun q h =>
      (k.property q h).gcd_eq.trans ((choice q).choose_spec h).1
  let ⟨P, hp, hlt, h8, h3, he⟩ := progression hcop hn hk N
  ⟨P, hp, hlt, h8, h3, fun q hq hq3 hqr =>
    have h : q ∈ t := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hqr), hq, hq3⟩
    ((choice q).choose_spec h).2 P
      ((he.of_dvd (Finset.dvd_prod_of_mem (fun i => i) h)).trans (k.property q h))⟩

/-- Either there is no extra factor, or the prescribed normal contains 3. -/
def First (r d a : ℕ) : Prop :=
  (d ≠ 3 ∧ a = 1) ∨ (d = 3 ∧ a.Prime ∧ r < a ∧ a % 8 = 3 ∧ a % 3 = 2)

theorem First.coprime {r d a : ℕ} (h : First r d a) {q : ℕ} (hq : 0 < q)
    (hqr : q ≤ r) : a.Coprime q :=
  h.elim (fun h₁ => h₁.2.symm ▸ Nat.coprime_one_left q)
    (fun h₂ => Nat.coprime_of_lt_prime hq.ne' (hqr.trans_lt h₂.2.2.1) h₂.2.1)

theorem First.odd {r d a : ℕ} (h : First r d a) : Odd a :=
  h.elim (fun h₁ => h₁.2.symm ▸ odd_one)
    (fun ⟨_, _, _, h8, _⟩ => Nat.odd_iff.mpr (by omega))

/-- The extra factor has symbol -1 at each of 3 and r. -/
theorem first_factor {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) (d : ℕ) :
    ∃ a : ℕ, First r d a ∧ J(a | d*r) = 1 :=
  if hd : d = 3 then
    let ⟨b, hb, hj⟩ := plane_nonsquare_class hr (by omega)
    let ⟨a, ha, hlt, h8, h3, he⟩ :=
      progression (coprime24 hr (by omega)) hr.ne_zero hb r
    have hjr : J(a | r) = -1 := (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr he)).trans hj
    have he3 : a ≡ 2 [MOD 3] := h3
    have hj3 : J(a | 3) = -1 :=
      (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr he3)).trans (by norm_num)
    ⟨a, Or.inr ⟨hd, ha, hlt, h8, h3⟩,
      by rw [hd, jacobiSym.mul_right' _ (by decide) hr.ne_zero, hj3, hjr, neg_mul_neg, one_mul]⟩
  else
    ⟨1, Or.inl ⟨hd, rfl⟩, by simp⟩

/-- A prime below r dividing dr must divide d. -/
theorem small_factor {d r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hqr : q < r)
    (h : q ∣ d*r) : q ∣ d :=
  (hq.dvd_mul.mp h).resolve_right (fun h' =>
    hqr.ne ((Nat.prime_dvd_prime_iff_eq hq hr).mp h'))

/-- The class modulo 3 was already imposed by the progression modulo 24. -/
theorem at_three {r d a P : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hdp : d = 1 ∨ d.Prime) (ha : First r d a) (hp3 : P % 3 = 2) :
    LocalClass (d*r) 3 (a * P) :=
  have h3 : P ≡ 2 [MOD 3] := hp3
  match ha with
  | .inl ⟨hne, ha1⟩ =>
    have he : a*P ≡ 2 [MOD 3] := by simpa only [ha1, one_mul] using h3
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.mul_left 2)
    have hns : ¬ IsSquare (-((2 * 2 : ℕ) : ZMod 3)) := by
      simpa only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] using
        (ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := -(2*2)) (b := 3) (by norm_num))
    ⟨fun h =>
      have h3d := small_factor hr Nat.prime_three (by omega) h
      (hdp.elim (fun e => (show ¬ 3 ∣ 1 by decide) (e ▸ h3d))
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hd).mp h3d).symm)).elim,
      fun _ hs => hns (hh ▸ hs)⟩
  | .inr ⟨hd, _, _, _, ha3⟩ =>
    have he : a ≡ 2 [MOD 3] := ha3
    ⟨fun _ => Nat.modEq_zero_iff_dvd.mp
        (((he.mul h3).add_right 2).trans (by decide : 2*2+2 ≡ 0 [MOD 3])),
      fun h => (h (dvd_mul_of_dvd_left (show 3 ∣ d from hd.symm ▸ dvd_refl 3) r)).elim⟩

theorem factor_data {r d : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hd : 0 < d) (hd7 : d ≤ 7) (h8 : (d*r)%8 = 3) :
    Odd d ∧ (d = 1 ∨ d.Prime) ∧ (d = 3 ↔ r%8 = 1) :=
  have ho := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hs := Produce.sum_mod_eight h8
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hdp : d = 1 ∨ d.Prime :=
    (show d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 by omega).imp_right
      (fun he => he.elim (fun h₃ => h₃.symm ▸ Nat.prime_three) fun h' =>
        h'.elim (fun h₅ => h₅.symm ▸ Nat.prime_five)
          (fun h₇ => h₇.symm ▸ Nat.prime_seven))
  ⟨hdodd, hdp, by omega⟩

/-- Recover divisibility by the whole normal and the small-prime condition. -/
theorem local_consequences {r d m : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hd : 0 < d) (hd7 : d ≤ 7) (hdr : d < r) (hdodd : Odd d) (hdp : d = 1 ∨ d.Prime)
    (h : ∀ q : ℕ, q.Prime → Odd q → q ≤ r → LocalClass (d*r) q m) :
    (↑(d*r) : ℤ) ∣ (m : ℤ) + 2 ∧ SmallPrimeCondition r (2*m) :=
  have ho := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hdv : d ∣ m + 2 := hdp.elim (fun e => e.symm ▸ one_dvd _)
    (fun hp => (h d hp hdodd hdr.le).1 (dvd_mul_right _ _))
  have hrv : r ∣ m + 2 := (h r hr (Nat.odd_iff.mpr ho) le_rfl).1 (dvd_mul_left _ _)
  have hprod := (Nat.coprime_of_lt_prime hd.ne' hdr hr).symm.mul_dvd_of_dvd_of_dvd hdv hrv
  ⟨by exact_mod_cast hprod, d, hd, hd7, fun q hq hqo hqr hneg =>
    small_factor hr hq hqr (Classical.byContradiction fun hn =>
      (h q hq hqo hqr.le).2 hn (Produce.negsquare_cast hq hneg))⟩

/-- Both congruences used by the conic construction. -/
def Roots (D m : ℕ) : Prop :=
  (∃ t : ℤ, (m : ℤ) ∣ t^2 + 2) ∧ (∃ x : ℤ, (m : ℤ) ∣ 2*x^2 - ↑D)

/-- Reciprocity transfers the symbol at D to the two roots at a prime. -/
theorem prime_roots {p D : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hD : D % 8 = 3) (hj : J(p | D) = 1) : Roots D p :=
  have hp2 : p % 2 = 1 := by omega
  have reci := jacobiSym.quadratic_reciprocity_three_mod_four (a := D) (b := p)
    (by omega) (by omega)
  have hj' : J(2 * D | p) = 1 := by
    rw [jacobiSym.mul_left, jacobiSym.at_two (Nat.odd_iff.mpr hp2),
      ZMod.χ₈_nat_eq_if_mod_eight, reci, hj, hp2, hp8]
    decide
  let ⟨t, ht⟩ := ThreeSquares.modular_root hp (ThreeSquares.jacobi_neg_two hp8)
  let ⟨s, k, hk⟩ := ThreeSquares.modular_root hp hj'
  let ⟨u, v, huv⟩ := ThreeSquares.two_coprime (n := p) (Nat.odd_iff.mpr hp2)
  ⟨⟨t, by simpa only [sub_neg_eq_add] using ht⟩,
    ⟨u * s, 2 * u ^ 2 * k - v * (2 * u + 1) * D,
      by linear_combination 2 * u ^ 2 * hk + (2 * u + 1) * D * huv⟩⟩

/-- Only squares are prescribed, so the natural CRT can use absolute values. -/
theorem square_crt {a b : ℕ} (h : a.Coprime b) (x y : ℤ) :
    ∃ z : ℤ, z^2 ≡ x^2 [ZMOD (a : ℤ)] ∧ z^2 ≡ y^2 [ZMOD (b : ℤ)] :=
  let ⟨k, hk, hk'⟩ := Nat.chineseRemainder h x.natAbs y.natAbs
  ⟨k, by simpa only [Int.natAbs_pow_two] using (Int.natCast_modEq_iff.mpr hk).pow 2,
      by simpa only [Int.natAbs_pow_two] using (Int.natCast_modEq_iff.mpr hk').pow 2⟩

theorem product_roots {a b D : ℕ} (h : a.Coprime b)
    (ha : Roots D a) (hb : Roots D b) : Roots D (a * b) :=
  let ⟨⟨t, ht⟩, ⟨x, hx⟩⟩ := ha
  let ⟨⟨s, hs⟩, ⟨y, hy⟩⟩ := hb
  let ⟨u, hu, hu'⟩ := square_crt h t s
  let ⟨v, hv, hv'⟩ := square_crt h x y
  have both {n : ℤ} (h₁ : (a : ℤ) ∣ n) (h₂ : (b : ℤ) ∣ n) : ((a*b : ℕ) : ℤ) ∣ n :=
    (Int.natCast_mul a b).symm ▸ (Nat.isCoprime_iff_coprime.mpr h).mul_dvd h₁ h₂
  ⟨⟨u, both ((hu.add_right 2).dvd_iff.mpr ht) ((hu'.add_right 2).dvd_iff.mpr hs)⟩,
   ⟨v, both (((hv.mul_left 2).sub_right D).dvd_iff.mpr hx)
     (((hv'.mul_left 2).sub_right D).dvd_iff.mpr hy)⟩⟩

/-- The selected large prime occurs exactly once and is inert modulo 3. -/
theorem product_inT {a P : ℕ} (ha : Odd a) (hp : P.Prime) (hp8 : P % 8 = 3)
    (hp3 : P % 3 = 2) (hlt : a < P) : InT (2 * (a * P)) :=
  letI : Fact P.Prime := ⟨hp⟩
  have hpodd : Odd P := Nat.odd_iff.mpr (by omega)
  have ho := Nat.odd_iff.mp (ha.mul hpodd)
  have hpa : ¬ P ∣ a := fun h => hlt.not_ge (Nat.le_of_dvd ha.pos h)
  have hp2 : ¬ P ∣ 2 := fun h => (show 2 < P by omega).not_ge (Nat.le_of_dvd (by decide) h)
  have hv : padicValNat P (2 * (a * P)) = 1 := by
    rw [padicValNat.mul (by decide) (Nat.mul_ne_zero ha.pos.ne' hp.ne_zero),
      padicValNat.mul ha.pos.ne' hp.ne_zero, padicValNat.eq_zero_of_not_dvd hp2,
      padicValNat.eq_zero_of_not_dvd hpa, padicValNat.self hp.one_lt, zero_add, zero_add]
  ⟨by omega, P, hp, hpodd, hp3, hv.symm ▸ odd_one⟩

/-- Since the first factor has symbol one, the other factor inherits it
from the prescribed product congruence. -/
theorem second_symbol {D a P : ℕ} (hD : D % 8 = 3) (ha : J(a | D) = 1)
    (hdv : (D : ℤ) ∣ (↑(a*P) : ℤ) + 2) : J(P | D) = 1 :=
  have he : (↑(a*P) : ℤ) ≡ -2 [ZMOD D] :=
    (Int.modEq_of_dvd (by simpa only [sub_neg_eq_add] using hdv :
      (D : ℤ) ∣ (↑(a*P) : ℤ) - -2)).symm
  have hm := (jacobiSym.mod_left' he.eq).trans (ThreeSquares.jacobi_neg_two hD)
  by simpa only [Int.natCast_mul, jacobiSym.mul_left, ha, one_mul] using hm

theorem first_roots {r d a : ℕ} (ha : First r d a) (hD : (d*r) % 8 = 3)
    (hj : J(a | d*r) = 1) : Roots (d*r) a :=
  ha.elim (fun h₁ => h₁.2.symm ▸
    (show Roots (d*r) 1 from ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩))
    (fun ⟨_, hp, _, h8, _⟩ => prime_roots hp h8 hD hj)

end RefinedSelection

open RefinedSelection in
/-- Choose a coefficient with the prescribed local tests and both modular
roots. Its largest prime can exceed any fixed bound. -/
theorem choose_refined {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) (N : ℕ) :
    ∃ d m P : ℕ, 0 < d ∧ d ≤ 7 ∧ d < r ∧ (d*r)%8 = 3 ∧ Odd m ∧
      IsCoprime (m : ℤ) ↑(d*r) ∧ (↑(d*r) : ℤ) ∣ (m : ℤ) + 2 ∧
      (∃ t : ℤ, (m : ℤ) ∣ t^2 + 2) ∧ (∃ x : ℤ, (m : ℤ) ∣ 2*x^2 - ↑(d*r)) ∧
      InT (2*m) ∧ SmallPrimeCondition r (2*m) ∧ P.Prime ∧ N < P ∧
      ((r%8 ≠ 1 ∧ m = P) ∨ (r%8 = 1 ∧ ∃ p : ℕ, p.Prime ∧ p ≠ P ∧ m = p*P)) :=
  let ⟨d, hd, hd7, hdr, h8, _⟩ := plane_factor hr hr7
  let ⟨ho, hdp, he⟩ := factor_data hr hr7 hd hd7 h8
  let ⟨a, ha, hj⟩ := first_factor hr hr7 d
  let ⟨P, hp, hlt, hp8, hp3, hl⟩ := product_prime (r := r) (a := a) (d*r)
    (max (max r a) N) (fun _ hq hqr => ha.coprime hq.pos hqr)
  have hrp : r < P := (le_max_left r a).trans_lt ((le_max_left _ N).trans_lt hlt)
  have hap : a < P := (le_max_right r a).trans_lt ((le_max_left _ N).trans_lt hlt)
  have hnp : N < P := (le_max_right _ _).trans_lt hlt
  have all_local (q : ℕ) (hq : q.Prime) (hqodd : Odd q) (hqr : q ≤ r) :
      LocalClass (d*r) q (a*P) :=
    have := hq.two_le
    have := Nat.odd_iff.mp hqodd
    if e : q = 3 then e.symm ▸ at_three hr hr7 hdp ha hp3
    else hl q hq (by omega) hqr
  let ⟨hdv, hsmall⟩ := local_consequences hr hr7 hd hd7 hdr ho hdp all_local
  have hc (q : ℕ) (hq : 0 < q) (hqr : q ≤ r) : (a*P).Coprime q :=
    Nat.coprime_mul_iff_left.mpr
      ⟨ha.coprime hq hqr, Nat.coprime_of_lt_prime hq.ne' (hqr.trans_lt hrp) hp⟩
  have hcop := Nat.coprime_mul_iff_right.mpr ⟨hc d hd hdr.le, hc r hr.pos le_rfl⟩
  have hpa := (Nat.coprime_of_lt_prime ha.odd.pos.ne' hap hp).symm
  have hroots := product_roots hpa (first_roots ha h8 hj)
    (prime_roots hp hp8 h8 (second_symbol h8 hj hdv))
  ⟨d, a*P, P, hd, hd7, hdr, h8, ha.odd.mul (Nat.odd_iff.mpr (by omega)),
    Nat.isCoprime_iff_coprime.mpr hcop, hdv, hroots.1, hroots.2,
    product_inT ha.odd hp hp8 hp3 hap, hsmall, hp, hnp,
    ha.elim (fun ⟨hne, ha1⟩ => Or.inl ⟨fun h => hne (he.mpr h), by rw [ha1, one_mul]⟩)
      (fun ⟨h3, hprime, _⟩ => Or.inr ⟨he.mp h3, a, hprime, hap.ne, rfl⟩)⟩

end PlanarCycles
