import PlanarCycles.RefinedSelection

/-!
# A progression excluding eligible primes in a bounded interval

We prescribe the class 37 modulo 210 and a reduced class at each prime
in the interval from 7 (exclusive) to `B` (inclusive). These conditions
make `-10 * P` a nonsquare at every prime in that interval.
-/

namespace PlanarCycles

/-- With normal parameter 1, the nonsquare clause of the local choice
applies at every prime. Taking the first factor to be 5 gives `-10 * P`. -/
theorem composite_local_class {q : ℕ} (hq : q.Prime) (hq7 : 7 < q) :
    ∃ b : ℕ, b.Coprime q ∧ ∀ P : ℕ, P ≡ b [MOD q] → ¬ NegSquare q (10 * P) :=
  have hc : Nat.Coprime 5 q :=
    (Nat.coprime_of_lt_prime (by decide : 5 ≠ 0) ((by decide : 5 < 7).trans hq7) hq).symm
  let ⟨b, hb, h⟩ :=
    RefinedSelection.local_choice 1 hq ((by decide : 3 < 7).trans hq7) hc
  ⟨b, hb, fun P he hs =>
    (h P he).2 hq.not_dvd_one
      (Produce.negsquare_cast hq ((congrArg (NegSquare q) (Nat.mul_assoc 2 5 P)).mp hs))⟩

/-- The extra local conditions have moduli coprime to the fixed modulus. -/
theorem composite_coprime_210 {q : ℕ} (hq : q.Prime) (hq7 : 7 < q) : q.Coprime 210 :=
  have small (a : ℕ) (ha : a ≠ 0) (hle : a ≤ 7) : q.Coprime a :=
    Nat.coprime_of_lt_prime ha (hle.trans_lt hq7) hq
  show q.Coprime (6 * (5 * 7)) from
    Nat.coprime_mul_iff_right.mpr ⟨small 6 (by decide) (by decide),
      Nat.coprime_mul_iff_right.mpr ⟨small 5 (by decide) (by decide), small 7 (by decide) le_rfl⟩⟩

/-- Combine all local classes by the Chinese remainder theorem, then
choose a prime beyond the interval by Dirichlet's theorem. The empty
product also covers bounds at most 7. -/
theorem composite_progression (B : ℕ) :
    ∃ P : ℕ, P.Prime ∧ max B 7 < P ∧ P % 210 = 37 ∧
      ∀ q : ℕ, q.Prime → 7 < q → q ≤ B → ¬ NegSquare q (10 * P) :=
  let t := (Finset.range (B + 1)).filter (fun q => q.Prime ∧ 7 < q)
  have cond (q : ℕ) (h : q ∈ t) : q.Prime ∧ 7 < q := (Finset.mem_filter.mp h).2
  have choice (q : ℕ) : ∃ b : ℕ, q ∈ t → b.Coprime q ∧
      ∀ P : ℕ, P ≡ b [MOD q] → ¬ NegSquare q (10 * P) :=
    if h : q ∈ t then
      let ⟨b, hb⟩ := composite_local_class (cond q h).1 (cond q h).2
      ⟨b, fun _ => hb⟩
    else ⟨1, fun h' => (h h').elim⟩
  let f (q : ℕ) := (choice q).choose
  let k := Nat.chineseRemainderOfFinset f (fun q => q) t
    (fun q h => (cond q h).1.ne_zero)
    (fun i hi j hj h => (Nat.coprime_primes (cond i hi).1 (cond j hj).1).mpr h)
  let M := ∏ q ∈ t, q
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q h => (cond q h).1.ne_zero
  have hc : M.Coprime 210 :=
    Nat.coprime_prod_left_iff.mpr fun q h => composite_coprime_210 (cond q h).1 (cond q h).2
  have hk : k.val.Coprime M :=
    Nat.coprime_prod_right_iff.mpr fun q h =>
      (k.property q h).gcd_eq.trans ((choice q).choose_spec h).1
  let ⟨a, haM, ha210⟩ := Nat.chineseRemainder hc k.val 37
  have ha : a.Coprime (M * 210) :=
    Nat.coprime_mul_iff_right.mpr ⟨haM.gcd_eq.trans hk, ha210.gcd_eq.trans (by decide)⟩
  let ⟨P, hlt, hp, he⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 7) (Nat.mul_ne_zero hM (by decide)) ha
  have hPM : P ≡ k.val [MOD M] := (he.of_dvd (dvd_mul_right _ _)).trans haM
  have h37 : P ≡ 37 [MOD 210] := (he.of_dvd (dvd_mul_left _ _)).trans ha210
  ⟨P, hp, hlt, h37, fun q hq hq7 hqB =>
    have h : q ∈ t := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hqB), hq, hq7⟩
    ((choice q).choose_spec h).2 P
      ((hPM.of_dvd (Finset.dvd_prod_of_mem (fun i => i) h)).trans (k.property q h))⟩

end PlanarCycles
