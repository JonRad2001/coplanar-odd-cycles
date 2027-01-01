import PlanarCycles.PrimeThreshold

/-!
# From a prime threshold to the exact rational minimum

The arithmetic step selects a squarefree product `d * r` and bounds its
larger factor `r` by the proposed length. The only geometric input for
the converse is a walk of length `r` for these parameters.
-/

namespace PlanarCycles

theorem eligible_of_prime_dvd {p q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (he : NegSquare r (2 * p)) (hqr : q ∣ r) : NegSquare q (2 * p) :=
  ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr).symm ▸ he

theorem eligible_pair {p d r : ℕ} (hd : d.Prime) (hr : r.Prime) (hlt : d < r)
    (ed : NegSquare d (2 * p)) (er : NegSquare r (2 * p)) :
    Squarefree (d * r) ∧ ∀ q : ℕ, q.Prime → q ∣ d * r → NegSquare q (2 * p) :=
  ⟨Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes hd hr).mpr hlt.ne, hd.prime.squarefree, hr.prime.squarefree⟩,
    fun _ hq hdiv => (hq.dvd_mul.mp hdiv).elim
      (eligible_of_prime_dvd hq hd ed) (eligible_of_prime_dvd hq hr er)⟩

/-- In class 3 take the other factor to be 1. In classes 5 and 7 choose
the larger prime for the length and the smaller one for the other factor. -/
theorem PrimeThreshold.parameters {p k : ℕ} (h : PrimeThreshold p k) :
    ∃ r d : ℕ, r ≤ k ∧ r.Prime ∧ r % 8 ≠ 1 ∧ 0 < d ∧ d < r ∧ (d * r) % 8 = 3 ∧
      Squarefree (d * r) ∧ ∀ q : ℕ, q.Prime → q ∣ d * r → NegSquare q (2 * p) :=
  match h with
  | .inl ⟨r, hr, h3, er, hle⟩ =>
    ⟨r, 1, hle, hr, by omega, Nat.one_pos, hr.one_lt,
      (congrArg (· % 8) (one_mul r)).trans h3,
      (Nat.squarefree_mul (Nat.coprime_one_left r)).mpr ⟨squarefree_one, hr.prime.squarefree⟩,
      fun _ hq hdiv => eligible_of_prime_dvd hq hr er (by simpa only [one_mul] using hdiv)⟩
  | .inr ⟨⟨a, ha, h5, ea, hle⟩, ⟨b, hb, h7, eb, hle'⟩⟩ =>
    have ha5 : a ≡ 5 [MOD 8] := h5
    have hb7 : b ≡ 7 [MOD 8] := h7
    match lt_or_gt_of_ne (show a ≠ b by omega) with
    | .inl hab => ⟨b, a, hle', hb, by omega, ha.pos, hab, ha5.mul hb7,
        eligible_pair ha hb hab ea eb⟩
    | .inr hba => ⟨a, b, hle, ha, by omega, hb.pos, hba, hb7.mul ha5,
        eligible_pair hb ha hba eb ea⟩

section

variable {p : ℕ}
variable (build : ∀ {r d : ℕ}, r.Prime → 0 < d → d < r → (d * r) % 8 = 3 →
  Squarefree (d * r) → (∀ q : ℕ, q.Prime → q ∣ d * r → NegSquare q (2 * p)) →
  ∃ L : List QVec, QWalk (2 * p) L ∧ L.length = r)

include build

theorem realize_threshold {k : ℕ} (h : PrimeThreshold p k) :
    ∃ r : ℕ, r ≤ k ∧ r.Prime ∧ r % 8 ≠ 1 ∧ ∃ L : List QVec, QWalk (2 * p) L ∧ L.length = r :=
  let ⟨r, _, hle, hr, h8, hd, hlt, hD, hs, he⟩ := h.parameters
  ⟨r, hle, hr, h8, build hr hd hlt hD hs he⟩

/-- The sublevel criterion, with the walk construction as the only input. -/
theorem qwalk_le_iff_primeThreshold_of_eligible_walk (ho : Odd p) {k : ℕ} :
    (∃ L : List QVec, QWalk (2 * p) L ∧ L.length ≤ k) ↔ PrimeThreshold p k :=
  ⟨fun ⟨_, hL, hle⟩ => (qwalk_primeThreshold ho hL).mono hle,
    fun h =>
      let ⟨_, hle, _, _, L, hL, heq⟩ := realize_threshold build h
      ⟨L, hL, heq.trans_le hle⟩⟩

open scoped Classical in
/-- At the least true threshold the realized prime length cannot be smaller. -/
theorem theorem_C_of_eligible_walk (ho : Odd p) :
    ∃ k : ℕ, QMinimum (2 * p) k ∧ k.Prime ∧ k % 8 ≠ 1 ∧
      ∀ n : ℕ, k ≤ n ↔ PrimeThreshold p n :=
  have hex := primeThreshold_exists ho
  let k := Nat.find hex
  have hk : PrimeThreshold p k := Nat.find_spec hex
  have hiff (n : ℕ) : k ≤ n ↔ PrimeThreshold p n := ⟨hk.mono, Nat.find_min' hex⟩
  have lower (L : List QVec) (hL : QWalk (2 * p) L) : k ≤ L.length :=
    (hiff _).mpr (qwalk_primeThreshold ho hL)
  let ⟨r, hle, hr, h8, L, hL, heq⟩ := realize_threshold build hk
  have hrk : r = k := le_antisymm hle ((lower L hL).trans_eq heq)
  ⟨k, ⟨⟨L, hL, heq.trans hrk⟩, lower⟩, hrk ▸ hr, hrk ▸ h8, hiff⟩

end

end PlanarCycles
