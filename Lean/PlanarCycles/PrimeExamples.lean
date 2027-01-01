import PlanarCycles.TheoremC

/-!
# Certifying rational minima by a finite search

For each candidate prime `q` we test the same representatives as in the
interactive examples, from zero through `q / 2`. This includes the zero
root when `q = p`. A successful scan through `k` and a failed scan through
`k - 1` certify the exact minimum by Theorem C.
-/

namespace PlanarCycles

/-- Search one representative from each pair of opposite residues modulo `q`. -/
def negSquareScan (q t : ℕ) : Bool :=
  (List.range (q / 2 + 1)).any fun x => decide ((x ^ 2 + t) % q = 0)

/-- At a prime modulus the homogeneous denominator is invertible.
A root of least absolute value gives a witness in the search interval. -/
theorem negSquareScan_iff {q t : ℕ} (hq : q.Prime) :
    negSquareScan q t = true ↔ NegSquare q t := by
  simp only [negSquareScan, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨x, _, hx⟩
    refine ⟨x, 1, (Nat.prime_iff_prime_int.mp hq).not_dvd_one, ?_⟩
    rw [one_pow, mul_one]
    exact_mod_cast hx
  · intro h
    let : NeZero q := ⟨hq.ne_zero⟩
    obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq _).mp (Produce.negsquare_cast hq h)
    refine ⟨z.valMinAbs.natAbs, ZMod.natAbs_valMinAbs_le z, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, ZMod.natCast_natAbs_valMinAbs]
    split <;> simp only [neg_sq, ← hz, neg_add_cancel]

/-- Search the primes up to and including `n` in one residue class modulo eight. -/
def eligibleScan (p i n : ℕ) : Bool :=
  (List.range (n + 1)).any fun q =>
    decide (q % 8 = i ∧ q.Prime) && negSquareScan q (2 * p)

theorem eligibleScan_iff {p i n : ℕ} : eligibleScan p i n = true ↔ EligibleBelow p i n := by
  simp only [eligibleScan, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hn, ⟨hi, hq⟩, hs⟩
    exact ⟨q, hq, hi, (negSquareScan_iff hq).mp hs, hn⟩
  · rintro ⟨q, hq, hi, hs, hn⟩
    exact ⟨q, hn, ⟨hi, hq⟩, (negSquareScan_iff hq).mpr hs⟩

/-- Class 3 suffices on its own. Otherwise both classes 5 and 7 are required. -/
def primeScan (p n : ℕ) : Bool :=
  eligibleScan p 3 n || (eligibleScan p 5 n && eligibleScan p 7 n)

theorem primeScan_iff {p n : ℕ} : primeScan p n = true ↔ PrimeThreshold p n := by
  simp only [primeScan, Bool.or_eq_true, Bool.and_eq_true, eligibleScan_iff, PrimeThreshold]

theorem qwalk_le_iff_scan {p n : ℕ} (hp : p.Prime) (ho : Odd p) :
    (∃ L : List QVec, QWalk (2 * p) L ∧ L.length ≤ n) ↔ primeScan p n = true :=
  (qwalk_le_iff_primeThreshold hp ho).trans primeScan_iff.symm

/-- Two adjacent bounds suffice. At zero both scans agree, and no odd walk
has length zero, so the equivalence holds for every natural index. -/
theorem minimum_iff_scan {p k : ℕ} (hp : p.Prime) (ho : Odd p) :
    QMinimum (2 * p) k ↔ primeScan p k = true ∧ primeScan p (k - 1) = false := by
  rw [← Bool.not_eq_true, ← qwalk_le_iff_scan hp ho, ← qwalk_le_iff_scan hp ho]
  constructor
  · rintro ⟨⟨L, hL, rfl⟩, hmin⟩
    refine ⟨⟨L, hL, le_rfl⟩, ?_⟩
    rintro ⟨M, hM, hlen⟩
    have hbound := hmin M hM
    have hodd := hL.odd
    omega
  · rintro ⟨⟨L, hL, hle⟩, hprev⟩
    have lower (M : List QVec) (hM : QWalk (2 * p) M) : k ≤ M.length :=
      le_of_not_gt fun h => hprev ⟨M, hM, Nat.le_sub_one_of_lt h⟩
    exact ⟨⟨L, hL, le_antisymm hle (lower L hL)⟩, lower⟩

/-! ## Exact minima -/

theorem qminimum_6 : QMinimum 6 3 :=
  (minimum_iff_scan (p := 3) (by decide) (by decide)).mpr (by decide)

theorem qminimum_10 : QMinimum 10 7 :=
  (minimum_iff_scan (p := 5) (by decide) (by decide)).mpr (by decide)

theorem qminimum_22 : QMinimum 22 11 :=
  (minimum_iff_scan (p := 11) (by decide) (by decide)).mpr (by decide)

theorem qminimum_58 : QMinimum 58 31 :=
  (minimum_iff_scan (p := 29) (by decide) (by decide)).mpr (by decide)

theorem qminimum_7522 : QMinimum 7522 67 := by
  -- For the input prime, trial division only needs divisors up to 61.
  have hp : Nat.Prime 3761 := by
    have test : ∀ i : Fin 62, 2 ≤ i.val → ¬ i.val ∣ 3761 := by decide
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide, fun m hm hle => ?_⟩
    exact test ⟨m, hle.trans_lt (Nat.sqrt_lt.mpr (by decide))⟩ hm
  exact (minimum_iff_scan hp (by decide)).mpr (by decide)

end PlanarCycles
