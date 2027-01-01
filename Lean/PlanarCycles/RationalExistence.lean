import PlanarCycles.ConicWalk
import PlanarCycles.TransferConic
import PlanarCycles.PrimeThreshold

/-!
# Rational planar walks at every squared length congruent to 2 modulo 4

Write the squared length as `2*m` with `m` odd. Choose a large prime `D`
congruent to 3 modulo 8 and to -1 modulo `m`. The latter congruence gives
a square root of `-D` modulo the whole of `m`, including when `m` has
repeated prime factors. The transfer conic then yields a walk of length `D`.

These prime lengths are unbounded. Minimizing over all rational walks gives
the existence assertion of Theorem A.
-/

open scoped NumberTheorySymbols

namespace PlanarCycles
namespace RationalExistence

open TransferConic

/-- Solve the conic for an arbitrary odd multiplier. The auxiliary prime
`h` is larger than `m` because `D ∣ h + 2` and `m + 2 < D`. -/
theorem conic {m D h : ℕ} (hm : Odd m) (hD : D.Prime) (hlt : m + 2 < D)
    (hD8 : D % 8 = 3) (he : (D : ℤ) ≡ -1 [ZMOD (m : ℤ)])
    (hh : h.Prime) (hh8 : h % 8 = 3) (hc : IsCoprime (h : ℤ) D)
    (hd : (D : ℤ) ∣ (h : ℤ) + 2) :
    ∃ x y z : ℤ, z ≠ 0 ∧ x^2 + (D : ℤ)*y^2 = (h : ℤ)*m*z^2 := by
  have hle : (D : ℤ) ≤ (h : ℤ) + 2 := Int.le_of_dvd (by omega) hd
  have hhm : h.Coprime m := Nat.coprime_of_lt_prime hm.pos.ne' (by omega) hh
  have hDm : D.Coprime m := Nat.coprime_of_lt_prime hm.pos.ne' (by omega) hD
  have hprod : (h*m).Coprime D := Nat.coprime_mul_iff_left.mpr ⟨hc.natCoprime, hDm.symm⟩
  have hns : ¬ IsSquare (D * (h*m)) := by
    rw [mul_left_comm]
    exact nonsquare hh (Nat.coprime_mul_iff_right.mpr ⟨hc.natCoprime, hhm⟩)
  have hj := auxiliary_symbol hD8 hd
  have hmodD : J((h : ℤ)*m | D) = 1 := by
    rw [jacobiSym.mul_left, hj, threshold_symbol hm hD8 he, one_mul]
  obtain ⟨s, hs⟩ := divide_root (b := 1) hprod.isCoprime
    (by simpa only [Int.natCast_mul, mul_one] using ThreeSquares.modular_root hD hmodD)
  have hmodh : J(-(D : ℤ) | h) = 1 :=
    (negative_symbol hD8 (Nat.odd_iff.mpr (by omega : h % 2 = 1))).trans hj
  have hmodm : (m : ℤ) ∣ (1 : ℤ)^2 - -(D : ℤ) := by
    simpa only [one_pow, neg_neg] using he.neg.dvd
  obtain ⟨t, ht⟩ := combine_roots hhm (ThreeSquares.modular_root hh hmodh) ⟨1, hmodm⟩
  simpa only [Int.natCast_one, Int.natCast_mul, one_mul] using
    ThreeSquares.legendre_conic (a := 1) (b := D) (c := h*m)
      Nat.one_pos hD.pos (Nat.mul_pos hh.pos hm.pos)
      (Nat.coprime_one_left D).isCoprime (Nat.coprime_one_left (h*m)).isCoprime
      hprod.isCoprime.symm hns 0 s t
      (by simp) (by simpa only [Int.natCast_one] using hs)
      (by simpa only [Int.natCast_one, one_mul, sub_neg_eq_add] using ht)

/-- Every sufficiently large prime in the chosen progression works as a length. -/
theorem walk_of_progression {m D : ℕ} (hm : Odd m) (hD : D.Prime) (hlt : m + 2 < D)
    (hD8 : D % 8 = 3) (he : (D : ℤ) ≡ -1 [ZMOD (m : ℤ)]) :
    ∃ L : List QVec, QWalk (2*m) L ∧ L.length = D := by
  refine walk_of_transfer_conic (d := 1) hm hD Nat.one_pos hD.one_lt
    (by simpa only [one_mul] using hD8) ?_
  simpa only [one_mul] using fun h => conic (h := h) hm hD hlt hD8 he

end RationalExistence

/-- There are arbitrarily large prime lengths of rational walks at fixed
squared step length, even with the length restricted to 3 modulo 8. -/
theorem rational_prime_lengths {t : ℕ} (ht : t % 4 = 2) (N : ℕ) :
    ∃ r : ℕ, r.Prime ∧ N < r ∧ r % 8 = 3 ∧ ∃ L : List QVec, QWalk t L ∧ L.length = r := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, Odd m ∧ t = 2*m :=
    ⟨t / 2, Nat.odd_iff.mpr (by omega), by omega⟩
  obtain ⟨D, hD, hlt, hD8, he⟩ := threshold_progression hm (max N (m + 2))
  exact ⟨D, hD, (le_max_left _ _).trans_lt hlt, hD8,
    RationalExistence.walk_of_progression hm hD ((le_max_right _ _).trans_lt hlt) hD8 he⟩

/-- The set of such prime lengths above any prescribed bound is infinite. -/
theorem rational_prime_lengths_infinite {t : ℕ} (ht : t % 4 = 2) (N : ℕ) :
    Set.Infinite {r : ℕ | r.Prime ∧ N < r ∧ r % 8 = 3 ∧
      ∃ L : List QVec, QWalk t L ∧ L.length = r} := by
  apply Set.infinite_of_not_bddAbove
  refine not_bddAbove_iff.mpr fun M => ?_
  obtain ⟨r, hr, hlt, h8, hw⟩ := rational_prime_lengths ht (max N M)
  exact ⟨r, ⟨hr, (le_max_left _ _).trans_lt hlt, h8, hw⟩, (le_max_right _ _).trans_lt hlt⟩

/-- The minimum ranges over all rational odd planar walks, with repetitions allowed. -/
theorem rational_existence {t : ℕ} (ht : t % 4 = 2) : ∃ k : ℕ, QMinimum t k := by
  classical
  obtain ⟨r, _, _, _, hr⟩ := rational_prime_lengths ht 0
  have hex : ∃ k : ℕ, ∃ L : List QVec, QWalk t L ∧ L.length = k := ⟨r, hr⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun L hL => Nat.find_min' hex ⟨L, hL, rfl⟩⟩

/-- In the set `T` the rational minimum exists and is at least seven. -/
theorem rational_existence_inT {t : ℕ} (ht : InT t) : ∃ k : ℕ, QMinimum t k ∧ 7 ≤ k := by
  obtain ⟨k, hk⟩ := rational_existence ht.1
  obtain ⟨L, hL, hlen⟩ := hk.1
  exact ⟨k, hk, (rational_seven_le ht hL).trans_eq hlen⟩

end PlanarCycles
