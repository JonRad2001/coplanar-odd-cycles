import PlanarCycles.Rational
import PlanarCycles.PrimeThreshold
import PlanarCycles.TheoremC

/-!
# The minimum at twice a prime, in the notation of Section 7

We compare the three least primes with each finite bound. This also handles
an empty residue class, whose minimum in `WithTop ℕ` is infinity.
-/

namespace PlanarCycles

/-- Clear the homogeneous denominator by Bézout's identity. Only the denominator
has to be nonzero modulo q. The root may be zero, in particular when q = p. -/
theorem negsquare_iff_integer_root {q : ℕ} (hq : q.Prime) (p : ℕ) :
    NegSquare q (2*p) ↔ ∃ z : ℤ, (q : ℤ) ∣ z^2 + 2*(p : ℤ) :=
  have hprime := Nat.prime_iff_prime_int.mp hq
  ⟨fun ⟨x, y, hy, d, hxy⟩ =>
    let ⟨u, v, huv⟩ := hprime.coprime_iff_not_dvd.mpr hy
    have hd : x^2 + 2*(p : ℤ)*y^2 = (q : ℤ)*d := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hxy
    ⟨x*v, d*v^2 + 2*(p : ℤ)*u*(1 + v*y), by
      linear_combination v^2 * hd - 2*(p : ℤ)*(1 + v*y) * huv⟩,
    fun ⟨z, hz⟩ => ⟨z, 1, hprime.not_dvd_one, by simpa using hz⟩⟩

noncomputable section
open scoped Classical

/-- The least prime in residue class i modulo eight at which -2p is a square,
including zero. The classes 3, 5 and 7 already force q to be odd. -/
def a (p i : ℕ) : WithTop ℕ :=
  if h : ∃ q : ℕ, q.Prime ∧ q % 8 = i ∧ ∃ x : ℤ, (q : ℤ) ∣ x^2 + 2*(p : ℤ) then
    ↑(Nat.find h)
  else ⊤

theorem a_eq_top_iff (p i : ℕ) :
    a p i = ⊤ ↔ ¬ ∃ q : ℕ, q.Prime ∧ q % 8 = i ∧ ∃ x : ℤ, (q : ℤ) ∣ x^2 + 2*(p : ℤ) :=
  ⟨fun he h =>
    have e : a p i = (Nat.find h : WithTop ℕ) := dif_pos h
    WithTop.coe_ne_top (e.symm.trans he), fun h => dif_neg h⟩

/-- At every finite bound the least-prime definition agrees with the threshold test. -/
theorem a_le_iff (p i n : ℕ) : a p i ≤ (n : WithTop ℕ) ↔ EligibleBelow p i n := by
  unfold a
  split
  next h =>
    exact ⟨fun he =>
      let ⟨hq, hi, hx⟩ := Nat.find_spec h
      ⟨_, hq, hi, (negsquare_iff_integer_root hq p).mpr hx, WithTop.coe_le_coe.mp he⟩,
      fun ⟨q, hq, hi, hx, hn⟩ => WithTop.coe_le_coe.mpr <|
        (Nat.find_min' h (m := q) ⟨hq, hi, (negsquare_iff_integer_root hq p).mp hx⟩).trans hn⟩
  next h =>
    exact ⟨fun he => (WithTop.not_top_le_coe n he).elim, fun ⟨q, hq, hi, hx, _⟩ =>
      (h ⟨q, hq, hi, (negsquare_iff_integer_root hq p).mp hx⟩).elim⟩

end

theorem prime_formula_le_iff (p n : ℕ) :
    min (a p 3) (max (a p 5) (a p 7)) ≤ (n : WithTop ℕ) ↔ PrimeThreshold p n := by
  simp only [min_le_iff, max_le_iff, a_le_iff, PrimeThreshold]

/-- Finite upper bounds determine the value, even if an individual aᵢ is infinite. -/
theorem prime_formula_eq_iff {p k : ℕ} :
    (k : WithTop ℕ) = min (a p 3) (max (a p 5) (a p 7)) ↔
      ∀ n : ℕ, k ≤ n ↔ PrimeThreshold p n :=
  ⟨fun h n => by
    rw [← prime_formula_le_iff, ← h]
    exact (WithTop.coe_le_coe (a := n) (b := k)).symm,
    fun h => le_antisymm
      (WithTop.forall_le_coe_iff_le.mp fun n hn =>
        WithTop.coe_le_coe.mpr ((h n).mpr ((prime_formula_le_iff p n).mp hn)))
      ((prime_formula_le_iff p k).mpr ((h k).mp le_rfl))⟩

/-- Pass from the threshold theorem to the literal min-max formula of Section 7. -/
theorem prime_formula_of_threshold {p : ℕ}
    (h : ∃ k : ℕ, QMinimum (2*p) k ∧ k.Prime ∧ k % 8 ≠ 1 ∧
      ∀ n : ℕ, k ≤ n ↔ PrimeThreshold p n) :
    ∃ k : ℕ, QMinimum (2*p) k ∧ k.Prime ∧ k % 8 ≠ 1 ∧
      (k : WithTop ℕ) = min (a p 3) (max (a p 5) (a p 7)) :=
  let ⟨k, hm, hk, hr, ht⟩ := h
  ⟨k, hm, hk, hr, prime_formula_eq_iff.mpr ht⟩

/-- Theorem C. For every odd prime p the rational minimum at 2p is finite,
is prime, is not 1 modulo eight and is given by the indicated min-max formula. -/
theorem theorem_C_formula {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ k : ℕ, QMinimum (2*p) k ∧ k.Prime ∧ k % 8 ≠ 1 ∧
      (k : WithTop ℕ) = min (a p 3) (max (a p 5) (a p 7)) :=
  prime_formula_of_threshold (theorem_C hp ho)

end PlanarCycles
