import PlanarCycles.CompositeExample

/-!
# A lower bound from the first eligible prime above seven

When the cross-product test at 5 rules out the normal parameter 35,
every rational walk must have an eligible prime strictly above seven
and at most its length. Applying this to squared step length 10 * P
separates the geometric bound from the choice of P.
-/

namespace PlanarCycles

/-- The short-list classification only needs a bound on prime divisors.
If all of them are at most seven, the same normal data hold on the first
seven steps. No closure property of this prefix is needed. -/
theorem NormalData.eq_thirtyFive_of_small_factors {M : List Vec} {n : Vec} {d l : ℕ}
    (hn : NormalData M n d l) (hsmall : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ 7) :
    d = 35 := by
  have ht : NormalData (M.take 7) n d l := by
    refine ⟨hn.positive, hn.norm, fun v hv => hn.perp v (List.mem_of_mem_take hv),
      hn.squarefree, hn.residue, hn.large, ?_⟩
    intro q hq hqd
    rw [List.length_take]
    exact le_min (hsmall q hq hqd) (hn.factor q hq hqd)
  exact ht.eq_thirtyFive_of_short ((List.length_take_le 7 M).trans_lt (by decide))

/-- A failed cross-product test for the normal parameter 35 forces
an eligible prime above seven. The squared step length may have square
factors, and the argument applies throughout the class `InT` whenever
the stated local obstruction holds. -/
theorem qwalk_large_prime_of_cross_obstruction {t E : ℕ} (ht : InT t)
    (he : 35 * t = 5 ^ 2 * E) (h5 : ¬ NegSquare 5 E)
    {L : List QVec} (h : QWalk t L) :
    ∃ q : ℕ, q.Prime ∧ 7 < q ∧ q ≤ L.length ∧ NegSquare q t := by
  obtain ⟨c, hc, M, hm, hlen⟩ := clear_walk h
  have ht' := ht.scale_odd hc
  obtain ⟨n, d, l, hn⟩ := walk_normal ht' hm
  obtain ⟨v, hv, _⟩ := representatives ht'.1 hm
  by_contra hnone
  have hd : d = 35 := by
    apply hn.eq_thirtyFive_of_small_factors
    intro q hq hqd
    exact le_of_not_gt fun hq7 => hnone ⟨q, hq, hq7, (hn.factor q hq hqd).trans_eq hlen,
      normal_residue hq hqd hn.squarefree hn.norm hn.positive hc.pos (hm.norm v hv) (hn.perp v hv)⟩
  subst d
  exact h5 (normal_cross_residue (by decide) (by decide) hn.squarefree hn.norm hn.positive
    hc.pos (hm.norm v hv) (hn.perp v hv) he)

/-- In the progression 37 modulo 210, the prime 5 divides 10 * P
exactly once and the cross-product test would require 2 to be a square
modulo 5. Excluding eligible primes in (7, B] therefore excludes all
rational walks of length at most B. Primality of P is not required. -/
theorem composite_bound {P B : ℕ} (hP : P % 210 = 37)
    (hexcl : ∀ q : ℕ, q.Prime → 7 < q → q ≤ B → ¬ NegSquare q (10 * P))
    {L : List QVec} (h : QWalk (10 * P) L) : B < L.length := by
  have ht : InT (10 * P) := by
    rw [show 10 * P = 5 * (2 * P) by omega]
    exact inert_once (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have he : 35 * (10 * P) = 5 ^ 2 * (14 * P) := by omega
  have h5 : ¬ NegSquare 5 (14 * P) :=
    not_negSquare_of_two (by decide) (by omega) (by decide)
  obtain ⟨q, hq, hq7, hlen, hs⟩ := qwalk_large_prime_of_cross_obstruction ht he h5 h
  exact lt_of_not_ge fun hle => hexcl q hq hq7 (hlen.trans hle) hs

end PlanarCycles
