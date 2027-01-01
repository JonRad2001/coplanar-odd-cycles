import PlanarCycles.Rational
import PlanarCycles.ThreeSquares

/-!
# Eligible primes and the lower bound for rational walks

The squarefree part of the squared norm of a plane normal is 3 modulo 8.
A product in this class either has a factor in class 3 or needs factors
in both classes 5 and 7. A prime in class 3 always exists by Dirichlet's theorem
and quadratic reciprocity. Neither argument requires primality of
the odd parameter `p`.
-/

open scoped NumberTheorySymbols

namespace PlanarCycles

/-- An eligible prime in class `i` modulo 8 has appeared by height `k`.
The square in the eligibility condition is allowed to be zero. -/
def EligibleBelow (p i k : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q % 8 = i ∧ NegSquare q (2 * p) ∧ q ≤ k

/-- The sublevel condition for the minimum of the two candidates.
An empty class never contributes a witness at finite height. -/
def PrimeThreshold (p k : ℕ) : Prop :=
  EligibleBelow p 3 k ∨ (EligibleBelow p 5 k ∧ EligibleBelow p 7 k)

theorem EligibleBelow.mono {p i k n : ℕ} (h : EligibleBelow p i k) (hle : k ≤ n) :
    EligibleBelow p i n :=
  let ⟨q, hq, hi, he, hk⟩ := h
  ⟨q, hq, hi, he, hk.trans hle⟩

theorem PrimeThreshold.mono {p k n : ℕ} (h : PrimeThreshold p k) (hle : k ≤ n) :
    PrimeThreshold p n :=
  h.imp (fun h3 => h3.mono hle) (fun h57 => ⟨h57.1.mono hle, h57.2.mono hle⟩)

/-! ## The residue classes of the prime factors -/

theorem pair_closed {u a b : ℕ} (hu : u * u ≡ 1 [MOD 8])
    (ha : a ≡ 1 [MOD 8] ∨ a ≡ u [MOD 8]) (hb : b ≡ 1 [MOD 8] ∨ b ≡ u [MOD 8]) :
    a * b ≡ 1 [MOD 8] ∨ a * b ≡ u [MOD 8] :=
  match ha, hb with
  | .inl x, .inl y => .inl (x.mul y)
  | .inl x, .inr y => .inr ((x.mul y).trans (congrArg (· % 8) (one_mul u)))
  | .inr x, .inl y => .inr ((x.mul y).trans (congrArg (· % 8) (mul_one u)))
  | .inr x, .inr y => .inl ((x.mul y).trans hu)

/-- A squarefree product in class 3 cannot be built entirely from the
two classes 1 and `u` if these are closed under multiplication and omit 3. -/
theorem outside_pair {d u : ℕ} (hs : Squarefree d) (hd : d % 8 = 3)
    (hu : u * u ≡ 1 [MOD 8]) (hu3 : 3 ≠ u % 8) :
    ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ q % 8 ≠ 1 ∧ q % 8 ≠ u % 8 :=
  Classical.byContradiction fun h =>
    let P := fun a : ℕ => a ≡ 1 [MOD 8] ∨ a ≡ u [MOD 8]
    have base (q : ℕ) (hq : q ∈ d.primeFactors) : P q :=
      let ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
      if h1 : q % 8 = 1 then .inl h1
      else .inr (Classical.byContradiction fun hne => h ⟨q, hp, hdiv, h1, hne⟩)
    have hprod : P (∏ q ∈ d.primeFactors, q) :=
      Finset.prod_induction (fun q => q) P (fun _ _ => pair_closed hu) (.inl rfl) base
    have hc : P d := (Nat.prod_primeFactors_of_squarefree hs) ▸ hprod
    hc.elim (fun h1 => (by decide : (3 : ℕ) ≠ 1) (hd.symm.trans h1)) (fun h2 => hu3 (hd.symm.trans h2))

/-- The factors outside each of the two closed pairs supply the two tests. -/
theorem primeThreshold_of_factors {p d k : ℕ} (hs : Squarefree d) (hd : d % 8 = 3)
    (h : ∀ q : ℕ, q.Prime → q ∣ d → NegSquare q (2 * p) ∧ q ≤ k) :
    PrimeThreshold p k :=
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  have pick (i u : ℕ) (hu : u * u ≡ 1 [MOD 8]) (hu3 : 3 ≠ u % 8)
      (cases : ∀ q : ℕ, q % 2 = 1 → q % 8 ≠ 1 → q % 8 ≠ u % 8 → q % 8 = 3 ∨ q % 8 = i) :
      EligibleBelow p 3 k ∨ EligibleBelow p i k :=
    let ⟨q, hq, hqd, h1, hne⟩ := outside_pair hs hd hu hu3
    let ⟨he, hle⟩ := h q hq hqd
    (cases q (Nat.odd_iff.mp (hodd.of_dvd_nat hqd)) h1 hne).imp
      (fun h3 => ⟨q, hq, h3, he, hle⟩) (fun hi => ⟨q, hq, hi, he, hle⟩)
  have h5 := pick 5 7 rfl (by decide) (fun _ _ _ _ => by omega)
  have h7 := pick 7 5 rfl (by decide) (fun _ _ _ _ => by omega)
  h5.elim Or.inl fun he5 => h7.imp_right fun he7 => ⟨he5, he7⟩

/-- Clear denominators without changing the length. The resulting odd
scale allows the normal argument also when the squarefree part is 3. -/
theorem qwalk_primeThreshold {p : ℕ} (ho : Odd p) {L : List QVec} (h : QWalk (2 * p) L) :
    PrimeThreshold p L.length :=
  let ⟨c, hc, M, hm, hlen⟩ := clear_walk h
  have he : c ^ 2 * (2 * p) = 2 * (c ^ 2 * p) := Nat.mul_left_comm _ _ _
  have hodd := Nat.odd_iff.mp ((hc.pow (n := 2)).mul ho)
  have ht : c ^ 2 * (2 * p) % 4 = 2 := by omega
  have ht0 : 0 < c ^ 2 * (2 * p) := by omega
  let ⟨a, ha, b, hb, _, _, habc⟩ := representatives ht hm
  have hpos := sq_pos_minor habc.ab
  let ⟨d, _, hn, hs, hd, _⟩ := square_class hpos (norm_mod_eight ht habc)
  let ⟨_, hnz, hperp⟩ := hm.plane
  have hM : ∀ v ∈ M, dot (cross a b) v = 0 :=
    fun v hv => det_plane hnz (hperp a ha) (hperp b hb) (hperp v hv)
  primeThreshold_of_factors hs hd fun q hq hqd =>
    ⟨normal_residue hq hqd hs hn hpos hc.pos (hm.norm a ha) (hM a ha),
      (normal_prime_bound hq hqd (Nat.squarefree_iff_prime_squarefree.mp hs q hq)
        ht0 hn hpos hm ha hM).trans_eq hlen⟩

/-! ## A finite threshold -/

/-- Use the reduced residue classes `-1` modulo `p` and `3` modulo 8. -/
theorem threshold_progression {p : ℕ} (ho : Odd p) (N : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N < q ∧ q % 8 = 3 ∧ (q : ℤ) ≡ -1 [ZMOD (p : ℤ)] :=
  have hc : p.Coprime 8 := (Nat.coprime_two_right.mpr ho).pow_right 3
  have h1 := (Nat.coprime_self_sub_left ho.pos).mpr (Nat.coprime_one_left p)
  let ⟨k, hk, hk8⟩ := Nat.chineseRemainder hc (p - 1) 3
  have hcop : k.Coprime (p * 8) :=
    Nat.coprime_mul_iff_right.mpr ⟨hk.gcd_eq.trans h1, hk8.gcd_eq.trans (by decide)⟩
  let ⟨q, hN, hq, he⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (Nat.mul_ne_zero ho.pos.ne' (by decide)) hcop
  have hqp : q ≡ p - 1 [MOD p] := (he.of_dvd (dvd_mul_right _ _)).trans hk
  have hp := ho.pos
  have hneg : ((p - 1 : ℕ) : ℤ) ≡ -1 [ZMOD (p : ℤ)] :=
    Int.modEq_of_dvd ⟨-1, by omega⟩
  ⟨q, hq, hN, (he.of_dvd (dvd_mul_left _ _)).trans hk8,
    (Int.natCast_modEq_iff.mpr hqp).trans hneg⟩

/-- The reciprocity sign cancels the value of the symbol at minus one. -/
theorem threshold_symbol {p q : ℕ} (ho : Odd p) (hq : q % 8 = 3)
    (he : (q : ℤ) ≡ -1 [ZMOD (p : ℤ)]) : J(p | q) = 1 :=
  have hj : J(q | p) = ZMod.χ₄ p :=
    (jacobiSym.mod_left' he.eq).trans (jacobiSym.at_neg_one ho)
  match Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with
  | .inl h1 =>
    (jacobiSym.quadratic_reciprocity_one_mod_four h1 (Nat.odd_iff.mpr (by omega))).trans
      (hj.trans (ZMod.χ₄_nat_one_mod_four h1))
  | .inr h3 =>
    (jacobiSym.quadratic_reciprocity_three_mod_four h3 (by omega)).trans
      ((congrArg Neg.neg (hj.trans (ZMod.χ₄_nat_three_mod_four h3))).trans (neg_neg _))

/-- Eligible primes in class 3 exist above every bound. -/
theorem eligible_three_above {p : ℕ} (ho : Odd p) (N : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q % 8 = 3 ∧ NegSquare q (2 * p) ∧ N < q :=
  let ⟨q, hq, hN, h8, he⟩ := threshold_progression ho N
  have hj : J(-2 * p | q) = 1 :=
    (jacobiSym.mul_left (-2) p q).trans
      (by rw [ThreeSquares.jacobi_neg_two h8, threshold_symbol ho h8 he, one_mul])
  let ⟨x, hx⟩ := ThreeSquares.modular_root hq hj
  have hd : (q : ℤ) ∣ x ^ 2 + ((2 * p : ℕ) : ℤ) * 1 ^ 2 := by
    simpa only [Int.natCast_mul, Nat.cast_ofNat, one_pow, mul_one, neg_mul,
      sub_neg_eq_add] using hx
  ⟨q, hq, h8, ⟨x, 1, (Nat.prime_iff_prime_int.mp hq).not_dvd_one, hd⟩, hN⟩

theorem primeThreshold_exists {p : ℕ} (ho : Odd p) : ∃ k : ℕ, PrimeThreshold p k :=
  let ⟨q, hq, h8, he, _⟩ := eligible_three_above ho 0
  ⟨q, .inl ⟨q, hq, h8, he, le_rfl⟩⟩

end PlanarCycles
