import PlanarCycles.Criterion
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorial.Basic

/-!
# An arithmetic obstruction to a normal of square class three

The definition InT and the lemmas from cube_inverse to even_at_inert
are from Jonathan Radeck's rational-pentagons, TriangleObstruction.lean
(8f41c635137b7f8339780b5175a85ea4de44fc74). See NOTICE and LICENSE.
This excerpt uses different imports and a separate namespace.
The integer reflection and all results below the excerpt are new here.
-/

namespace PlanarCycles

/-- The arithmetic set T of Brouwer, Joe and Noble. An odd valuation
detects exactly the primes dividing the squarefree part. -/
def InT (t : ℕ) : Prop :=
  t % 4 = 2 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p % 3 = 2 ∧ Odd (padicValNat p t)

theorem cube_inverse {p : ℕ} [Fact p.Prime] (h : p % 3 = 2) (x : ZMod p) :
    (x ^ 3) ^ (2 * (p / 3) + 1) = x := by
  rw [← pow_mul, show 3 * (2 * (p / 3) + 1) = p + (p - 1) by omega,
    pow_add, ZMod.pow_card]
  by_cases hx : x = 0
  · simp [hx]
  rw [ZMod.pow_card_sub_one_eq_one hx, mul_one]

theorem residue_obstruction {p : ℕ} [Fact p.Prime] (h : p % 3 = 2)
    {x y : ZMod p} (hz : x ^ 2 + x * y + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have e : x ^ 3 = y ^ 3 := by linear_combination (x - y) * hz
  have e' : x = y := by rw [← cube_inverse h x, e, cube_inverse h]
  subst y
  have h₃ : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h'
    have := Nat.le_of_dvd (by decide : 0 < 3) h'
    interval_cases p <;> omega
  have h₀ : 3 * x ^ 2 = 0 := by linear_combination hz
  have hx := sq_eq_zero_iff.mp ((mul_eq_zero.mp h₀).resolve_left h₃)
  exact ⟨hx,hx⟩

theorem primitive_norm {p : ℕ} [hp : Fact p.Prime] (h : p % 3 = 2)
    {a b : ℤ} (hc : IsCoprime a b) :
    ¬ (p : ℤ) ∣ a ^ 2 + a * b + b ^ 2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  intro hx
  obtain ⟨ha,hb⟩ := residue_obstruction h hx
  obtain ⟨u,v,huv⟩ := hc
  have eq : (u : ZMod p) * a + v * b = 1 := by
    simpa using congrArg (Int.cast : ℤ → ZMod p) huv
  simp [ha,hb] at eq

/-- Every nonzero rational Eisenstein norm is a rational square times
an integer prime to p. -/
theorem square_times_unit {p : ℕ} [Fact p.Prime] (h : p % 3 = 2)
    {x y : ℚ} (hxy : x ^ 2 + x * y + y ^ 2 ≠ 0) :
    ∃ (z : ℚ) (u : ℤ), z ≠ 0 ∧ ¬ (p : ℤ) ∣ u ∧
      x ^ 2 + x * y + y ^ 2 = z ^ 2 * u := by
  by_cases hy : y = 0
  · subst y
    refine ⟨x,1,?_,(Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_dvd_one,by simp⟩
    exact fun hx => hxy (by simp [hx])
  let r := x / y
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  refine ⟨y / r.den, _, div_ne_zero hy hd, primitive_norm h r.isCoprime_num_den, ?_⟩
  have e : x = (y / r.den) * r.num := by
    calc
      x = y * r := by dsimp [r]; field_simp
      _ = _ := by
        conv_lhs => rw [← r.num_div_den]
        ring
  push_cast
  rw [e]
  field_simp

theorem even_at_inert {t p : ℕ} [hp : Fact p.Prime] (ht : 0 < t)
    (ho : Odd p) (h : p % 3 = 2) {x y : ℚ}
    (e : (t : ℚ) = 2 * (x ^ 2 + x * y + y ^ 2)) : Even (padicValNat p t) := by
  have hxy : x ^ 2 + x * y + y ^ 2 ≠ 0 := by
    have ht' : 0 < (t : ℚ) := by positivity
    linarith
  obtain ⟨z,u,hz,hu,hzu⟩ := square_times_unit h hxy
  rw [hzu] at e
  have hu' : (u : ℚ) ≠ 0 := by
    exact_mod_cast (show u ≠ 0 from fun e => hu (e ▸ dvd_zero _))
  have hp2 : ¬ p ∣ 2 := by
    intro h'
    have he := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h'
    rw [he] at ho
    exact absurd ho (by decide)
  have hval : padicValRat p 2 = 0 := by
    simpa using (padicValRat.of_nat (p := p) (n := 2)).trans (by rw [padicValNat.eq_zero_of_not_dvd hp2]; rfl)
  rw [← Int.even_coe_nat, ← padicValRat.of_nat, e]
  rw [padicValRat.mul (by decide : (2 : ℚ) ≠ 0) (mul_ne_zero (pow_ne_zero 2 hz) hu'),
    padicValRat.mul (pow_ne_zero 2 hz) hu', padicValRat.pow, hval,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hu]
  simp

/-! ## Integer reflection into the plane x + y + z = 0 -/

theorem no_eisenstein {t : ℕ} (ht : InT t) {x y : ℚ}
    (h : (t : ℚ) = 2 * (x ^ 2 + x * y + y ^ 2)) : False := by
  obtain ⟨ht4, p, hp, ho, hp3, hval⟩ := ht
  let : Fact p.Prime := ⟨hp⟩
  have he := even_at_inert (by omega : 0 < t) ho hp3 h
  rw [Nat.even_iff] at he
  rw [Nat.odd_iff] at hval
  omega

/-- Multiply the reflection by the denominator b to stay integral. -/
theorem reflect_identity (n a : Vec) (l : ℤ)
    (hn : sq n = 3 * l ^ 2) (ha : dot n a = 0) :
    ∃ x y : ℤ, (n.x + n.y + n.z - 3 * l) ^ 2 * sq a =
      2 * (x ^ 2 + x * y + y ^ 2) := by
  let b := n.x + n.y + n.z - 3 * l
  let s := a.x + a.y + a.z
  let x := b * a.x - s * (n.x - l)
  let y := b * a.y - s * (n.y - l)
  let z := b * a.z - s * (n.z - l)
  have he : x + y + z = 0 := by
    dsimp [x, y, z, b, s]
    ring
  have hsq : x ^ 2 + y ^ 2 + z ^ 2 = b ^ 2 * sq a := by
    simp only [x, y, z, b, s, sq, dot] at hn ha ⊢
    linear_combination
      (a.x + a.y + a.z)^2 * hn -
      2 * (n.x + n.y + n.z - 3*l) * (a.x + a.y + a.z) * ha
  refine ⟨x, y, ?_⟩
  change b ^ 2 * sq a = _
  linear_combination -hsq + (z - x - y) * he

theorem normal_obstruction_aux {t : ℕ} (ht : InT t) {n a : Vec} {l : ℤ}
    (hn : sq n = 3 * l ^ 2) (ha : sq a = t) (hperp : dot n a = 0)
    (hb : n.x + n.y + n.z - 3 * l ≠ 0) : False := by
  let b := n.x + n.y + n.z - 3 * l
  obtain ⟨x, y, he⟩ := reflect_identity n a l hn hperp
  rw [ha] at he
  have he' : (b : ℚ) ^ 2 * t = 2 * ((x : ℚ) ^ 2 + x * y + (y : ℚ) ^ 2) := by
    exact_mod_cast he
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  apply no_eisenstein ht (x := (x : ℚ) / b) (y := (y : ℚ) / b)
  field_simp
  linear_combination he'

/-- The nonzero normal may be replaced by its negative square-root parameter. -/
theorem normal_obstruction {t : ℕ} (ht : InT t) {n a : Vec} {l : ℤ}
    (hl : l ≠ 0) (hn : sq n = 3 * l ^ 2) (ha : sq a = t) (hperp : dot n a = 0) :
    False := by
  by_cases hb : n.x + n.y + n.z - 3 * l = 0
  · exact normal_obstruction_aux ht (l := -l) (by rw [hn, neg_sq]) ha hperp (by omega)
  · exact normal_obstruction_aux ht hn ha hperp hb

/-- Scalar products ±t/2 correspond to an equilateral triangle after
possibly reversing a step. Both signs are excluded in T. -/
theorem no_triangle_pair {m : ℕ} (ht : InT (2 * m)) {a b : Vec}
    (ha : sq a = ((2 * m : ℕ) : ℤ)) (hb : sq b = ((2 * m : ℕ) : ℤ))
    (hd : dot a b = (m : ℤ) ∨ dot a b = -(m : ℤ)) : False := by
  have hm := ht.1
  apply normal_obstruction ht (n := cross a b) (l := m) (by omega) _ ha (cross_left a b)
  rw [cross_sq, ha, hb]
  push_cast
  rcases hd with h|h <;> rw [h] <;> ring

/-!
# Nonexistence for twice a prime in T

A prime must divide one of the three scalar products. Parity and the
Cauchy bound then force that scalar product to be half the norm squared
up to sign. The last part proves unboundedness by an elementary argument.
-/

theorem half_of_dvd {m : ℕ} (hm : m.Prime) {a b : Vec}
    (ha : sq a = ((2 * m : ℕ) : ℤ)) (hb : sq b = ((2 * m : ℕ) : ℤ))
    (ho : dot a b % 2 = 1) (hd : (m : ℤ) ∣ dot a b) :
    dot a b = (m : ℤ) ∨ dot a b = -(m : ℤ) := by
  have hc : 0 ≤ sq (cross a b) :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  rw [cross_sq, ha, hb] at hc
  push_cast at hc
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm.pos
  have hlo : -(2 * (m : ℤ)) ≤ dot a b := by
    by_contra! h
    nlinarith only [h, hc, hm']
  have hhi : dot a b ≤ 2 * (m : ℤ) := by
    by_contra! h
    nlinarith only [h, hc, hm']
  obtain ⟨u, hu⟩ := hd
  have hl : -2 < u := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hm'.le
    omega
  have hr : u < 2 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hm'.le
    omega
  rcases (by omega : u = -1 ∨ u = 0 ∨ u = 1) with rfl|rfl|rfl <;> omega

theorem gram_prime_dvd {m : ℕ} (hm : m.Prime) {a b c : Vec}
    (h : Triple (2 * m) a b c) :
    (m : ℤ) ∣ dot a b ∨ (m : ℤ) ∣ dot b c ∨ (m : ℤ) ∣ dot c a := by
  have hg := triple_gram h
  push_cast at hg
  have he : (m : ℤ) ∣ dot a b * (dot b c * dot c a) :=
    ⟨dot a b ^ 2 + dot b c ^ 2 + dot c a ^ 2 - 4 * (m : ℤ)^2, by linarith only [hg]⟩
  have hp := Nat.prime_iff_prime_int.mp hm
  exact (hp.dvd_or_dvd he).imp_right (fun hs => hp.dvd_or_dvd hs)

theorem no_walk_twice_prime {m : ℕ} (hm : m.Prime) (ht : InT (2 * m)) :
    ¬ ExistsWalk (2 * m) := by
  intro hw
  obtain ⟨a, b, c, h⟩ := (criterion ht.1).mp hw
  rcases gram_prime_dvd hm h with hd|hd|hd
  · exact no_triangle_pair ht h.na h.nb (half_of_dvd hm h.na h.nb
      (show dot a b % 2 = 1 from (par_dot h.pa h.pb).trans (by decide : _ ≡ 1 [ZMOD 2])) hd)
  · exact no_triangle_pair ht h.nb h.nc (half_of_dvd hm h.nb h.nc
      (show dot b c % 2 = 1 from (par_dot h.pb h.pc).trans (by decide : _ ≡ 1 [ZMOD 2])) hd)
  · exact no_triangle_pair ht h.nc h.na (half_of_dvd hm h.nc h.na
      (show dot c a % 2 = 1 from (par_dot h.pc h.pa).trans (by decide : _ ≡ 1 [ZMOD 2])) hd)

theorem factor_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p, hp, hp₁⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    by_cases he : p % 3 = 2
    · exact ⟨p, hp, he, hp₁⟩
    obtain ⟨k, hk⟩ := hp₁
    have hk₁ : k % 3 = 2 := by
      rw [hk, Nat.mul_mod] at hn
      rcases (by omega : p % 3 = 0 ∨ p % 3 = 1) with h|h <;> rw [h] at hn <;> omega
    have hk₂ : k < n := by nlinarith [hp.two_le, show k > 0 by omega]
    obtain ⟨q, hq, hq₁, hq₂⟩ := ih k hk₂ hk₁
    exact ⟨q, hq, hq₁, by rw [hk]; exact dvd_mul_of_dvd_right hq₂ p⟩

theorem large_inert_prime (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ N + 2 < p := by
  have hf := Nat.factorial_pos (N + 2)
  obtain ⟨p, hp, h₁, h₂⟩ := factor_two_mod_three (3 * (N + 2).factorial - 1) (by omega)
  refine ⟨p, hp, h₁, ?_⟩
  by_contra! h
  have hd := Nat.dvd_factorial hp.pos h
  have hone := Nat.dvd_sub (dvd_mul_of_dvd_right hd 3) h₂
  rw [Nat.sub_sub_self (by omega)] at hone
  exact hp.not_dvd_one hone

theorem twice_inert_inT {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : p % 3 = 2) :
    InT (2 * p) := by
  have hp2 : ¬ p ∣ 2 := fun hd =>
    absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd ▸ ho : Odd 2) (by decide)
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨by have := Nat.odd_iff.mp ho; omega, p, hp, ho, h, ?_⟩
  rw [padicValNat.mul (by decide) hp.ne_zero, padicValNat.eq_zero_of_not_dvd hp2,
    padicValNat.self hp.one_lt]
  decide

/-- In particular the exceptional t are unbounded, hence infinite. -/
theorem unbounded_nonexistence (N : ℕ) :
    ∃ m : ℕ, N < 2 * m ∧ m.Prime ∧ InT (2 * m) ∧ ¬ ExistsWalk (2 * m) := by
  obtain ⟨m, hm, h3, hn⟩ := large_inert_prime N
  have ht := twice_inert_inT hm (hm.odd_of_ne_two (by omega)) h3
  exact ⟨m, by omega, hm, ht, no_walk_twice_prime hm ht⟩

end PlanarCycles
