import PlanarCycles.Prime
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Squarefree

/-!
# Reduction at a prime occurring just once in a binary form

The denominator z need not be prime to p. We first remove common factors
of p by descent. All subsequent computations use integers.
-/

namespace PlanarCycles

theorem conic_reduce {p d : ℕ} (hp : p.Prime) (hd : p ∣ d) (hd₂ : ¬ p * p ∣ d)
    {B : ℤ} (z : ℕ) (hz : 0 < z) {x y : ℤ}
    (h : x ^ 2 + (d : ℤ) * y ^ 2 = B * (z : ℤ) ^ 2) :
    ∃ u v k : ℤ, ¬ (p : ℤ) ∣ v ∧ x = k * u ∧ (z : ℤ) = k * v ∧
      (p : ℤ) ∣ u ^ 2 - B * v ^ 2 := by
  have pp := Nat.prime_iff_prime_int.mp hp
  induction z using Nat.strong_induction_on generalizing x y with
  | h z ih =>
    by_cases hz₁ : p ∣ z
    · obtain ⟨w, hw⟩ := hz₁
      have hw₁ : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ hz : 0 < p * w)
      have hw₂ : w < z := by nlinarith [hp.two_le]
      obtain ⟨D, hD⟩ := Int.natCast_dvd_natCast.mpr hd
      have hD₁ : ¬ (p : ℤ) ∣ D := by
        rintro ⟨u, hu⟩
        apply hd₂
        apply Int.natCast_dvd_natCast.mp
        exact ⟨u, by rw [hD, hu, Int.natCast_mul, mul_assoc]⟩
      rw [hD, hw, Int.natCast_mul] at h
      have hx : (p : ℤ) ∣ x ^ 2 :=
        ⟨B * p * (w : ℤ)^2 - D * y^2, by linear_combination h⟩
      obtain ⟨x', hx'⟩ := pp.dvd_of_dvd_pow hx
      rw [hx'] at h
      have hDy : (p : ℤ) ∣ D * y ^ 2 :=
        ⟨B * (w : ℤ)^2 - x'^2, mul_left_cancel₀ pp.ne_zero (by linear_combination h)⟩
      obtain ⟨y', hy'⟩ := pp.dvd_of_dvd_pow ((pp.dvd_or_dvd hDy).resolve_left hD₁)
      rw [hy'] at h
      have he : x' ^ 2 + (d : ℤ) * y' ^ 2 = B * (w : ℤ) ^ 2 := by
        rw [hD]
        apply mul_left_cancel₀ (pow_ne_zero 2 pp.ne_zero)
        linear_combination h
      obtain ⟨u, v, k, hv, hu, hv', he'⟩ := ih w hw₂ hw₁ he
      exact ⟨u, v, p * k, hv, by rw [hx', hu, mul_assoc],
        by rw [hw, Int.natCast_mul, hv', mul_assoc], he'⟩
    · refine ⟨x, z, 1, fun h₁ => hz₁ (Int.natCast_dvd_natCast.mp h₁),
        (one_mul _).symm, (one_mul _).symm, ?_⟩
      obtain ⟨D, hD⟩ := Int.natCast_dvd_natCast.mpr hd
      rw [hD] at h
      exact ⟨-D * y^2, by linear_combination h⟩

/-- After division by t the numerator x vanishes modulo p, with a
denominator that is a unit modulo p. -/
def Vanishes (p t x : ℤ) : Prop :=
  ∃ u v : ℤ, ¬ p ∣ u ∧ u * x = p * t * v

theorem Vanishes.add {p t x y : ℤ} (hp : Prime p)
    (hx : Vanishes p t x) (hy : Vanishes p t y) : Vanishes p t (x + y) := by
  obtain ⟨u, v, hu, he⟩ := hx
  obtain ⟨r, s, hr, hf⟩ := hy
  exact ⟨u*r, r*v + u*s, fun hd => (hp.dvd_or_dvd hd).elim hu hr,
    by linear_combination r * he + u * hf⟩

theorem conic_sign {p d : ℕ} (hp : p.Prime) (hd : p ∣ d) (hd₂ : ¬ p * p ∣ d)
    {z : ℕ} (hz : 0 < z) {x y : ℤ}
    (h : x ^ 2 + (d : ℤ) * y ^ 2 = (z : ℤ) ^ 2) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ Vanishes p z (x - e * z) := by
  obtain ⟨u, v, k, hv, hx, hz', hq⟩ :=
    conic_reduce hp hd hd₂ (B := 1) z hz (h.trans (one_mul _).symm)
  rw [one_mul, sq_sub_sq] at hq
  have he : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (p : ℤ) ∣ u - e * v := by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hq with h₁|h₁
    · exact ⟨-1, Or.inr rfl, by simpa using h₁⟩
    · exact ⟨1, Or.inl rfl, by simpa using h₁⟩
  obtain ⟨e, hs, w, hw⟩ := he
  refine ⟨e, hs, v, w, hv, ?_⟩
  rw [hx, hz']
  linear_combination k * v * hw

theorem sign_sum {p t : ℤ} (hp : Prime p) (L : List Vec) (f : Vec → ℤ)
    (h : ∀ a ∈ L, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ Vanishes p t (f a - e * t)) :
    ∃ s : ℤ, s % 2 = (L.length : ℤ) % 2 ∧ s.natAbs ≤ L.length ∧
      Vanishes p t (total f L - s * t) := by
  induction L with
  | nil => exact ⟨0, rfl, le_rfl, 1, 0, hp.not_dvd_one, by simp [total]⟩
  | cons a L ih =>
    obtain ⟨e, he, hv⟩ := h a List.mem_cons_self
    obtain ⟨s, hs, hle, hv'⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨e+s, by rw [List.length_cons]; omega, by rw [List.length_cons]; omega, ?_⟩
    change Vanishes p t (f a + total f L - (e + s) * t)
    rw [show f a + total f L - (e + s) * t =
      (f a - e * t) + (total f L - s * t) by ring]
    exact Vanishes.add hp hv hv'

theorem prime_le_length {p t : ℕ} (hp : p.Prime) (ht : 0 < t)
    {L : List Vec} (ho : L.length % 2 = 1) (f : Vec → ℤ) (hs : total f L = 0)
    (h : ∀ a ∈ L, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ Vanishes p t (f a - e * t)) :
    p ≤ L.length := by
  have pp := Nat.prime_iff_prime_int.mp hp
  obtain ⟨s, hodd, hle, u, v, hu, he⟩ := sign_sum pp L f h
  rw [hs] at he
  have hdiv : (p : ℤ) ∣ u * s :=
    ⟨-v, mul_left_cancel₀ (Int.natCast_ne_zero_iff_pos.mpr ht) (by linear_combination -he)⟩
  have hd : p ∣ s.natAbs :=
    Int.natAbs_dvd_natAbs.mpr ((pp.dvd_or_dvd hdiv).resolve_left hu)
  exact (Nat.le_of_dvd (by omega : 0 < s.natAbs) hd).trans hle

theorem total_dot (a : Vec) (L : List Vec) :
    total (dot a) L =
      a.x * total Vec.x L + a.y * total Vec.y L + a.z * total Vec.z L := by
  induction L with
  | nil => simp [total]
  | cons v L ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    unfold dot
    ring

/-- Coordinates in the orthogonal basis a, n × a, with a common
denominator. No primitivity or coprimality is required for n. -/
theorem conic_identity {n a v : Vec} {d l : ℕ}
    (hn : sq n = d * (l : ℤ) ^ 2) (ha : dot n a = 0) (hv : dot n v = 0) :
    (sq n * dot a v)^2 + (d : ℤ) * ((l : ℤ) * det n a v)^2 =
      (sq n)^2 * sq a * sq v := by
  rw [mul_pow (l : ℤ), gram_plane ha hv, hn]
  ring

/-- Every prime occurring exactly once in d is at most the length
of any odd closed list contained in this plane. -/
theorem normal_prime_bound {t p d l : ℕ} {n a : Vec} {L : List Vec}
    (hp : p.Prime) (hd : p ∣ d) (hd₂ : ¬ p * p ∣ d)
    (ht : 0 < t) (hn : sq n = d * (l : ℤ) ^ 2) (hn' : 0 < sq n)
    (h : Walk t L) (ha : a ∈ L) (hL : ∀ v ∈ L, dot n v = 0) :
    p ≤ L.length := by
  have hz : 0 < (sq n).toNat * t := Nat.mul_pos (by omega) ht
  apply prime_le_length hp hz h.odd (fun v => sq n * dot a v)
  · have hs : total (dot a) L = 0 := by
      rw [total_dot, h.closed.1, h.closed.2.1, h.closed.2.2]
      simp
    suffices ∀ M : List Vec, total (fun v => sq n * dot a v) M =
        sq n * total (dot a) M by rw [this, hs, mul_zero]
    intro M
    induction M with
    | nil => simp [total]
    | cons v M ih =>
      change sq n * dot a v + total (fun w => sq n * dot a w) M =
        sq n * (dot a v + total (dot a) M)
      rw [ih, mul_add]
  · intro v hv
    apply conic_sign hp hd hd₂ hz (y := (l : ℤ) * det n a v)
    rw [conic_identity hn (hL a ha) (hL v hv), h.norm a ha, h.norm v hv,
      Int.natCast_mul, Int.toNat_of_nonneg hn'.le]
    ring

/-! # The square class of a normal and the sharp uniform lower bound -/

theorem odd_sq_eight {x : ℤ} (h : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  rw [pow_two, Int.mul_emod]
  rcases (by omega : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7) with e|e|e|e <;>
    rw [e] <;> decide

theorem norm_mod_eight {t : ℕ} (ht : t % 4 = 2) {a b c : Vec} (h : Triple t a b c) :
    sq (cross a b) % 8 = 3 := by
  have hd : dot a b % 2 = 1 := (par_dot h.pa h.pb).trans (by decide : _ ≡ 1 [ZMOD 2])
  have ht' : (t : ℤ) * t % 8 = 4 := by
    rw [Int.mul_emod]
    rcases (by omega : (t : ℤ) % 8 = 2 ∨ (t : ℤ) % 8 = 6) with e|e <;> rw [e] <;> decide
  rw [cross_sq, h.na, h.nb, Int.sub_emod, ht', odd_sq_eight hd]
  decide

theorem square_class {n : Vec} (hn : 0 < sq n) (hm : sq n % 8 = 3) :
    ∃ d l : ℕ, sq n = (d : ℤ) * (l : ℤ) ^ 2 ∧ Squarefree d ∧ d % 8 = 3 ∧ 0 < l := by
  obtain ⟨d, l, _, hl, he, hd⟩ :=
    Nat.sq_mul_squarefree_of_pos (by omega : 0 < (sq n).toNat)
  have he' : sq n = (d : ℤ) * (l : ℤ)^2 := by
    rw [← Int.toNat_of_nonneg hn.le, ← he, Int.natCast_mul, Int.natCast_pow, mul_comm]
  have ho : (l : ℤ) % 2 = 1 := by
    by_contra h
    have hl₂ : (2 : ℤ) ∣ l := by omega
    have hn₂ : (2 : ℤ) ∣ sq n := by
      rw [he']
      exact dvd_mul_of_dvd_right (dvd_pow hl₂ (by decide : 2 ≠ 0)) _
    omega
  rw [he', Int.mul_emod, odd_sq_eight ho] at hm
  exact ⟨d, l, he', hd, by omega, hl⟩

/-- A squarefree normal parameter for a particular walk. -/
structure NormalData (L : List Vec) (n : Vec) (d l : ℕ) : Prop where
  positive : 0 < sq n
  norm : sq n = (d : ℤ) * (l : ℤ) ^ 2
  perp : ∀ v ∈ L, dot n v = 0
  squarefree : Squarefree d
  residue : d % 8 = 3
  large : 11 ≤ d
  factor : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ L.length

theorem walk_normal {t : ℕ} (ht : InT t) {L : List Vec} (h : Walk t L) :
    ∃ n d l, NormalData L n d l := by
  obtain ⟨a, ha, b, hb, c, _, habc⟩ := representatives ht.1 h
  have hpos := sq_pos_minor habc.ab
  obtain ⟨d, l, he, hd, hr, hl⟩ := square_class hpos (norm_mod_eight ht.1 habc)
  obtain ⟨m, hm, hmL⟩ := h.plane
  have hL : ∀ v ∈ L, dot (cross a b) v = 0 :=
    fun v hv => det_plane hm (hmL a ha) (hmL b hb) (hmL v hv)
  have hn : d ≠ 3 := by
    intro h3
    rw [h3] at he
    exact normal_obstruction ht (l := l) (by omega) he habc.na (cross_left a b)
  have ht₀ := ht.1
  exact ⟨cross a b, d, l, hpos, he, hL, hd, hr, by omega,
    fun p hp hpd => normal_prime_bound hp hpd
      (Nat.squarefree_iff_prime_squarefree.mp hd p hp) (by omega) he hpos h ha hL⟩

theorem squarefree_divides {d m : ℕ} (hd : Squarefree d) (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ m) : d ∣ m := by
  rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff hm]
  intro p hp
  obtain ⟨hp', hpd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp', h p hp' hpd, hm⟩

theorem NormalData.odd_prime {L : List Vec} {n : Vec} {d l p : ℕ}
    (h : NormalData L n d l) (hp : p.Prime) (hd : p ∣ d) : Odd p := by
  have hr := h.residue
  apply hp.odd_of_ne_two
  rintro rfl
  omega

/-- This covers lengths one, three and five at once. -/
theorem seven_le_length {t : ℕ} (ht : InT t) {L : List Vec} (h : Walk t L) :
    7 ≤ L.length := by
  obtain ⟨n, d, l, hn⟩ := walk_normal ht h
  by_contra! hlt
  have ho := h.odd
  have hdiv : d ∣ 15 := by
    apply squarefree_divides hn.squarefree (by decide)
    intro p hp hpd
    have hp₁ := hn.factor p hp hpd
    have hp₂ := Nat.odd_iff.mp (hn.odd_prime hp hpd)
    have hp₃ := hp.two_le
    rcases (by omega : p = 3 ∨ p = 5) with rfl|rfl <;> decide
  have hu := Nat.le_of_dvd (by decide : 0 < 15) hdiv
  have hl := hn.large
  have hr := hn.residue
  have hd : d = 11 := by omega
  rw [hd] at hdiv
  exact absurd hdiv (by decide)

def seven : List Vec :=
  [⟨0,-3,-9⟩, ⟨-5,8,-1⟩, ⟨-5,8,-1⟩, ⟨-5,8,-1⟩, ⟨5,-7,4⟩, ⟨5,-7,4⟩, ⟨5,-7,4⟩]

theorem ninety_inT : InT 90 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by decide, 5, by decide, by decide, by decide, ?_⟩
  rw [show 90 = 5 * 18 by decide, padicValNat.mul (by decide) (by decide),
    padicValNat.self (by decide), padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 18)]
  decide

theorem seven_walk : Walk 90 seven :=
  ⟨by decide, by decide, ⟨by decide, by decide, by decide⟩,
    ⟨⟨5,3,-1⟩, by decide, by decide⟩⟩

theorem minimum_ninety : Minimum 90 7 :=
  ⟨⟨seven, seven_walk, rfl⟩, fun _ h => seven_le_length ninety_inT h⟩

end PlanarCycles
