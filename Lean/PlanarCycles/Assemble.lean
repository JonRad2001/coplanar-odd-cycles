import PlanarCycles.Local
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Simultaneous local conditions on an integral cross product

Use q² for every prime q ≤ P. This includes 4 and P², and is stronger
than needed at the other primes. All three input coordinates are matched
separately. There is no assumption of primitivity on the normal.
-/

namespace PlanarCycles.Produce

theorem integer_crt (P : ℕ) (f : ℕ → ℤ) :
    ∃ k : ℤ, ∀ q : ℕ, q.Prime → q ≤ P → k ≡ f q [ZMOD (q : ℤ)^2] := by
  let t := (Finset.range (P+1)).filter Nat.Prime
  let a := fun q : ℕ => (f q % ((q^2 : ℕ) : ℤ)).toNat
  have ht (q : ℕ) (hq : q ∈ t) : q.Prime := (Finset.mem_filter.mp hq).2
  let c := Nat.chineseRemainderOfFinset a (fun q => q^2) t
    (fun q hq => pow_ne_zero 2 (ht q hq).ne_zero)
    (fun i hi j hj h => Nat.coprime_pow_primes 2 2 (ht i hi) (ht j hj) h)
  refine ⟨c.val, ?_⟩
  intro q hq hle
  have hm : q ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
  have hc := Int.natCast_modEq_iff.mpr (c.property q hm)
  have hn : ((q^2 : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero 2 hq.ne_zero)
  unfold Int.ModEq at hc ⊢
  simp only [a, Int.toNat_of_nonneg (Int.emod_nonneg _ hn), Int.emod_emod] at hc
  rw [← Int.natCast_pow]
  exact hc

theorem cross_norm_congr {m : ℤ} (n : Vec) {a b : Vec}
    (hx : a.x ≡ b.x [ZMOD m]) (hy : a.y ≡ b.y [ZMOD m]) (hz : a.z ≡ b.z [ZMOD m]) :
    sq (cross n a) ≡ sq (cross n b) [ZMOD m] := by
  have hu := (hz.mul_left n.y).sub (hy.mul_left n.z)
  have hv := (hx.mul_left n.z).sub (hz.mul_left n.x)
  have hw := (hy.mul_left n.x).sub (hx.mul_left n.y)
  exact ((hu.mul hu).add (hv.mul hv)).add (hw.mul hw)

theorem cross_crt (n : Vec) (P : ℕ) (f : ℕ → Vec) :
    ∃ w : Vec, ∀ q : ℕ, q.Prime → q ≤ P →
      sq (cross n w) ≡ sq (cross n (f q)) [ZMOD (q : ℤ)^2] := by
  obtain ⟨x, hx⟩ := integer_crt P (fun q => (f q).x)
  obtain ⟨y, hy⟩ := integer_crt P (fun q => (f q).y)
  obtain ⟨z, hz⟩ := integer_crt P (fun q => (f q).z)
  exact ⟨⟨x,y,z⟩, fun q hq hle =>
    cross_norm_congr n (hx q hq hle) (hy q hq hle) (hz q hq hle)⟩

theorem normal_parity {n : Vec} (hn : sq n % 4 = 3) : Par n 1 1 1 := by
  have hx := square_mod_four n.x
  have hy := square_mod_four n.y
  have hz := square_mod_four n.z
  unfold sq dot at hn
  unfold Par Int.ModEq
  omega

theorem at_two {n : Vec} (hn : sq n % 4 = 3) : sq (cross n ⟨1,0,0⟩) % 4 = 2 := by
  have hx : n.x % 2 = 1 := (normal_parity hn).1
  have he := square_mod_four n.x
  rw [cross_sq, show sq ⟨1,0,0⟩ = 1 by decide, mul_one,
    show dot n ⟨1,0,0⟩ = n.x by simp [dot], pow_two]
  omega

theorem negsquare_cast {p E : ℕ} (hp : p.Prime) (h : NegSquare p E) :
    IsSquare (-(E : ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hy, hx⟩ := h
  have hy' : (y : ZMod p) ≠ 0 := fun h => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  push_cast at hx
  refine (isSquare_iff_exists_sq _).mpr ⟨(x : ZMod p) / y, ?_⟩
  field_simp
  linear_combination -hx

theorem local_choices {r d : ℕ} (hr : r.Prime) (n : Vec) (hn : sq n = (d : ℤ)*r)
    (q : ℕ) : ∃ w : Vec, q.Prime → Odd q → q < r → ¬ q ∣ d →
      ¬ IsSquare (-(sq (cross n w) : ZMod q)) := by
  by_cases h : q.Prime ∧ Odd q ∧ q < r ∧ ¬ q ∣ d
  · obtain ⟨hq, ho, hqr, hqd⟩ := h
    have hu : ¬ (q : ℤ) ∣ sq n := by
      rw [hn, ← Int.natCast_mul, Int.natCast_dvd_natCast]
      intro he
      have hqr' := (hq.dvd_mul.mp he).resolve_left hqd
      exact hqr.ne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr')
    obtain ⟨w, hw⟩ := avoid_prime hq ho hu
    exact ⟨w, fun _ _ _ _ => hw⟩
  · exact ⟨⟨0,0,0⟩, fun hq ho hqr hqd => (h ⟨hq,ho,hqr,hqd⟩).elim⟩

theorem simultaneous {r d P : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hd : 0 < d) (hd7 : d ≤ 7) (n : Vec) (hn : sq n = (d : ℤ)*r) (hn4 : sq n % 4 = 3)
    (hp : P.Prime) (hpr : r < P) (hs : ∃ z : ℤ, (P : ℤ) ∣ z^2 + sq n) :
    ∃ e : Vec, dot n e = 0 ∧ sq e % 4 = 2 ∧ SmallPrimeCondition r (sq e).toNat ∧
      (P : ℤ) ∣ sq e ∧ ¬ (P : ℤ)^2 ∣ sq e := by
  have hp₂ : P ≠ 2 := by omega
  have hu : ¬ (P : ℤ) ∣ sq n := by
    rw [hn, ← Int.natCast_mul, Int.natCast_dvd_natCast]
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd hd h
      omega
    · have := Nat.le_of_dvd hr.pos h
      omega
  obtain ⟨v, hv, hv'⟩ := exact_prime hp (hp.odd_of_ne_two hp₂) hu hs
  let g (q : ℕ) := (local_choices hr n hn q).choose
  let f (q : ℕ) := if q = 2 then (⟨1,0,0⟩ : Vec) else if q = P then v else g q
  obtain ⟨w, hw⟩ := cross_crt n P f
  have he₂ := hw 2 Nat.prime_two (by omega)
  have heP := hw P hp le_rfl
  rw [show f 2 = ⟨1,0,0⟩ by simp [f]] at he₂
  rw [show f P = v by simp [f, hp₂]] at heP
  refine ⟨cross n w, (dot_comm _ _).trans (cross_left n w), ?_, ?_,
    (heP.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).dvd_iff.mpr hv,
    fun h => hv' (heP.dvd_iff.mp h)⟩
  · exact Eq.trans (show sq (cross n w) % 4 = sq (cross n ⟨1,0,0⟩) % 4 from he₂) (at_two hn4)
  · refine ⟨d, hd, hd7, ?_⟩
    intro q hq ho hqr hneg
    by_contra hqd
    have hq₂ : q ≠ 2 := fun h => absurd (h ▸ ho : Odd 2) (by decide)
    have hqP : q ≠ P := by omega
    have he := hw q hq (by omega)
    rw [show f q = g q by simp [f, hq₂, hqP]] at he
    have he' := (ZMod.intCast_eq_intCast_iff _ _ q).mpr
      (he.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0)))
    have hpos : 0 ≤ sq (cross n w) :=
      add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    have hcast : ((sq (cross n w)).toNat : ZMod q) = (sq (cross n (g q)) : ZMod q) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos, he']
    have h₀ := negsquare_cast hq hneg
    rw [hcast] at h₀
    exact (local_choices hr n hn q).choose_spec hq ho hqr hqd h₀

end PlanarCycles.Produce
