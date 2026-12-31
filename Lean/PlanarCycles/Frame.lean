import PlanarCycles.Assemble

/-!
# Producing an integral frame from a normal and a fresh split prime

This module does not assume a choice of a particular d for each residue
class of r. The product condition modulo eight gives all the needed parity
information. The existence of the normal and the fresh prime are explicit
inputs.
-/

namespace PlanarCycles

namespace Produce

theorem sum_mod_eight {r d : ℕ} (hD : (d*r) % 8 = 3) : (r+d) % 8 = 4 := by
  have table : ∀ i j : Fin 8, j.val*i.val % 8 = 3 → (i.val+j.val) % 8 = 4 := by decide
  rw [Nat.mul_mod] at hD
  rw [Nat.add_mod]
  exact table ⟨r%8, Nat.mod_lt _ (by decide)⟩ ⟨d%8, Nat.mod_lt _ (by decide)⟩ hD

theorem parameters {r d : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) (hlt : d < r)
    (hD : (d*r) % 8 = 3) :
    (r-d)/2 % 2 = 1 ∧ (r+d)/4 % 2 = 1 ∧
    (r-d)/2 + 2*((r+d)/4) = r ∧ (r-d)/2 + d = 2*((r+d)/4) := by
  have h := sum_mod_eight hD
  have ho := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  omega

theorem identity {s c d r : ℕ} (hr : s + 2*c = r) (hd : s + d = 2*c) :
    (s : ℤ)^2 + (d : ℤ)*r = 4*(c : ℤ)^2 := by
  have hd' : (d : ℤ) = 2*(c : ℤ) - s := by omega
  have hr' : (r : ℤ) = (s : ℤ) + 2*c := by omega
  rw [hd', hr']
  ring

theorem prime_exponent {P c E : ℕ} (hp : P.Prime) (hp₂ : P ≠ 2) (hp₃ : P % 3 = 2)
    (hc : c % 2 = 1) (hlt : c < P) (he : E % 4 = 2)
    (h₁ : P ∣ E) (h₂ : ¬ P^2 ∣ E) :
    InT (c^2 * E) ∧ padicValNat P (c^2 * E) = 1 := by
  let : Fact P.Prime := ⟨hp⟩
  have hE : E ≠ 0 := by omega
  have hc' : c ≠ 0 := by omega
  have hpc : ¬ P ∣ c := fun h => hlt.not_ge (Nat.le_of_dvd (by omega : 0 < c) h)
  have hlo := one_le_padicValNat_of_dvd hE h₁
  have hhi : ¬ 2 ≤ padicValNat P E := fun h => h₂ ((padicValNat_dvd_iff_le hE).mpr h)
  have hv : padicValNat P (c^2 * E) = 1 := by
    rw [padicValNat.mul (pow_ne_zero 2 hc') hE, padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd hpc]
    omega
  refine ⟨⟨?_, P, hp, hp.odd_of_ne_two hp₂, hp₃, by rw [hv]; decide⟩, hv⟩
  rw [Nat.mul_mod, Nat.pow_mod, he]
  rcases (by omega : c%4 = 1 ∨ c%4 = 3) with e|e <;> rw [e]

end Produce

/-- All the local choices are made inside this theorem. The given normal
and a square root of its negative norm modulo P are the only geometric
and splitting inputs. -/
theorem produce_frame {r d P : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) (hd : 0 < d)
    (hd7 : d ≤ 7) (hlt : d < r) (hD : (d*r) % 8 = 3) (n : Vec)
    (hn : sq n = (d : ℤ)*r) (hp : P.Prime) (hpr : r < P) (hp3 : P % 3 = 2)
    (hs : ∃ z : ℤ, (P : ℤ) ∣ z^2 + (d : ℤ)*r) :
    ∃ E : ℕ, (∃ e : Vec, Frame ((r-d)/2) ((r+d)/4) E n e) ∧
      SmallPrimeCondition r E ∧ InT (((r+d)/4)^2 * E) ∧
      padicValNat P (((r+d)/4)^2 * E) = 1 := by
  obtain ⟨hs₁, hc₁, hr', hd'⟩ := Produce.parameters hr hr7 hlt hD
  have hn4 : sq n % 4 = 3 := by
    rw [hn, ← Int.natCast_mul]
    omega
  have hn₀ : 0 < sq n := by
    rw [hn, ← Int.natCast_mul]
    exact Int.natCast_pos.mpr (Nat.mul_pos hd hr.pos)
  obtain ⟨e, he, he₄, hsmall, he₁, he₂⟩ :=
    Produce.simultaneous hr hr7 hd hd7 n hn hn4 hp hpr (by rw [hn]; exact hs)
  have hpos : 0 ≤ sq e :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hE : (sq e).toNat % 4 = 2 := by omega
  have hdiv : P ∣ (sq e).toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos]
    exact he₁
  have hndiv : ¬ P^2 ∣ (sq e).toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos, Int.natCast_pow]
    exact he₂
  refine ⟨(sq e).toNat, ⟨e, hs₁, hE, (Int.toNat_of_nonneg hpos).symm, he,
    Produce.normal_parity hn4, hn₀, ?_⟩, hsmall,
    Produce.prime_exponent hp (by omega) hp3 hc₁ (by omega) hE hdiv hndiv⟩
  rw [hn]
  exact Produce.identity hr' hd'

/-- The selected P survives with exponent one at a squared norm with
the specified minimum over both integer and rational triples. -/
theorem produce_minima {r d P : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) (hd : 0 < d)
    (hd7 : d ≤ 7) (hlt : d < r) (hD : (d*r) % 8 = 3) (n : Vec)
    (hn : sq n = (d : ℤ)*r) (hp : P.Prime) (hpr : r < P) (hp3 : P % 3 = 2)
    (hs : ∃ z : ℤ, (P : ℤ) ∣ z^2 + (d : ℤ)*r) :
    ∃ t : ℕ, InT t ∧ padicValNat P t = 1 ∧ Minimum t r ∧ QMinimum t r := by
  obtain ⟨E, ⟨e, hframe⟩, hsmall, ht, hval⟩ :=
    produce_frame hr hr7 hd hd7 hlt hD n hn hp hpr hp3 hs
  have hlen := (Produce.parameters hr hr7 hlt hD).2.2.1
  have hlocal : SmallPrimeCondition ((r-d)/2 + 2*((r+d)/4)) E := by
    rw [hlen]
    exact hsmall
  have hi := frame_minimum hframe ht hlocal
  have hq := frame_rational_minimum hframe ht hlocal
  rw [hlen] at hi hq
  exact ⟨_, ht, hval, hi, hq⟩

end PlanarCycles
