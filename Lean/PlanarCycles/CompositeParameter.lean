import PlanarCycles.Rational

/-!
# An explicit family of composite parameters

The step direction lies in the plane normal to `(1,1,3)`. The integral
frame has eleven steps of squared norm `18*m`. Dividing each coordinate
by three gives a rational walk of squared step norm `2*m`.
-/

namespace PlanarCycles

/-- The parameter starts at 185 and stays in that class modulo 1050. -/
def compositeParameter (n : ℕ) : ℕ := (1050*n + 3)^2 + 176

theorem compositeParameter_zero : compositeParameter 0 = 185 := rfl

theorem compositeParameter_strictMono : StrictMono compositeParameter :=
  fun _ _ h => Nat.add_lt_add_right (Nat.pow_lt_pow_left
    (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 1050)) 3)
    (by decide : (2 : ℕ) ≠ 0)) 176

theorem compositeParameter_mod (n : ℕ) : compositeParameter n % 1050 = 185 := by
  have h : 1050*n + 3 ≡ 3 [MOD 1050] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 1050 n)).add_right 3
  exact (h.pow 2).add_right 176

theorem compositeParameter_odd (n : ℕ) : Odd (compositeParameter n) :=
  Nat.odd_iff.mpr (by have := compositeParameter_mod n; omega)

theorem five_dvd_compositeParameter (n : ℕ) : 5 ∣ compositeParameter n := by
  have := compositeParameter_mod n
  omega

theorem compositeParameter_not_prime (n : ℕ) : ¬ (compositeParameter n).Prime := by
  intro hp
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (five_dvd_compositeParameter n)
  have := compositeParameter_mod n
  omega

/-- The inert prime 5 occurs exactly once in the squared step length. -/
theorem compositeParameter_inT (n : ℕ) : InT (2*compositeParameter n) := by
  have hm := compositeParameter_mod n
  have h5 : 5 ∣ 2*compositeParameter n := dvd_mul_of_dvd_right (five_dvd_compositeParameter n) 2
  obtain ⟨d, hd⟩ := h5
  have hd0 : d ≠ 0 := by omega
  have hd5 : ¬ 5 ∣ d := by omega
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨by omega, 5, Nat.prime_five, by decide, by decide, ?_⟩
  rw [hd, padicValNat.mul (by decide) hd0, padicValNat.self (by decide),
    padicValNat.eq_zero_of_not_dvd hd5, add_zero]
  exact odd_one

/-- A direction of squared norm `2*m` perpendicular to `(1,1,3)`. -/
def compositeDirection (n : ℕ) : Vec :=
  let u : ℤ := 1050*(n : ℤ) + 3
  ⟨12 - u, 12 + u, -8⟩

theorem composite_frame (n : ℕ) :
    Frame 5 3 (2*compositeParameter n) ⟨1,1,3⟩ (compositeDirection n) := by
  refine ⟨by decide, (compositeParameter_inT n).1, ?_, ?_, ?_, by decide, by decide⟩
  · simp only [sq, dot, compositeDirection, compositeParameter]
    push_cast
    ring
  · simp only [dot, compositeDirection]
    ring
  · unfold Par
    decide

theorem composite_scale (n : ℕ) :
    18*compositeParameter n = 3^2 * (2*compositeParameter n) :=
  Nat.mul_assoc 9 2 _

/-- A lattice witness with multiplicities five, three and three. -/
theorem composite_scaled_walk (n : ℕ) :
    ∃ L : List Vec, Walk (18*compositeParameter n) L ∧ L.length = 11 := by
  rw [composite_scale n]
  exact ⟨_, frame_walk (composite_frame n), frame_length _ _ _ _⟩

/-- The same eleven steps over the rationals, with denominator three. -/
theorem composite_upper (n : ℕ) :
    ∃ L : List QVec, QWalk (2*compositeParameter n) L ∧ L.length = 11 := by
  obtain ⟨L, hL, hlen⟩ := composite_scaled_walk n
  rw [composite_scale n] at hL
  exact ⟨L.map (rational 3), (rational_walk_iff (by decide : 0 < 3)).mpr hL,
    (List.length_map _).trans hlen⟩

end PlanarCycles
