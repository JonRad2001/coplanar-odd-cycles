import PlanarCycles.Frame
import PlanarCycles.ThreeSquares
import PlanarCycles.SelectPrime

/-!
# Prime minima in infinitely many rational square classes

The three-square representation supplies the normal, and the local
construction supplies the frame. The fresh prime separates square classes.
-/

namespace PlanarCycles

/-- The list built from the parameters s and c has exactly r steps. -/
theorem prime_frame_length {d r : ℕ} (hd : 0 < d) (hd7 : d ≤ 7)
    (hdr : d < r) (h8 : (d * r) % 8 = 3) :
    (r - d) / 2 + 2 * ((r + d) / 4) = r := by
  interval_cases d <;> omega

/-- Clearing a rational walk can require a second dilation. A lower
bound at every integral dilation therefore also works over the rationals. -/
theorem rational_of_all_scales {t r : ℕ}
    (h : ∀ u : ℕ, 0 < u → Minimum (u^2 * t) r)
    (u : ℕ) (hu : 0 < u) : QMinimum (u^2 * t) r :=
  let ⟨L, hL, hl⟩ := (h u hu).1
  ⟨⟨L.map (rational 1), lift_walk hL, (List.length_map _).trans hl⟩,
    fun M hM =>
      let ⟨k, hk, A, ha, he⟩ := clear_walk hM
      have hw : Walk ((k * u)^2 * t) A := by simpa only [mul_pow, mul_assoc] using ha
      ((h (k * u) (Nat.mul_pos hk.pos hu)).2 A hw).trans_eq he⟩

/-- A prime occurring once in b and exceeding a separates their square classes. -/
theorem fresh_prime_separates {a b P : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : P.Prime) (hlt : a < P) (hv : padicValNat P b = 1) :
    ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ a * x^2 = b * y^2 :=
  letI : Fact P.Prime := ⟨hp⟩
  fun ⟨x, y, hx, hy, he⟩ =>
    have hz : padicValNat P a = 0 :=
      padicValNat.eq_zero_of_not_dvd (fun h => hlt.not_ge (Nat.le_of_dvd ha h))
    have hpar : 2 * padicValNat P x = 1 + 2 * padicValNat P y := by
      simpa only [padicValNat.mul ha.ne' (pow_ne_zero 2 hx.ne'),
        padicValNat.mul hb.ne' (pow_ne_zero 2 hy.ne'), padicValNat.pow, hz, hv, zero_add]
        using congrArg (padicValNat P) he
    by omega

/-- Iterate the bound by choosing the next prime above the previous value. -/
theorem fresh_prime_sequence {Good : ℕ → Prop}
    (h : ∀ N : ℕ, ∃ t P : ℕ, Good t ∧ 0 < t ∧ P.Prime ∧ N < P ∧ padicValNat P t = 1) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ i, Good (t i)) ∧
      ∀ i j, i ≠ j → ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ t i * x^2 = t j * y^2 :=
  let next (n : ℕ) := (h n).choose
  let prime (n : ℕ) := (h n).choose_spec.choose
  have prop (n : ℕ) : Good (next n) ∧ 0 < next n ∧ (prime n).Prime ∧
      n < prime n ∧ padicValNat (prime n) (next n) = 1 := (h n).choose_spec.choose_spec
  have grow (n : ℕ) : n < next n :=
    let ⟨_, ht, _, hn, hv⟩ := prop n
    hn.trans_le (Nat.le_of_dvd ht (dvd_of_one_le_padicValNat hv.ge))
  let bound : ℕ → ℕ := Nat.rec 0 (fun _ x => next x)
  have mono : StrictMono bound := strictMono_nat_of_lt_succ fun i => grow (bound i)
  have sep (i j : ℕ) (hij : i < j) :
      ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ bound (i+1) * x^2 = bound (j+1) * y^2 :=
    let ⟨_, hpos, hp, hn, hv⟩ := prop (bound j)
    have hlt : next (bound i) < prime (bound j) :=
      (mono.monotone (show i + 1 ≤ j from hij)).trans_lt hn
    fresh_prime_separates (prop (bound i)).2.1 hpos hp hlt hv
  ⟨fun i => bound (i+1), fun _ _ hij => mono (Nat.succ_lt_succ hij),
    fun i => (prop (bound i)).1,
    fun i j hne => (lt_or_gt_of_ne hne).elim (sep i j)
      (fun hji ⟨x, y, hx, hy, he⟩ => sep j i hji ⟨y, x, hy, hx, he.symm⟩)⟩

/-- The same squared length works at every positive integral dilation,
both in the lattice and over the rationals. Odd dilations stay in T. -/
theorem prime_minimum_scaled {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) (N : ℕ) :
    ∃ t P : ℕ, InT t ∧ P.Prime ∧ r < P ∧ N < P ∧ P % 3 = 2 ∧ padicValNat P t = 1 ∧
      ∀ u : ℕ, 0 < u → Minimum (u^2 * t) r ∧ QMinimum (u^2 * t) r ∧ (Odd u → InT (u^2 * t)) :=
  let ⟨d, P, hd, hd7, hdr, h8, hp, hrp, hnp, hp3, hz⟩ := select_plane_prime hr hr7 N
  let ⟨a, b, c, habc⟩ := three_squares_three_mod_eight h8
  let n : Vec := ⟨a, b, c⟩
  have hs : sq n = (d : ℤ) * r := by simpa only [n, sq, dot, pow_two, Nat.cast_mul] using habc
  let ⟨E, ⟨e, he⟩, hlocal, ht, hv⟩ := produce_frame hr hr7 hd hd7 hdr h8 n hs hp hrp hp3 hz
  have hlen := prime_frame_length hd hd7 hdr h8
  have hmin (u : ℕ) (hu : 0 < u) : Minimum (u^2 * (((r+d)/4)^2 * E)) r :=
    (congrArg (Minimum (u^2 * (((r+d)/4)^2 * E))) hlen).mp
      (frame_scaled_minimum he ht (hlen.symm ▸ hlocal) hu)
  ⟨_, P, ht, hp, hrp, hnp, hp3, hv,
    fun u hu => ⟨hmin u hu, rational_of_all_scales hmin u hu, fun ho => ht.scale_odd ho⟩⟩

/-- A witness with an arbitrarily large prime of valuation one. -/
theorem prime_minimum {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) (N : ℕ) :
    ∃ t P : ℕ, InT t ∧ P.Prime ∧ N < P ∧ padicValNat P t = 1 ∧ Minimum t r ∧ QMinimum t r :=
  let ⟨t, P, ht, hp, _, hN, _, hv, hscale⟩ := prime_minimum_scaled hr hr7 N
  ⟨t, P, ht, hp, hN, hv, by simpa using (hscale 1 Nat.one_pos).1,
    by simpa using (hscale 1 Nat.one_pos).2.1⟩

/-- Infinitely many distinct rational square classes for each prime minimum. -/
theorem infinite_prime_minima {r : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      (∀ i, InT (t i) ∧ Minimum (t i) r ∧ QMinimum (t i) r ∧
        ∀ u : ℕ, 0 < u → Minimum (u^2 * t i) r ∧ QMinimum (u^2 * t i) r ∧
          (Odd u → InT (u^2 * t i))) ∧
      ∀ i j, i ≠ j → ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ t i * x^2 = t j * y^2 :=
  fresh_prime_sequence (Good := fun t => InT t ∧ Minimum t r ∧ QMinimum t r ∧
    ∀ u : ℕ, 0 < u → Minimum (u^2 * t) r ∧ QMinimum (u^2 * t) r ∧
      (Odd u → InT (u^2 * t))) fun N =>
    let ⟨t, P, ht, hp, _, hN, _, hv, hscale⟩ := prime_minimum_scaled hr hr7 N
    have hpos : 0 < t := Nat.pos_of_ne_zero (fun he => by simpa [he] using ht.1)
    ⟨t, P, ⟨ht, by simpa using (hscale 1 Nat.one_pos).1,
      by simpa using (hscale 1 Nat.one_pos).2.1, hscale⟩, hpos, hp, hN, hv⟩

end PlanarCycles
