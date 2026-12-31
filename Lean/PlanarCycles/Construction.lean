import PlanarCycles.Bounds

/-!
# A second local condition on the prime divisors of the normal parameter

The condition is homogeneous: the denominator in the negative-square
test is prime to p. The arbitrary scale c itself may be divisible by p.
-/

namespace PlanarCycles

def scale (k : ℤ) (a : Vec) : Vec := ⟨k * a.x, k * a.y, k * a.z⟩

theorem sq_scale (k : ℤ) (a : Vec) : sq (scale k a) = k ^ 2 * sq a := by
  simp only [scale, sq, dot]
  ring

theorem dot_scale (k : ℤ) (a b : Vec) : dot a (scale k b) = k * dot a b := by
  simp only [scale, dot]
  ring

/-- Homogeneous form of the condition that -E be a square modulo p. -/
def NegSquare (p E : ℕ) : Prop :=
  ∃ x y : ℤ, ¬ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ x ^ 2 + (E : ℤ) * y ^ 2

/-- A direction in the plane whose squared norm is a negative unit
square modulo p. The descent divides the normal by p as needed. -/
theorem auxiliary_direction {p d l : ℕ} (hp : p.Prime) (hd : p ∣ d)
    (hs : Squarefree d) {n : Vec} (hn : sq n = (d : ℤ) * (l : ℤ)^2) (hn' : 0 < sq n) :
    ∃ b : Vec, ∃ i : ℤ, dot n b = 0 ∧ ¬ (p : ℤ) ∣ i ∧ (p : ℤ) ∣ sq b + i^2 := by
  induction l using Nat.strong_induction_on generalizing n with
  | h l ih =>
    have hbase (v : Vec) (hv : sq v = 1) (hi : ¬ (p : ℤ) ∣ dot n v) :
        ∃ b : Vec, ∃ i : ℤ, dot n b = 0 ∧ ¬ (p : ℤ) ∣ i ∧ (p : ℤ) ∣ sq b + i^2 := by
      refine ⟨cross n v, dot n v, (dot_comm _ _).trans (cross_left n v), hi, ?_⟩
      rw [cross_sq, hv, mul_one, sub_add_cancel, hn]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _
    by_cases hx : (p : ℤ) ∣ n.x
    · by_cases hy : (p : ℤ) ∣ n.y
      · by_cases hz : (p : ℤ) ∣ n.z
        · obtain ⟨x, ex⟩ := hx
          obtain ⟨y, ey⟩ := hy
          obtain ⟨z, ez⟩ := hz
          let m : Vec := ⟨x, y, z⟩
          have hem : n = scale p m := by
            cases n
            simp only [m, scale, Vec.mk.injEq] at *
            exact ⟨ex, ey, ez⟩
          rw [hem, sq_scale] at hn hn'
          have hdv : p*p ∣ d * l^2 := by
            apply Int.natCast_dvd_natCast.mp
            rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow, ← hn, pow_two]
            exact dvd_mul_right _ _
          have hpl := hp.dvd_of_dvd_pow (hs.dvd_of_squarefree_of_mul_dvd_mul_right hdv)
          obtain ⟨u, hu⟩ := hpl
          have hlt : u < l := by
            have hu' : 0 < u := by
              by_contra! h
              have hu₀ : u = 0 := by omega
              rw [hu, hu₀, mul_zero, Int.natCast_zero, zero_pow (by decide : 2 ≠ 0),
                mul_zero] at hn
              exact hn'.ne' hn
            nlinarith [hp.two_le]
          have hm : sq m = (d : ℤ) * (u : ℤ)^2 := by
            rw [hu, Int.natCast_mul] at hn
            apply mul_left_cancel₀ (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.ne_zero))
            linear_combination hn
          have hm' : 0 < sq m := pos_of_mul_pos_right hn' (sq_nonneg _)
          obtain ⟨b, i, hb, hi, he⟩ := ih u hlt hm hm'
          exact ⟨b, i, by rw [hem, dot_comm, dot_scale, dot_comm b m, hb, mul_zero], hi, he⟩
        · exact hbase ⟨0,0,1⟩ (by decide) (by simpa [dot] using hz)
      · exact hbase ⟨0,1,0⟩ (by decide) (by simpa [dot] using hy)
    · exact hbase ⟨1,0,0⟩ (by decide) (by simpa [dot] using hx)

theorem normal_residue {p d l E c : ℕ} (hp : p.Prime) (hd : p ∣ d)
    (hs : Squarefree d) {n a : Vec} (hn : sq n = (d : ℤ) * (l : ℤ)^2) (hn' : 0 < sq n)
    (hc : 0 < c) (ha : sq a = ((c ^ 2 * E : ℕ) : ℤ)) (hna : dot n a = 0) :
    NegSquare p E := by
  obtain ⟨b, i, hb, hi, he⟩ := auxiliary_direction hp hd hs hn hn'
  have hz : 0 < (sq n).toNat * c := Nat.mul_pos (by omega) hc
  have he' : (sq n * dot b a)^2 + (d : ℤ) * ((l : ℤ) * det n b a)^2 =
      (sq b * E) * (((sq n).toNat * c : ℕ) : ℤ)^2 := by
    rw [conic_identity hn hb hna, ha, Int.natCast_mul, Int.natCast_pow, Int.natCast_mul,
      Int.toNat_of_nonneg hn'.le]
    ring
  obtain ⟨x, v, _, hv, _, _, hx⟩ :=
    conic_reduce hp hd (Nat.squarefree_iff_prime_squarefree.mp hs p hp) _ hz he'
  have pp := Nat.prime_iff_prime_int.mp hp
  refine ⟨x, i*v, fun hh => (pp.dvd_or_dvd hh).elim hi hv, ?_⟩
  obtain ⟨y, hy⟩ := hx
  obtain ⟨w, hw⟩ := he
  exact ⟨y + w * E * v^2, by linear_combination hy + (E : ℤ) * v^2 * hw⟩

/-- A finite collection of local tests, parametrized by a small integer b.
This is a hypothesis, with no assertion here that suitable E exist. -/
def SmallPrimeCondition (r E : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ b ≤ 7 ∧
    ∀ p : ℕ, p.Prime → Odd p → p < r → NegSquare p E → p ∣ b

theorem local_lower_bound {t r E c : ℕ} (ht : InT t) (he : t = c^2 * E)
    (hr : SmallPrimeCondition r E) {L : List Vec} (h : Walk t L) :
    r ≤ L.length := by
  by_contra! hk
  obtain ⟨b, hb, hb', hb₁⟩ := hr
  obtain ⟨n, d, l, hn⟩ := walk_normal ht h
  obtain ⟨a, ha, _⟩ := representatives ht.1 h
  have hc : 0 < c := by
    have := ht.1
    by_contra! hh
    rw [show c = 0 by omega] at he
    simp at he
    omega
  have hd : d ∣ b := by
    apply squarefree_divides hn.squarefree hb.ne'
    intro p hp hpd
    exact hb₁ p hp (hn.odd_prime hp hpd) (lt_of_le_of_lt (hn.factor p hp hpd) hk)
      (normal_residue hp hpd hn.squarefree hn.norm hn.positive hc (by rw [h.norm a ha, he])
        (hn.perp a ha))
  have hl := Nat.le_of_dvd hb hd
  have hu := hn.large
  omega

/-!
# An integer construction and a conditional minimum theorem

The input equations below are explicit. In particular, existence of
suitable inputs for an arbitrary target length is a separate problem.
-/

structure Frame (s c E : ℕ) (n e : Vec) : Prop where
  odd : s % 2 = 1
  residue : E % 4 = 2
  norm : sq e = E
  perp : dot n e = 0
  parity : Par n 1 1 1
  positive : 0 < sq n
  identity : (s : ℤ)^2 + sq n = 4 * (c : ℤ)^2

def diff (a b : Vec) : Vec := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

def half (a : Vec) : Vec := ⟨a.x / 2, a.y / 2, a.z / 2⟩

def side (s : ℕ) (n e : Vec) : Vec := half (diff (cross n e) (scale s e))

def frameList (s c : ℕ) (n e : Vec) : List Vec :=
  combine (scale c e) (side s n e) (side s (opposite n) e) s c c

theorem sq_diff (a b : Vec) : sq (diff a b) = sq a + sq b - 2*dot a b := by
  simp only [sq, dot, diff]
  ring

theorem dot_diff (n a b : Vec) : dot n (diff a b) = dot n a - dot n b := by
  simp only [dot, diff]
  ring

theorem odd_factor {x : ℤ} (h : x ≡ 1 [ZMOD 2]) (y : ℤ) : x*y % 2 = y % 2 := by
  rw [Int.mul_emod, show x%2 = 1 from h, one_mul, Int.emod_emod]

theorem Frame.reverse {s c E : ℕ} {n e : Vec} (h : Frame s c E n e) :
    Frame s c E (opposite n) e := by
  have he : sq (opposite n) = sq n := by simp [sq, dot, opposite]
  have hp := h.parity
  unfold Par Int.ModEq at hp
  refine ⟨h.odd, h.residue, h.norm, ?_, ?_, he.symm ▸ h.positive, ?_⟩
  · have := h.perp
    simp only [opposite, dot, neg_mul, ← neg_add] at *
    rw [this, neg_zero]
  · simp only [Par, Int.ModEq, opposite]
    omega
  · rw [he, h.identity]

theorem doubled_side {s c E : ℕ} {n e : Vec} (h : Frame s c E n e) :
    scale 2 (side s n e) = diff (cross n e) (scale s e) := by
  have hs : (s : ℤ) ≡ 1 [ZMOD 2] := by
    have := h.odd
    unfold Int.ModEq
    omega
  have he := parity_weight h.residue h.norm
  have h₁ := odd_factor h.parity.2.1 e.z
  have h₂ := odd_factor h.parity.2.2 e.y
  have h₃ := odd_factor h.parity.2.2 e.x
  have h₄ := odd_factor h.parity.1 e.z
  have h₅ := odd_factor h.parity.1 e.y
  have h₆ := odd_factor h.parity.2.1 e.x
  have h₇ := odd_factor hs e.x
  have h₈ := odd_factor hs e.y
  have h₉ := odd_factor hs e.z
  simp only [scale, side, half, diff, cross, minor, Vec.mk.injEq]
  omega

theorem side_data {s c E : ℕ} {n e : Vec} (h : Frame s c E n e) :
    sq (side s n e) = ((c^2 * E : ℕ) : ℤ) ∧ dot n (side s n e) = 0 := by
  constructor
  · have he := congrArg sq (doubled_side h)
    rw [sq_scale, sq_diff, cross_sq, h.perp, sq_scale, dot_scale, cross_right, h.norm] at he
    rw [Int.natCast_mul, Int.natCast_pow]
    linarith only [he, congrArg (fun x : ℤ => x * E) h.identity]
  · have he := congrArg (dot n) (doubled_side h)
    rw [dot_scale, dot_diff, dot_scale, h.perp, dot_comm n (cross n e), cross_left] at he
    omega

theorem frame_walk {s c E : ℕ} {n e : Vec} (h : Frame s c E n e) :
    Walk (c^2 * E) (frameList s c n e) := by
  have hn := h.positive
  have hs := h.odd
  have hc : dot n (side s (opposite n) e) = 0 := by
    have he := (side_data h.reverse).2
    rw [show ∀ v, dot (opposite n) v = -dot n v from
      fun v => by simp only [opposite, dot, neg_mul, ← neg_add]] at he
    exact neg_eq_zero.mp he
  refine combine_walk (by rw [sq_scale, h.norm, Int.natCast_mul, Int.natCast_pow])
    (side_data h).1 (side_data h.reverse).1 hn.ne' (by rw [dot_scale, h.perp, mul_zero])
    (side_data h).2 hc (by omega) ?_ ?_ ?_
  · have hb := congrArg Vec.x (doubled_side h)
    have hd := congrArg Vec.x (doubled_side h.reverse)
    simp only [scale, diff, cross, opposite] at hb hd ⊢
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination (c : ℤ) * hb + (c : ℤ) * hd
  · have hb := congrArg Vec.y (doubled_side h)
    have hd := congrArg Vec.y (doubled_side h.reverse)
    simp only [scale, diff, cross, opposite] at hb hd ⊢
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination (c : ℤ) * hb + (c : ℤ) * hd
  · have hb := congrArg Vec.z (doubled_side h)
    have hd := congrArg Vec.z (doubled_side h.reverse)
    simp only [scale, diff, cross, minor, opposite] at hb hd ⊢
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination (c : ℤ) * hb + (c : ℤ) * hd

theorem frame_length (s c : ℕ) (n e : Vec) :
    (frameList s c n e).length = s + 2*c := by
  rw [frameList, combine_length]
  omega

theorem frame_minimum {s c E : ℕ} {n e : Vec} (h : Frame s c E n e)
    (ht : InT (c^2 * E)) (hr : SmallPrimeCondition (s + 2*c) E) :
    Minimum (c^2 * E) (s + 2*c) :=
  ⟨⟨frameList s c n e, frame_walk h, frame_length s c n e⟩,
    fun _ hw => local_lower_bound ht rfl hr hw⟩

end PlanarCycles
