import PlanarCycles.Construction

/-! # Scaling and removal of powers of two from a common denominator -/

namespace PlanarCycles

theorem total_scale (k : ℤ) (f : Vec → ℤ) (hf : ∀ v, f (scale k v) = k * f v)
    (L : List Vec) : total f (L.map (scale k)) = k * total f L := by
  induction L with
  | nil => simp [total]
  | cons v L ih =>
    change f (scale k v) + total f (L.map (scale k)) = k * (f v + total f L)
    rw [hf, ih, mul_add]

theorem scale_walk_iff {k : ℕ} (hk : 0 < k) {t : ℕ} {L : List Vec} :
    Walk (k^2 * t) (L.map (scale k)) ↔ Walk t L := by
  have hk' : (k : ℤ) ≠ 0 := by omega
  have hnorm (v : Vec) : sq (scale k v) = ((k^2 * t : ℕ) : ℤ) ↔ sq v = t := by
    rw [sq_scale, Int.natCast_mul, Int.natCast_pow, mul_right_inj' (pow_ne_zero 2 hk')]
  have hclosed : Closed (L.map (scale k)) ↔ Closed L := by
    unfold Closed
    rw [total_scale _ Vec.x (fun _ => rfl), total_scale _ Vec.y (fun _ => rfl),
      total_scale _ Vec.z (fun _ => rfl)]
    simp [hk.ne']
  have hplane : Planar (L.map (scale k)) ↔ Planar L := by
    simp [Planar, dot_scale, hk.ne']
  constructor
  · intro h
    exact ⟨by simpa using h.odd, fun v hv =>
      (hnorm v).mp (h.norm _ (List.mem_map_of_mem hv)), hclosed.mp h.closed, hplane.mp h.plane⟩
  · intro h
    refine ⟨by simpa using h.odd, ?_, hclosed.mpr h.closed, hplane.mpr h.plane⟩
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact (hnorm v).mpr (h.norm v hv)

theorem halve_step {v : Vec} {t : ℕ} (hv : sq v = ((2^2 * t : ℕ) : ℤ)) :
    scale 2 (half v) = v := by
  have hx := square_mod_four v.x
  have hy := square_mod_four v.y
  have hz := square_mod_four v.z
  unfold sq dot at hv
  cases v
  simp only [scale, half, Vec.mk.injEq] at *
  omega

theorem halve_walk {t : ℕ} {L : List Vec} (h : Walk (2^2 * t) L) :
    Walk t (L.map half) := by
  apply (scale_walk_iff (by decide : 0 < 2)).mp
  have hm : (L.map half).map (scale 2) = L := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun v hv => halve_step (h.norm v hv))).trans
      (List.map_id _)
  rw [Nat.cast_ofNat, hm]
  exact h

theorem odd_denominator {t u : ℕ} (hu : 0 < u) {L : List Vec} (h : Walk (u^2 * t) L) :
    ∃ v : ℕ, Odd v ∧ ∃ M, Walk (v^2 * t) M ∧ M.length = L.length := by
  induction u using Nat.strong_induction_on generalizing L with
  | h u ih =>
    by_cases ho : Odd u
    · exact ⟨u, ho, L, h, rfl⟩
    rw [Nat.odd_iff] at ho
    have hu₂ : u = 2 * (u / 2) := by omega
    have hs : u^2 * t = 2^2 * ((u / 2)^2 * t) := by
      calc
        _ = (2 * (u / 2))^2 * t := congrArg (fun z => z^2 * t) hu₂
        _ = _ := by ring
    rw [hs] at h
    obtain ⟨v, hv, M, hM, hlen⟩ := ih (u / 2) (by omega) (by omega) (halve_walk h)
    exact ⟨v, hv, M, hM, hlen.trans (List.length_map half)⟩

theorem InT.scale_odd {t u : ℕ} (ht : InT t) (hu : Odd u) : InT (u^2 * t) := by
  obtain ⟨hrt, p, hp, hop, hp3, hval⟩ := ht
  let : Fact p.Prime := ⟨hp⟩
  have ho := Nat.odd_iff.mp hu
  refine ⟨?_, p, hp, hop, hp3, ?_⟩
  · rw [Nat.mul_mod, Nat.pow_mod, hrt]
    rcases (by omega : u%4 = 1 ∨ u%4 = 3) with e|e <;> rw [e]
  · rw [padicValNat.mul (pow_ne_zero 2 (by omega)) (by omega), padicValNat.pow]
    rw [Nat.odd_iff] at hval ⊢
    omega

theorem scaled_lower_bound {t r E c u : ℕ} (ht : InT t) (he : t = c^2 * E)
    (hr : SmallPrimeCondition r E) (hu : 0 < u) {L : List Vec} (h : Walk (u^2 * t) L) :
    r ≤ L.length := by
  obtain ⟨v, hv, M, hM, hlen⟩ := odd_denominator hu h
  have ht' : v^2 * t = (v*c)^2 * E := by rw [he]; ring
  exact hlen ▸ local_lower_bound (ht.scale_odd hv) ht' hr hM

theorem frame_scaled_minimum {s c E : ℕ} {n e : Vec} (h : Frame s c E n e)
    (ht : InT (c^2 * E)) (hr : SmallPrimeCondition (s + 2*c) E)
    {u : ℕ} (hu : 0 < u) : Minimum (u^2 * (c^2 * E)) (s + 2*c) :=
  ⟨⟨(frameList s c n e).map (scale u), (scale_walk_iff hu).mpr (frame_walk h),
      by rw [List.length_map, frame_length]⟩,
    fun _ hw => scaled_lower_bound ht rfl hr hu hw⟩

/-!
# Rational vector lists and common denominators

The normal of a rational plane has its own denominator. It need not
be cleared with the common denominator of the steps.
-/

structure QVec where
  x : ℚ
  y : ℚ
  z : ℚ

def qdot (a b : QVec) : ℚ := a.x * b.x + a.y * b.y + a.z * b.z

def QClosed (L : List QVec) : Prop :=
  (L.map QVec.x).sum = 0 ∧ (L.map QVec.y).sum = 0 ∧ (L.map QVec.z).sum = 0

def QPlanar (L : List QVec) : Prop :=
  ∃ n : QVec, qdot n n ≠ 0 ∧ ∀ v ∈ L, qdot n v = 0

structure QWalk (t : ℕ) (L : List QVec) : Prop where
  odd : L.length % 2 = 1
  norm : ∀ v ∈ L, qdot v v = t
  closed : QClosed L
  plane : QPlanar L

def QMinimum (t k : ℕ) : Prop :=
  (∃ L, QWalk t L ∧ L.length = k) ∧ ∀ L, QWalk t L → k ≤ L.length

def rational (d : ℕ) (a : Vec) : QVec :=
  ⟨(a.x : ℚ) / d, (a.y : ℚ) / d, (a.z : ℚ) / d⟩

theorem single_denominator (v : QVec) : ∃ d : ℕ, 0 < d ∧ ∃ a : Vec, rational d a = v := by
  cases v with
  | mk x y z =>
    refine ⟨x.den * y.den * z.den, Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos,
      ⟨x.num * y.den * z.den, y.num * x.den * z.den, z.num * x.den * y.den⟩, ?_⟩
    have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
    have hz : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    simp only [rational, QVec.mk.injEq]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · conv_rhs => rw [← x.num_div_den]
      field_simp
    · conv_rhs => rw [← y.num_div_den]
      field_simp
    · conv_rhs => rw [← z.num_div_den]
      field_simp

theorem rational_scale {k : ℕ} (hk : 0 < k) (d : ℕ) (a : Vec) :
    rational (k*d) (scale k a) = rational d a := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [rational, scale, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    mul_div_mul_left _ _ hk']

theorem common_denominator (L : List QVec) :
    ∃ d : ℕ, 0 < d ∧ ∃ M : List Vec, M.map (rational d) = L := by
  induction L with
  | nil => exact ⟨1, Nat.one_pos, [], rfl⟩
  | cons v L ih =>
    obtain ⟨k, hk, a, rfl⟩ := single_denominator v
    obtain ⟨d, hd, M, rfl⟩ := ih
    refine ⟨k*d, Nat.mul_pos hk hd, scale d a :: M.map (scale k), ?_⟩
    rw [List.map_cons, List.map_map,
      show rational (k*d) (scale d a) = rational k a by rw [mul_comm, rational_scale hd]]
    congr 1
    exact List.map_congr_left (fun b _ => rational_scale hk d b)

theorem rational_dot (k d : ℕ) (a b : Vec) :
    qdot (rational k a) (rational d b) = (dot a b : ℚ) / ((k : ℚ) * d) := by
  simp only [rational, qdot, dot, Int.cast_add, Int.cast_mul, div_mul_div_comm, add_div]

theorem rational_perp {k d : ℕ} (hk : 0 < k) (hd : 0 < d) (a b : Vec) :
    qdot (rational k a) (rational d b) = 0 ↔ dot a b = 0 := by
  rw [rational_dot, div_eq_zero_iff]
  simp [hk.ne', hd.ne']

theorem rational_norm {t d : ℕ} (hd : 0 < d) (a : Vec) :
    qdot (rational d a) (rational d a) = t ↔ sq a = ((d^2 * t : ℕ) : ℤ) := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [rational_dot, div_eq_iff (mul_ne_zero hd' hd'), mul_comm (t : ℚ), ← pow_two]
  unfold sq
  norm_cast

theorem rational_total (d : ℕ) (f : Vec → ℤ) (g : QVec → ℚ)
    (hf : ∀ v, g (rational d v) = (f v : ℚ) / d) (L : List Vec) :
    ((L.map (rational d)).map g).sum = (total f L : ℚ) / d := by
  induction L with
  | nil => simp [total]
  | cons v L ih =>
    simp only [List.map_cons, List.sum_cons, hf, ih, total, Int.cast_add, add_div]

theorem rational_closed {d : ℕ} (hd : 0 < d) (M : List Vec) :
    QClosed (M.map (rational d)) ↔ Closed M := by
  unfold QClosed Closed
  rw [rational_total d Vec.x QVec.x (fun _ => rfl), rational_total d Vec.y QVec.y (fun _ => rfl),
    rational_total d Vec.z QVec.z (fun _ => rfl)]
  simp [div_eq_zero_iff, hd.ne']

theorem rational_plane {d : ℕ} (hd : 0 < d) (M : List Vec) :
    QPlanar (M.map (rational d)) ↔ Planar M := by
  constructor
  · rintro ⟨n, hn, hL⟩
    obtain ⟨k, hk, a, rfl⟩ := single_denominator n
    exact ⟨a, fun he => hn ((rational_perp hk hk a a).mpr he),
      fun v hv => (rational_perp hk hd a v).mp (hL _ (List.mem_map_of_mem hv))⟩
  · rintro ⟨a, ha, hL⟩
    refine ⟨rational d a, fun he => ha ((rational_perp hd hd a a).mp he), ?_⟩
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact (rational_perp hd hd a v).mpr (hL v hv)

theorem rational_walk_iff {t d : ℕ} (hd : 0 < d) {M : List Vec} :
    QWalk t (M.map (rational d)) ↔ Walk (d^2 * t) M := by
  constructor
  · intro h
    exact ⟨by simpa using h.odd,
      fun v hv => (rational_norm hd v).mp (h.norm _ (List.mem_map_of_mem hv)),
      (rational_closed hd M).mp h.closed, (rational_plane hd M).mp h.plane⟩
  · intro h
    refine ⟨by simpa using h.odd, ?_, (rational_closed hd M).mpr h.closed,
      (rational_plane hd M).mpr h.plane⟩
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact (rational_norm hd v).mpr (h.norm v hv)

theorem clear_walk {t : ℕ} {L : List QVec} (h : QWalk t L) :
    ∃ d : ℕ, Odd d ∧ ∃ M, Walk (d^2 * t) M ∧ M.length = L.length := by
  obtain ⟨k, hk, M, rfl⟩ := common_denominator L
  rw [List.length_map]
  exact odd_denominator hk ((rational_walk_iff hk).mp h)

theorem rational_seven_le {t : ℕ} (ht : InT t) {L : List QVec} (h : QWalk t L) :
    7 ≤ L.length := by
  obtain ⟨d, hd, M, hm, he⟩ := clear_walk h
  rw [← he]
  exact seven_le_length (ht.scale_odd hd) hm

theorem lift_walk {t : ℕ} {M : List Vec} (h : Walk t M) :
    QWalk t (M.map (rational 1)) := by
  apply (rational_walk_iff Nat.one_pos).mpr
  simpa using h

theorem rational_minimum_ninety : QMinimum 90 7 :=
  ⟨⟨seven.map (rational 1), lift_walk seven_walk, by rw [List.length_map]; rfl⟩,
    fun _ h => rational_seven_le ninety_inT h⟩

theorem frame_rational_minimum {s c E : ℕ} {n e : Vec} (h : Frame s c E n e)
    (ht : InT (c^2 * E)) (hr : SmallPrimeCondition (s + 2*c) E) :
    QMinimum (c^2 * E) (s + 2*c) := by
  refine ⟨⟨_, lift_walk (frame_walk h), by rw [List.length_map, frame_length]⟩, ?_⟩
  intro L hL
  obtain ⟨d, hd, M, hm, he⟩ := clear_walk hL
  have hd' := Nat.odd_iff.mp hd
  rw [← he]
  exact scaled_lower_bound ht rfl hr (by omega : 0 < d) hm

end PlanarCycles
