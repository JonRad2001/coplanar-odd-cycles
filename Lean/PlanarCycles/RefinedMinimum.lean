import PlanarCycles.Realization

/-!
# Realization with a denominator and separation by an odd valuation

The integral perpendicular vector can carry an extra odd denominator L.
The lower bound uses the local tests at 2m. They need not hold at L²(2m).
-/

namespace PlanarCycles

/-- An odd dilation of the perpendicular vector suffices for both minima.
The rational minimum is attained even at the original squared norm 2m. -/
theorem refined_frame_minima {r d m L : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r)
    (hd : 0 < d) (hlt : d < r) (hD : (d*r) % 8 = 3)
    (ht : InT (2*m)) (hsmall : SmallPrimeCondition r (2*m))
    (hL : Odd L) {n e : Vec} (hn : sq n = ↑(d*r : ℕ))
    (he : sq e = ↑(L^2 * (2*m) : ℕ)) (hne : dot n e = 0) :
    ∃ k : ℕ, 0 < k ∧ Odd k ∧ QMinimum (2*m) r ∧ InT (2*m*k^2) ∧
      ∀ u : ℕ, 0 < u → Minimum (u^2 * (2*m*k^2)) r ∧
        QMinimum (u^2 * (2*m*k^2)) r ∧ (Odd u → InT (u^2 * (2*m*k^2))) := by
  obtain ⟨hs, hc, hlen, hid⟩ := Produce.parameters hr hr7 hlt hD
  let c := (r+d)/4
  let k := c * L
  have hk : Odd k := (Nat.odd_iff.mpr hc).mul hL
  have htk : InT (k^2 * (2*m)) := ht.scale_odd hk
  have hn4 : sq n % 4 = 3 := by rw [hn]; omega
  have hf : Frame ((r-d)/2) c (L^2 * (2*m)) n e := by
    refine ⟨hs, (ht.scale_odd hL).1, he, hne, Produce.normal_parity hn4,
      hn.symm ▸ Int.natCast_pos.mpr (Nat.mul_pos hd hr.pos), ?_⟩
    rw [hn, Int.natCast_mul]
    exact Produce.identity hlen hid
  let A := frameList ((r-d)/2) c n e
  have ha : Walk (k^2 * (2*m)) A := by
    rw [show k^2 * (2*m) = c^2 * (L^2 * (2*m)) by rw [show k = c * L from rfl, mul_pow, mul_assoc]]
    exact frame_walk hf
  have hlenA : A.length = r := (frame_length _ _ _ _).trans hlen
  have hrat : QMinimum (2*m) r := by
    refine ⟨⟨_, (rational_walk_iff hk.pos).mpr ha, (List.length_map _).trans hlenA⟩, ?_⟩
    intro M hM
    obtain ⟨v, hv, B, hB, hlength⟩ := clear_walk hM
    exact (local_lower_bound (ht.scale_odd hv) rfl hsmall hB).trans_eq hlength
  have hmin (u : ℕ) (hu : 0 < u) : Minimum (u^2 * (k^2 * (2*m))) r :=
    ⟨⟨_, (scale_walk_iff hu).mpr ha, (List.length_map _).trans hlenA⟩,
      fun _ h => scaled_lower_bound htk rfl hsmall hu h⟩
  refine ⟨k, hk.pos, hk, hrat, ?_⟩
  rw [mul_comm (2*m) (k^2)]
  exact ⟨htk, fun u hu =>
    ⟨hmin u hu, rational_of_all_scales hmin u hu, fun ho => htk.scale_odd ho⟩⟩

/-- A prime above a with odd valuation in b rules out a square ratio.
The prime may divide the denominator used in constructing b. -/
theorem odd_valuation_separates {a b P : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : P.Prime) (hlt : a < P) (hv : Odd (padicValNat P b)) :
    ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ a * x^2 = b * y^2 := by
  let : Fact P.Prime := ⟨hp⟩
  rintro ⟨x, y, hx, hy, he⟩
  have hz : padicValNat P a = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => hlt.not_ge (Nat.le_of_dvd ha h))
  have hpar : 2 * padicValNat P x = padicValNat P b + 2 * padicValNat P y := by
    simpa only [padicValNat.mul ha.ne' (pow_ne_zero 2 hx.ne'),
      padicValNat.mul hb.ne' (pow_ne_zero 2 hy.ne'), padicValNat.pow, hz, zero_add]
      using congrArg (padicValNat P) he
  rw [Nat.odd_iff] at hv
  omega

/-- Choose each new prime above all previous squared norms. -/
theorem odd_valuation_sequence {Good : ℕ → Prop}
    (h : ∀ N : ℕ, ∃ t P : ℕ, Good t ∧ 0 < t ∧ P.Prime ∧ N < P ∧ Odd (padicValNat P t)) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ i, Good (t i)) ∧
      ∀ i j, i ≠ j → ¬ IsSquare ((t i : ℚ) / t j) := by
  let next (n : ℕ) := (h n).choose
  let prime (n : ℕ) := (h n).choose_spec.choose
  have prop (n : ℕ) : Good (next n) ∧ 0 < next n ∧ (prime n).Prime ∧
      n < prime n ∧ Odd (padicValNat (prime n) (next n)) := (h n).choose_spec.choose_spec
  have grow (n : ℕ) : n < next n := by
    obtain ⟨_, ht, _, hn, hv⟩ := prop n
    exact hn.trans_le (Nat.le_of_dvd ht (dvd_of_one_le_padicValNat hv.pos))
  let bound : ℕ → ℕ := Nat.rec 0 (fun _ x => next x)
  have mono : StrictMono bound := strictMono_nat_of_lt_succ fun i => grow (bound i)
  have sep (i j : ℕ) (hij : i < j) :
      ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ bound (i+1) * x^2 = bound (j+1) * y^2 := by
    obtain ⟨_, hpos, hp, hn, hv⟩ := prop (bound j)
    have hlt : next (bound i) < prime (bound j) :=
      (mono.monotone (show i + 1 ≤ j from hij)).trans_lt hn
    exact odd_valuation_separates (prop (bound i)).2.1 hpos hp hlt hv
  refine ⟨fun i => bound (i+1), fun _ _ hij => mono (Nat.succ_lt_succ hij),
    fun i => (prop (bound i)).1, ?_⟩
  intro i j hne hs
  obtain ⟨x,y,hx,hy,he⟩ :=
    (rational_square_iff (prop (bound i)).2.1 (prop (bound j)).2.1).mp hs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact sep i j hlt ⟨x,y,hx,hy,he⟩
  · exact sep j i hgt ⟨y,x,hy,hx,he.symm⟩

/-- Removing the square k² leaves two times one odd prime or two
times a product of distinct odd primes. In both cases P occurs once
before scaling and with odd valuation afterwards. -/
theorem refined_factors {m P k : ℕ} (hm : Odd m) (hk : Odd k) (hP : P.Prime)
    (hP2 : P ≠ 2) (h : m = P ∨ ∃ p : ℕ, p.Prime ∧ p ≠ P ∧ m = p*P) :
    Squarefree (2*m) ∧ Odd (padicValNat P (2*m*k^2)) := by
  let : Fact P.Prime := ⟨hP⟩
  have ht : Squarefree m ∧ padicValNat P m = 1 := by
    rcases h with rfl | ⟨p, hp, hn, rfl⟩
    · exact ⟨hP.squarefree, padicValNat.self hP.one_lt⟩
    · have hcop := (Nat.coprime_primes hp hP).mpr hn
      refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hP.squarefree⟩, ?_⟩
      rw [padicValNat.mul hp.ne_zero hP.ne_zero, padicValNat.self hP.one_lt,
        padicValNat.eq_zero_of_not_dvd (hP.coprime_iff_not_dvd.mp hcop.symm), zero_add]
  have h2 : ¬ P ∣ 2 := fun hd => hP2 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp hd)
  refine ⟨(Nat.squarefree_mul (Nat.coprime_two_left.mpr hm)).mpr
    ⟨Nat.squarefree_two, ht.1⟩, ?_⟩
  rw [padicValNat.mul (Nat.mul_ne_zero (by decide) hm.pos.ne') (pow_ne_zero 2 hk.pos.ne'),
    padicValNat.mul (by decide) hm.pos.ne', padicValNat.eq_zero_of_not_dvd h2,
    ht.2, padicValNat.pow, Nat.odd_iff]
  omega

end PlanarCycles
