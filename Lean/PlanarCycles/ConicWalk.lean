import PlanarCycles.Frame
import PlanarCycles.Perpendicular

/-!
# Rational planar walks from a conic

A solution of the transfer conic changes the squared length of a vector
in the plane normal to `n`. The construction keeps track of its denominator
and removes powers of two before applying the integral frame construction.
-/

namespace PlanarCycles

/-- The orthogonal directions `e` and `n × e` have squared lengths in ratio
`1 : D`. The conic therefore changes the factor `h` into `p` up to a square. -/
theorem transfer_perpendicular {p D h L : ℕ} {n e : Vec}
    (hh : 0 < h) (hL : 0 < L) (hn : sq n = D)
    (he : sq e = ↑(L^2 * (2*h) : ℕ)) (hne : dot n e = 0)
    (hc : ∃ x y z : ℤ, z ≠ 0 ∧ x^2 + (D : ℤ)*y^2 = (h : ℤ)*p*z^2) :
    ∃ (u : ℕ) (f : Vec), Odd u ∧ sq f = ↑(u^2 * (2*p) : ℕ) ∧ dot n f = 0 :=
  let ⟨x, y, z, hz, hxyz⟩ := hc
  let f := diff (scale x e) (scale (-y) (cross n e))
  have hnc := (dot_comm n (cross n e)).trans (cross_left n e)
  have hnf : dot n f = 0 := by
    simp only [f, dot_diff, dot_scale, hne, hnc, mul_zero, sub_self]
  have hort : dot (scale x e) (scale (-y) (cross n e)) = 0 := by
    rw [dot_scale, dot_comm, dot_scale, cross_right, mul_zero, mul_zero]
  have hk := mul_ne_zero (mul_ne_zero (Int.natCast_pos.mpr hL).ne'
    (Int.natCast_pos.mpr hh).ne') hz
  have hf : sq f = ↑(((L : ℤ)*h*z).natAbs^2 * (2*p) : ℕ) := calc
    sq f = x^2 * sq e + (-y)^2 * ((D : ℤ) * sq e) := by
      simp only [f, sq_diff, hort, mul_zero, sub_zero, sq_scale, cross_sq, hn, hne, pow_two]
    _ = (x^2 + (D : ℤ)*y^2) * sq e := by ring
    _ = (h : ℤ)*p*z^2 * ((L : ℤ)^2 * (2*h)) := by
      rw [hxyz, he, Int.natCast_mul, Int.natCast_pow, Int.natCast_mul, Nat.cast_ofNat]
    _ = ((L : ℤ)*h*z)^2 * (2*p) := by ring
    _ = _ := by
      rw [Int.natCast_mul, Int.natCast_pow, Int.natAbs_pow_two, Int.natCast_mul, Nat.cast_ofNat]
  Perpendicular.odd_scale (Int.natAbs_pos.mpr hk) hf hnf

/-- The residue of the normal gives the frame parameters for every
`d < r`, including `d = 1` and `r = 3`. Dividing the integral walk by
`((r+d)/4) * L` recovers the prescribed rational squared length. -/
theorem rational_walk_of_scaled_frame {p r d L : ℕ} {n e : Vec}
    (ho : Odd p) (hr : r.Prime) (hd : 0 < d) (hlt : d < r) (hD : (d*r) % 8 = 3)
    (hL : Odd L) (hn : sq n = ↑(d*r : ℕ)) (he : sq e = ↑(L^2 * (2*p) : ℕ))
    (hne : dot n e = 0) :
    ∃ M : List QVec, QWalk (2*p) M ∧ M.length = r :=
  let s := (r-d)/2
  let c := (r+d)/4
  have hsum := Produce.sum_mod_eight hD
  have hodd : Odd (d*r) := Nat.odd_iff.mpr (by omega)
  have hr₂ := Nat.odd_iff.mp (Nat.odd_mul.mp hodd).2
  have hs : s % 2 = 1 := by omega
  have hc : 0 < c := by omega
  have hlen : s + 2*c = r := by omega
  have hid : s + d = 2*c := by omega
  have hE : L^2 * (2*p) % 4 = 2 :=
    have h := Nat.odd_iff.mp (show Odd (L^2 * p) from hL.pow.mul ho)
    (congrArg (fun t : ℕ => t % 4) (mul_left_comm (L^2) 2 p)).trans (by omega)
  have hn4 : sq n % 4 = 3 := by omega
  have hf : Frame s c (L^2 * (2*p)) n e :=
    ⟨hs, hE, he, hne, Produce.normal_parity hn4,
      hn.symm ▸ Int.natCast_pos.mpr (Nat.mul_pos hd hr.pos),
      by rw [hn, Int.natCast_mul, Produce.identity hlen hid]⟩
  have hscale : (c*L)^2 * (2*p) = c^2 * (L^2 * (2*p)) := by rw [mul_pow, mul_assoc]
  have hw : Walk ((c*L)^2 * (2*p)) (frameList s c n e) := hscale.symm ▸ frame_walk hf
  ⟨_, (rational_walk_iff (Nat.mul_pos hc hL.pos)).mpr hw,
    (List.length_map _).trans ((frame_length s c n e).trans hlen)⟩

/-- It suffices to solve one conic for the auxiliary prime in the
specified progression. All remaining steps are geometric. -/
theorem walk_of_transfer_conic {p r d : ℕ}
    (ho : Odd p) (hr : r.Prime) (hd : 0 < d) (hlt : d < r) (hD : (d*r) % 8 = 3)
    (htransfer : ∀ h : ℕ, h.Prime → h % 8 = 3 → IsCoprime (h : ℤ) ↑(d*r : ℕ) →
      (↑(d*r : ℕ) : ℤ) ∣ (h : ℤ) + 2 →
        ∃ x y z : ℤ, z ≠ 0 ∧ x^2 + ↑(d*r : ℕ)*y^2 = (h : ℤ)*p*z^2) :
    ∃ M : List QVec, QWalk (2*p) M ∧ M.length = r :=
  let ⟨h, hh, hh8, hc, hdiv⟩ := ThreeSquares.auxiliary_prime hD
  let ⟨t, ht⟩ := ThreeSquares.modular_root hh (ThreeSquares.jacobi_neg_two hh8)
  have hho : Odd h := Nat.odd_iff.mpr (by omega)
  let ⟨L, n, e, hL, hn, he, hne⟩ := perpendicular_scaled hD hho hc hdiv
    ⟨t, by simpa only [sub_neg_eq_add] using ht⟩ (ThreeSquares.half_root hh hh8 hD hdiv)
  let ⟨u, f, hu, hf, hnf⟩ := transfer_perpendicular hh.pos hL.pos hn he hne
    (htransfer h hh hh8 hc hdiv)
  rational_walk_of_scaled_frame ho hr hd hlt hD hu hn hf hnf

end PlanarCycles
