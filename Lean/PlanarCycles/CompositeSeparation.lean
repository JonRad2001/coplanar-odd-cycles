import PlanarCycles.CompositeParameter
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

/-!
# Distinct rational square classes in the composite family

In a block starting at `10 * N`, two different parameters have a
product strictly between consecutive squares. This separates the
corresponding squared step lengths without using any minimum formula.
-/

namespace PlanarCycles

/-- For `v = u + h`, the product exceeds `(u * v + 176)²` by exactly
`176 * h²`. The bound on `h` keeps it below the next square. -/
theorem composite_separation_gap {u h : ℕ} (hh : 0 < h) (hle : 10 * h ≤ u) :
    ¬ IsSquare ((u ^ 2 + 176) * ((u + h) ^ 2 + 176)) :=
  have he : (u ^ 2 + 176) * ((u + h) ^ 2 + 176) =
      (u * (u + h) + 176) ^ 2 + 176 * (h * h) := by ring
  let t := u * (u + h) + 176
  have ht : 10 * h * (10 * h) ≤ t :=
    (Nat.mul_le_mul hle (hle.trans (Nat.le_add_right u h))).trans (Nat.le_add_right _ _)
  have hb : 176 * (h * h) ≤ 2 * t :=
    calc
      _ ≤ 200 * (h * h) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 * (10 * h * (10 * h)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 ht
  have hlo : t ^ 2 < t ^ 2 + 176 * (h * h) :=
    Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) (Nat.mul_pos hh hh))
  have hhi : t ^ 2 + 176 * (h * h) < (t + 1) ^ 2 :=
    calc
      _ ≤ t ^ 2 + 2 * t := Nat.add_le_add le_rfl hb
      _ < t ^ 2 + 2 * t + 1 := Nat.lt_succ_self _
      _ = (t + 1) ^ 2 := by ring
  fun ⟨x, hx⟩ => Nat.not_exists_sq' hlo hhi ⟨x, (pow_two x).trans (hx.symm.trans he)⟩

/-- The smaller linear term dominates ten times the difference throughout the block. -/
theorem composite_block_product {N i j : ℕ} (hij : i < j) (hj : j < N) :
    ¬ IsSquare (compositeParameter (10 * N + i) * compositeParameter (10 * N + j)) :=
  let u := 1050 * (10 * N + i) + 3
  let v := 1050 * (10 * N + j) + 3
  have huv : u < v := by omega
  have hgap : 10 * (v - u) ≤ u := by omega
  (congrArg (fun w : ℕ => ¬ IsSquare ((u ^ 2 + 176) * (w ^ 2 + 176)))
    (Nat.add_sub_of_le huv.le)).mp (composite_separation_gap (Nat.sub_pos_of_lt huv) hgap)

/-- After cancellation of the common factor 2, multiplying the ratio
by the square of its denominator gives the product of the parameters. -/
theorem composite_ratio_square {a b : ℕ} (hb : 0 < b)
    (hs : IsSquare ((2 * (a : ℚ)) / (2 * (b : ℚ)))) : IsSquare (a * b) :=
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have he : (2 * (a : ℚ)) / (2 * (b : ℚ)) * (b * (b : ℚ)) = ((a * b : ℕ) : ℚ) := by
    rw [mul_div_mul_left _ _ two_ne_zero, ← mul_assoc, div_mul_cancel₀ _ hb', Nat.cast_mul]
  Rat.isSquare_natCast_iff.mp ((congrArg IsSquare he).mp (hs.mul (IsSquare.mul_self _)))

/-- Every block of the indicated form gives `N` pairwise distinct rational
square classes of squared step lengths. -/
theorem composite_separation (N : ℕ) :
    ∀ i j : ℕ, i < N → j < N → i ≠ j →
      ¬ IsSquare ((2 * (compositeParameter (10 * N + i) : ℚ)) /
        (2 * (compositeParameter (10 * N + j) : ℚ))) :=
  fun i j hi hj hij hs =>
    have hb : 0 < compositeParameter (10 * N + j) := Nat.add_pos_right _ (by decide : 0 < 176)
    have hprod := composite_ratio_square hb hs
    (lt_or_gt_of_ne hij).elim
      (fun h => composite_block_product h hj hprod)
      (fun h => composite_block_product h hi ((congrArg IsSquare (mul_comm _ _)).mp hprod))

end PlanarCycles
