import PlanarCycles.CompositeBound
import PlanarCycles.PrimeFormula
import PlanarCycles.PrimeExamples

/-!
# Two exact minima beyond the prime hypothesis

At both composite inputs `5 * P` the expression from Theorem C gives seven.
A finite scan excludes shorter rational walks than the exhibited frame.
The very same frame attains the integral minimum after scaling by `c`.
Neither certificate requires a primality test for `P`.
-/

namespace PlanarCycles

/-- A frame supplies both upper bounds. The obstruction at five forces an
eligible prime above seven, so it suffices to scan below the frame length.
Dividing any competing integral walk by `c` transfers the rational bound. -/
theorem composite_minimum_of_frame {P s c : ℕ} {n e : Vec}
    (hP : P % 210 = 37) (hf : Frame s c (10 * P) n e) (hc : 0 < c)
    (test : ∀ q : Fin (s + 2 * c), 7 < q.val → q.val.Prime →
      negSquareScan q.val (10 * P) = false) :
    min (a (5 * P) 3) (max (a (5 * P) 5) (a (5 * P) 7)) = (7 : WithTop ℕ) ∧
    QMinimum (10 * P) (s + 2 * c) ∧ Minimum (c ^ 2 * (10 * P)) (s + 2 * c) := by
  have ha : 5 * P % 1050 = 185 := by omega
  have hformula := (prime_formula_eq_iff (p := 5 * P) (k := 7)).mpr
    (fun k => (composite_threshold (k := k) ha).symm)
  have lower {L : List QVec} (hL : QWalk (10 * P) L) : s + 2 * c ≤ L.length := by
    apply Nat.le_of_pred_lt
    refine composite_bound hP (fun q hq h7 hle hs => ?_) hL
    have hlt : q < s + 2 * c := hle.trans_lt (Nat.pred_lt (by omega : s + 2 * c ≠ 0))
    exact (Bool.eq_false_iff.mp (test ⟨q, hlt⟩ h7 hq)) ((negSquareScan_iff hq).mpr hs)
  have hw := frame_walk hf
  have hl := frame_length s c n e
  refine ⟨hformula.symm, ⟨⟨_, (rational_walk_iff hc).mpr hw, (List.length_map _).trans hl⟩,
    fun _ => lower⟩, ⟨_, hw, hl⟩, ?_⟩
  intro L hL
  exact (lower ((rational_walk_iff hc).mpr hL)).trans_eq (List.length_map _)

/-- Nine copies of the first step and five of each side give nineteen steps. -/
theorem composite_minimum_19 :
    min (a (5 * 63667) 3) (max (a (5 * 63667) 5) (a (5 * 63667) 7)) = (7 : WithTop ℕ) ∧
    QMinimum 636670 19 ∧ Minimum (5 ^ 2 * 636670) 19 := by
  have hf : Frame 9 5 636670 ⟨1, 3, 3⟩ ⟨39, -570, 557⟩ :=
    ⟨by decide, by decide, by decide, by decide, ⟨by decide, by decide, by decide⟩,
      by decide, by decide⟩
  exact composite_minimum_of_frame (P := 63667) rfl hf (by decide) (by decide +kernel)

/-- Twenty-nine copies of the first step and fifteen of each side give fifty-nine steps. -/
theorem composite_minimum_59 :
    min (a (5 * 25777747) 3) (max (a (5 * 25777747) 5) (a (5 * 25777747) 7)) = (7 : WithTop ℕ) ∧
    QMinimum 257777470 59 ∧ Minimum (15 ^ 2 * 257777470) 59 := by
  have hf : Frame 29 15 257777470 ⟨1, 3, 7⟩ ⟨15909, -305, -2142⟩ :=
    ⟨by decide, by decide, by decide, by decide, ⟨by decide, by decide, by decide⟩,
      by decide, by decide⟩
  exact composite_minimum_of_frame (P := 25777747) rfl hf (by decide) (by decide +kernel)

end PlanarCycles
