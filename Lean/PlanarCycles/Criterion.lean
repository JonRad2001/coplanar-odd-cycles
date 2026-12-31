import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Integer vector lists in a plane through the origin

Steps can be repeated. The length is the number of steps. A zero sum is
expressed by the three coordinate sums, and a plane by a nonzero normal.
-/

namespace PlanarCycles

structure Vec where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def dot (a b : Vec) : ℤ := a.x * b.x + a.y * b.y + a.z * b.z

def sq (a : Vec) : ℤ := dot a a

def minor (a b : Vec) : ℤ := a.x * b.y - a.y * b.x

def cross (a b : Vec) : Vec :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, minor a b⟩

def det (a b c : Vec) : ℤ := dot (cross a b) c

def total (f : Vec → ℤ) (L : List Vec) : ℤ := (L.map f).sum

def Closed (L : List Vec) : Prop :=
  total Vec.x L = 0 ∧ total Vec.y L = 0 ∧ total Vec.z L = 0

def Planar (L : List Vec) : Prop :=
  ∃ n : Vec, sq n ≠ 0 ∧ ∀ v ∈ L, dot n v = 0

structure Walk (t : ℕ) (L : List Vec) : Prop where
  odd : L.length % 2 = 1
  norm : ∀ v ∈ L, sq v = t
  closed : Closed L
  plane : Planar L

def ExistsWalk (t : ℕ) : Prop := ∃ L, Walk t L

/-- The minimum-length relation. It is false for every k if no walk exists. -/
def Minimum (t k : ℕ) : Prop :=
  (∃ L, Walk t L ∧ L.length = k) ∧ ∀ L, Walk t L → k ≤ L.length

def Par (v : Vec) (i j k : ℤ) : Prop :=
  v.x ≡ i [ZMOD 2] ∧ v.y ≡ j [ZMOD 2] ∧ v.z ≡ k [ZMOD 2]

structure Triple (t : ℕ) (a b c : Vec) : Prop where
  na : sq a = t
  nb : sq b = t
  nc : sq c = t
  pa : Par a 0 1 1
  pb : Par b 1 0 1
  pc : Par c 1 1 0
  dep : det a b c = 0

theorem dot_comm (a b : Vec) : dot a b = dot b a :=
  by
    unfold dot
    ring

theorem cross_sq (a b : Vec) : sq (cross a b) = sq a * sq b - dot a b ^ 2 :=
  by
    simp only [sq, dot, cross, minor]
    ring

theorem cross_left (a b : Vec) : dot (cross a b) a = 0 :=
  by
    simp only [dot, cross, minor]
    ring

theorem cross_right (a b : Vec) : dot (cross a b) b = 0 :=
  by
    simp only [dot, cross, minor]
    ring

theorem det_plane {n a b c : Vec} (hn : sq n ≠ 0)
    (ha : dot n a = 0) (hb : dot n b = 0) (hc : dot n c = 0) :
    det a b c = 0 :=
  (mul_eq_zero.mp (show sq n * det a b c = 0 by
    simp only [det, sq, cross, minor, dot] at *
    linear_combination
        (n.x * (b.y * c.z - b.z * c.y) + n.y * (b.z * c.x - b.x * c.z) +
          n.z * (b.x * c.y - b.y * c.x)) * ha +
        (n.x * (c.y * a.z - c.z * a.y) + n.y * (c.z * a.x - c.x * a.z) +
          n.z * (c.x * a.y - c.y * a.x)) * hb +
        (n.x * (a.y * b.z - a.z * b.y) + n.y * (a.z * b.x - a.x * b.z) +
          n.z * (a.x * b.y - a.y * b.x)) * hc)).resolve_left hn

theorem par_dot {a b : Vec} {i j k r s u : ℤ}
    (h : Par a i j k) (g : Par b r s u) :
    dot a b ≡ i * r + j * s + k * u [ZMOD 2] :=
  ((h.1.mul g.1).add (h.2.1.mul g.2.1)).add (h.2.2.mul g.2.2)

theorem par_minor {a b : Vec} {i j k r s u : ℤ}
    (h : Par a i j k) (g : Par b r s u) :
    minor a b ≡ i * s - j * r [ZMOD 2] :=
  (h.1.mul g.2.1).sub (h.2.1.mul g.1)

theorem Triple.ab {t : ℕ} {a b c : Vec} (h : Triple t a b c) :
    minor a b % 2 = 1 := (par_minor h.pa h.pb).trans (by decide : _ ≡ 1 [ZMOD 2])

theorem Triple.bc {t : ℕ} {a b c : Vec} (h : Triple t a b c) :
    minor b c % 2 = 1 := (par_minor h.pb h.pc).trans (by decide : _ ≡ 1 [ZMOD 2])

theorem Triple.ca {t : ℕ} {a b c : Vec} (h : Triple t a b c) :
    minor c a % 2 = 1 := (par_minor h.pc h.pa).trans (by decide : _ ≡ 1 [ZMOD 2])

theorem sq_pos_minor {a b : Vec} (h : minor a b % 2 = 1) : 0 < sq (cross a b) :=
  have hz : minor a b ≠ 0 := by omega
  show 0 < (cross a b).x * (cross a b).x + (cross a b).y * (cross a b).y +
      minor a b * minor a b from
    add_pos_of_nonneg_of_pos (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (mul_self_pos.mpr hz)

/-!
# An exact three-vector criterion and a constructive length bound

The three signed multiplicities are the oriented two-by-two minors of
the first two rows of the matrix with columns a, b and c.
-/

theorem square_mod_four (x : ℤ) : x * x % 4 = x % 2 := by
  rw [Int.mul_emod]
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h|h|h|h <;>
    rw [h] <;> omega

theorem parity_weight {t : ℕ} (ht : t % 4 = 2) {v : Vec} (hv : sq v = t) :
    v.x % 2 + v.y % 2 + v.z % 2 = 2 := by
  unfold sq dot at hv
  have hx := square_mod_four v.x
  have hy := square_mod_four v.y
  have hz := square_mod_four v.z
  omega

theorem total_odd (f : Vec → ℤ) (L : List Vec) (h : ∀ v ∈ L, f v % 2 = 1) :
    total f L % 2 = (L.length : ℤ) % 2 := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    have hv := h v List.mem_cons_self
    have hl := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    change (f v + total f L) % 2 = ((L.length + 1 : ℕ) : ℤ) % 2
    omega

theorem even_entry {L : List Vec} (ho : L.length % 2 = 1) (f : Vec → ℤ)
    (hs : total f L = 0) : ∃ v ∈ L, f v % 2 = 0 := by
  by_contra hn
  have hh := total_odd f L (fun v hv => by
    have h : f v % 2 ≠ 0 := fun h0 => hn ⟨v, hv, h0⟩
    omega)
  omega

/-- All representatives can be taken from the given list. -/
theorem representatives {t : ℕ} (ht : t % 4 = 2) {L : List Vec} (h : Walk t L) :
    ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L, Triple t a b c := by
  obtain ⟨a, ha, xa⟩ := even_entry h.odd Vec.x h.closed.1
  obtain ⟨b, hb, yb⟩ := even_entry h.odd Vec.y h.closed.2.1
  obtain ⟨c, hc, zc⟩ := even_entry h.odd Vec.z h.closed.2.2
  obtain ⟨n, hn, perp⟩ := h.plane
  have wa := parity_weight ht (h.norm a ha)
  have wb := parity_weight ht (h.norm b hb)
  have wc := parity_weight ht (h.norm c hc)
  exact ⟨a, ha, b, hb, c, hc, h.norm a ha, h.norm b hb, h.norm c hc,
    ⟨xa, by unfold Int.ModEq; omega, by unfold Int.ModEq; omega⟩,
    ⟨by unfold Int.ModEq; omega, yb, by unfold Int.ModEq; omega⟩,
    ⟨by unfold Int.ModEq; omega, by unfold Int.ModEq; omega, zc⟩,
    det_plane hn (perp a ha) (perp b hb) (perp c hc)⟩

def opposite (v : Vec) : Vec := ⟨-v.x, -v.y, -v.z⟩

def copies (k : ℤ) (v : Vec) : List Vec :=
  List.replicate k.natAbs (if k < 0 then opposite v else v)

def construct (a b c : Vec) : List Vec :=
  copies (minor b c) a ++ copies (minor c a) b ++ copies (minor a b) c

theorem total_copies (f : Vec → ℤ) (hf : ∀ v, f (opposite v) = -f v)
    (k : ℤ) (v : Vec) : total f (copies k v) = k * f v := by
  rw [total, copies, List.map_replicate, List.sum_replicate_int]
  split
  · rw [hf, show (k.natAbs : ℤ) = -k by omega, neg_mul_neg]
  · rw [show (k.natAbs : ℤ) = k by omega]

theorem total_append (f : Vec → ℤ) (A B : List Vec) :
    total f (A ++ B) = total f A + total f B := by
  simp only [total, List.map_append, List.sum_append_int]

theorem total_construct (f : Vec → ℤ) (hf : ∀ v, f (opposite v) = -f v)
    (a b c : Vec) : total f (construct a b c) =
      minor b c * f a + minor c a * f b + minor a b * f c := by
  simp only [construct, total_append, total_copies f hf]

theorem construct_closed {a b c : Vec} (hd : det a b c = 0) :
    Closed (construct a b c) := by
  unfold Closed
  rw [total_construct Vec.x (fun _ => rfl), total_construct Vec.y (fun _ => rfl),
    total_construct Vec.z (fun _ => rfl)]
  simp only [det, dot, cross, minor] at hd ⊢
  exact ⟨by ring, by ring, by linear_combination hd⟩

theorem copy_step {v w n : Vec} {k : ℤ} {t : ℕ} (hv : sq v = t)
    (hn : dot n v = 0) (hw : w ∈ copies k v) : sq w = t ∧ dot n w = 0 := by
  rw [(List.mem_replicate.mp hw).2]
  split
  · simp only [sq, dot, opposite, neg_mul_neg] at *
    exact ⟨hv, by rw [mul_neg, mul_neg, mul_neg, ← neg_add, ← neg_add, hn, neg_zero]⟩
  · exact ⟨hv, hn⟩

theorem construct_steps {a b c : Vec} {t : ℕ} (h : Triple t a b c)
    (v : Vec) (hv : v ∈ construct a b c) : sq v = t ∧ dot (cross a b) v = 0 := by
  simp only [construct, List.mem_append] at hv
  rcases hv with (ha|hb)|hc
  · exact copy_step h.na (cross_left a b) ha
  · exact copy_step h.nb (cross_right a b) hb
  · exact copy_step h.nc h.dep hc

theorem construct_length (a b c : Vec) :
    (construct a b c).length =
      (minor b c).natAbs + (minor c a).natAbs + (minor a b).natAbs := by
  simp only [construct, copies, List.length_append, List.length_replicate]

theorem construct_walk {a b c : Vec} {t : ℕ} (h : Triple t a b c) :
    Walk t (construct a b c) :=
  ⟨by rw [construct_length]; have := h.ab; have := h.bc; have := h.ca; omega,
   fun v hv => (construct_steps h v hv).1, construct_closed h.dep,
   ⟨cross a b, (sq_pos_minor h.ab).ne', fun v hv => (construct_steps h v hv).2⟩⟩

theorem minor_bound {a b : Vec} {t : ℕ} (ha : sq a = t) (hb : sq b = t) :
    (minor a b).natAbs ≤ t := by
  have h : -(t : ℤ) ≤ minor a b ∧ minor a b ≤ (t : ℤ) := by
    unfold sq dot at ha hb
    unfold minor
    constructor
    · nlinarith only [ha, hb, sq_nonneg (a.x + b.y), sq_nonneg (a.y - b.x),
        sq_nonneg a.z, sq_nonneg b.z]
    · nlinarith only [ha, hb, sq_nonneg (a.x - b.y), sq_nonneg (a.y + b.x),
        sq_nonneg a.z, sq_nonneg b.z]
  omega

theorem construct_bound {a b c : Vec} {t : ℕ} (h : Triple t a b c) :
    (construct a b c).length ≤ 3 * t := by
  rw [construct_length]
  have hb := minor_bound h.nb h.nc
  have hc := minor_bound h.nc h.na
  have ha := minor_bound h.na h.nb
  omega

theorem criterion {t : ℕ} (ht : t % 4 = 2) :
    ExistsWalk t ↔ ∃ a b c, Triple t a b c := by
  constructor
  · rintro ⟨L, h⟩
    obtain ⟨a, _, b, _, c, _, habc⟩ := representatives ht h
    exact ⟨a, b, c, habc⟩
  · rintro ⟨a, b, c, h⟩
    exact ⟨construct a b c, construct_walk h⟩

theorem bounded_criterion {t : ℕ} (ht : t % 4 = 2) :
    ExistsWalk t ↔ ∃ L, Walk t L ∧ L.length ≤ 3 * t := by
  constructor
  · intro h
    obtain ⟨a, b, c, h'⟩ := (criterion ht).mp h
    exact ⟨construct a b c, construct_walk h', construct_bound h'⟩
  · rintro ⟨L, h, _⟩
    exact ⟨L, h⟩

/-! # Gram determinant and its two-dimensional specialization -/

theorem gram (a b c : Vec) : det a b c ^ 2 =
    sq a * sq b * sq c + 2 * dot a b * dot b c * dot c a -
      (sq a * dot b c ^ 2 + sq b * dot c a ^ 2 + sq c * dot a b ^ 2) := by
  simp only [det, cross, minor, sq, dot]
  ring

theorem gram_plane {n a v : Vec} (ha : dot n a = 0) (hv : dot n v = 0) :
    det n a v ^ 2 = sq n * (sq a * sq v - dot a v ^ 2) := by
  rw [gram, ha, dot_comm v n, hv]
  ring

theorem triple_gram {t : ℕ} {a b c : Vec} (h : Triple t a b c) :
    (t : ℤ) ^ 3 + 2 * dot a b * dot b c * dot c a =
      t * (dot a b ^ 2 + dot b c ^ 2 + dot c a ^ 2) := by
  have he := gram a b c
  rw [h.dep, h.na, h.nb, h.nc] at he
  linear_combination -he

end PlanarCycles
