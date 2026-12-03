/- Adapted from LOT o169, branch x0621, file Witness/PencilGeometry.lean. -/
import Submission.Obl.br3_rw_degree_controlled_collision_localization.ZoomGeometry

/-!
# Zoomed pencils through one source point

For a point `x` of the source cell `i` (side `a`) and lines incident to it at
width `ρ`, the cell zoom `lineZoom a i` of x0619's `ZoomGeometry` is controlled
by the slope difference alone, up to the additive zoomed width. We also fix
the zoom classes: floor cells of width `w` of the zoomed line parameters.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open Submission.Obl.br3_rw_degree_controlled_collision_localization

theorem abs_sub_zero_le_dist (x y : Plane) : |x 0 - y 0| ≤ dist x y :=
  Submission.Lib.BR3TwoSided.Cells.abs_coord0_le_dist x y

theorem abs_sub_one_le_dist (x y : Plane) : |x 1 - y 1| ≤ dist x y :=
  Submission.Lib.BR3TwoSided.Cells.abs_coord1_le_dist x y

/-- The zoom class of a line: floor cells of width `w` of its zoomed slope and
zoomed intercept. -/
noncomputable def klass (a w : ℝ) (i : Fin 2 → ℤ) (l : Plane) : ℤ × ℤ :=
  (⌊lineZoom a i l 0 / w⌋, ⌊lineZoom a i l 1 / w⌋)

theorem cell_offset {a : ℝ} {i : Fin 2 → ℤ} {x : Plane}
    (hx : pointTag a x = i) : 0 ≤ x 0 / a - (i 0 : ℝ) ∧ x 0 / a - (i 0 : ℝ) < 1 := by
  have h0 : ⌊x 0 / a⌋ = i 0 := congrFun hx 0
  constructor
  · have := Int.floor_le (x 0 / a)
    rw [h0] at this
    linarith
  · have := Int.lt_floor_add_one (x 0 / a)
    rw [h0] at this
    linarith

theorem lineZoom_zero_sub (a : ℝ) (i : Fin 2 → ℤ) (l l' : Plane) :
    lineZoom a i l 0 - lineZoom a i l' 0 = (l 0 - l' 0) / 2 := by
  rw [lineZoom_zero, lineZoom_zero]
  ring

/-- Zoomed intercepts of two lines through one source point differ by at most
a quarter of the slope difference plus the zoomed width. -/
theorem lineZoom_one_sub_le {ρ a : ℝ} (ha : 0 < a) {i : Fin 2 → ℤ} {x l l' : Plane}
    (hx : pointTag a x = i)
    (hl : |x 1 - l 0 * x 0 - l 1| ≤ ρ) (hl' : |x 1 - l' 0 * x 0 - l' 1| ≤ ρ) :
    |lineZoom a i l 1 - lineZoom a i l' 1| ≤ (|l 0 - l' 0| + 2 * ρ / a) / 4 := by
  obtain ⟨hlo, hhi⟩ := cell_offset hx
  have heq : lineZoom a i l 1 - lineZoom a i l' 1 =
      ((l 0 - l' 0) * ((i 0 : ℝ) - x 0 / a) +
        ((x 1 - l' 0 * x 0 - l' 1) - (x 1 - l 0 * x 0 - l 1)) / a) / 4 := by
    rw [lineZoom_one, lineZoom_one]
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hoff : |(i 0 : ℝ) - x 0 / a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have h1 : |(l 0 - l' 0) * ((i 0 : ℝ) - x 0 / a)| ≤ |l 0 - l' 0| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hoff
  have h2 : |((x 1 - l' 0 * x 0 - l' 1) - (x 1 - l 0 * x 0 - l 1)) / a| ≤ 2 * ρ / a := by
    rw [abs_div, abs_of_pos ha]
    apply div_le_div_of_nonneg_right _ ha.le
    calc
      _ ≤ |x 1 - l' 0 * x 0 - l' 1| + |x 1 - l 0 * x 0 - l 1| := abs_sub _ _
      _ ≤ 2 * ρ := by linarith
  have h3 := abs_add_le ((l 0 - l' 0) * ((i 0 : ℝ) - x 0 / a))
    (((x 1 - l' 0 * x 0 - l' 1) - (x 1 - l 0 * x 0 - l 1)) / a)
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 4)
  linarith

/-- Zoomed lines through one source point are coarsely Lipschitz in the source
lines, with constant `3/4` and additive error the zoomed width. -/
theorem lineZoom_dist_le {ρ a : ℝ} (ha : 0 < a) {i : Fin 2 → ℤ} {x l l' : Plane}
    (hx : pointTag a x = i)
    (hl : |x 1 - l 0 * x 0 - l 1| ≤ ρ) (hl' : |x 1 - l' 0 * x 0 - l' 1| ≤ ρ) :
    dist (lineZoom a i l) (lineZoom a i l') ≤ 3 / 4 * dist l l' + ρ / (2 * a) := by
  have h0 := lineZoom_zero_sub a i l l'
  have h1 := lineZoom_one_sub_le ha hx hl hl'
  have hd := Submission.Lib.BR3Incidence.plane_dist_le (lineZoom a i l) (lineZoom a i l')
  have hs := abs_sub_zero_le_dist l l'
  have habs : |lineZoom a i l 0 - lineZoom a i l' 0| = |l 0 - l' 0| / 2 := by
    rw [h0, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hρa : 2 * ρ / a / 4 = ρ / (2 * a) := by field_simp; ring
  calc
    _ ≤ |l 0 - l' 0| / 2 + (|l 0 - l' 0| + 2 * ρ / a) / 4 := by linarith
    _ = 3 / 4 * |l 0 - l' 0| + 2 * ρ / a / 4 := by ring
    _ ≤ 3 / 4 * dist l l' + ρ / (2 * a) := by rw [hρa]; linarith

/-- Conversely, source lines through one bounded point are controlled by their
zoomed slope difference. -/
theorem dist_le_of_lineZoom {ρ a : ℝ} {i : Fin 2 → ℤ} {x l l' : Plane}
    (hx0 : |x 0| ≤ 1)
    (hl : |x 1 - l 0 * x 0 - l 1| ≤ ρ) (hl' : |x 1 - l' 0 * x 0 - l' 1| ≤ ρ) :
    dist l l' ≤ 4 * |lineZoom a i l 0 - lineZoom a i l' 0| + 2 * ρ := by
  have hd := Submission.Lib.BR3Incidence.plane_dist_le l l'
  have h0 : |lineZoom a i l 0 - lineZoom a i l' 0| = |l 0 - l' 0| / 2 := by
    rw [lineZoom_zero_sub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |l 1 - l' 1| ≤ |l 0 - l' 0| + 2 * ρ := by
    have heq : l 1 - l' 1 = -((l 0 - l' 0) * x 0) +
        ((x 1 - l' 0 * x 0 - l' 1) - (x 1 - l 0 * x 0 - l 1)) := by ring
    rw [heq]
    calc
      _ ≤ |-((l 0 - l' 0) * x 0)| +
          |(x 1 - l' 0 * x 0 - l' 1) - (x 1 - l 0 * x 0 - l 1)| := abs_add_le _ _
      _ ≤ |l 0 - l' 0| + 2 * ρ := by
        rw [abs_neg, abs_mul]
        have hm : |l 0 - l' 0| * |x 0| ≤ |l 0 - l' 0| :=
          mul_le_of_le_one_right (abs_nonneg _) hx0
        have hs : |(x 1 - l' 0 * x 0 - l' 1) - (x 1 - l 0 * x 0 - l 1)| ≤ 2 * ρ := by
          calc
            _ ≤ |x 1 - l' 0 * x 0 - l' 1| + |x 1 - l 0 * x 0 - l 1| := abs_sub _ _
            _ ≤ 2 * ρ := by linarith
        linarith
  rw [h0]
  linarith

theorem abs_sub_lt_of_floor_eq {w u v : ℝ} (hw : 0 < w) (h : ⌊u / w⌋ = ⌊v / w⌋) :
    |u - v| < w :=
  Submission.Lib.BR3TwoSided.Cells.abs_sub_lt_of_floor_div_eq hw h

/-- A representative of the same zoom class keeps a zoomed point incident at a
width enlarged by `3w/2`. -/
theorem incident_of_klass_eq {ρ a w : ℝ} (ha : 0 < a) (hw : 0 < w)
    {i : Fin 2 → ℤ} {x l r : Plane} (hx : pointTag a x = i)
    (hl : |x 1 - l 0 * x 0 - l 1| ≤ ρ) (hcl : klass a w i r = klass a w i l) :
    |pointZoom a i x 1 - lineZoom a i r 0 * pointZoom a i x 0 - lineZoom a i r 1| ≤
      ρ / (4 * a) + 3 / 2 * w := by
  have hinc := zoom_incident ha i hl
  have hsupp := pointZoom_support ha hx
  have h0 : |lineZoom a i r 0 - lineZoom a i l 0| < w :=
    abs_sub_lt_of_floor_eq hw (congrArg Prod.fst hcl)
  have h1 : |lineZoom a i r 1 - lineZoom a i l 1| < w :=
    abs_sub_lt_of_floor_eq hw (congrArg Prod.snd hcl)
  have hX0 : 0 ≤ pointZoom a i x 0 := hsupp.1.1
  have hX0' : pointZoom a i x 0 ≤ 1 / 2 := hsupp.1.2
  have heq : pointZoom a i x 1 - lineZoom a i r 0 * pointZoom a i x 0 - lineZoom a i r 1 =
      (pointZoom a i x 1 - lineZoom a i l 0 * pointZoom a i x 0 - lineZoom a i l 1) -
        (lineZoom a i r 0 - lineZoom a i l 0) * pointZoom a i x 0 -
        (lineZoom a i r 1 - lineZoom a i l 1) := by ring
  rw [heq]
  have hm : |(lineZoom a i r 0 - lineZoom a i l 0) * pointZoom a i x 0| ≤ w / 2 := by
    rw [abs_mul, abs_of_nonneg hX0]
    nlinarith [abs_nonneg (lineZoom a i r 0 - lineZoom a i l 0)]
  calc
    _ ≤ |(pointZoom a i x 1 - lineZoom a i l 0 * pointZoom a i x 0 - lineZoom a i l 1) -
          (lineZoom a i r 0 - lineZoom a i l 0) * pointZoom a i x 0| +
        |lineZoom a i r 1 - lineZoom a i l 1| := abs_sub _ _
    _ ≤ (|pointZoom a i x 1 - lineZoom a i l 0 * pointZoom a i x 0 - lineZoom a i l 1| +
          |(lineZoom a i r 0 - lineZoom a i l 0) * pointZoom a i x 0|) +
        |lineZoom a i r 1 - lineZoom a i l 1| := by
      gcongr
      exact abs_sub _ _
    _ ≤ ρ / (4 * a) + 3 / 2 * w := by linarith

/-- Zoomed lines whose classes lie in columns at least `5` apart are separated
by `4w`. -/
theorem dist_of_klass_columns {a w : ℝ} (hw : 0 < w) {i : Fin 2 → ℤ} {r r' : Plane}
    (hcol : 5 ≤ |(klass a w i r).1 - (klass a w i r').1|) :
    4 * w ≤ dist (lineZoom a i r) (lineZoom a i r') := by
  have hd := abs_sub_zero_le_dist (lineZoom a i r) (lineZoom a i r')
  set u := lineZoom a i r 0
  set v := lineZoom a i r' 0
  have h1 := Int.floor_le (u / w)
  have h2 := Int.lt_floor_add_one (u / w)
  have h3 := Int.floor_le (v / w)
  have h4 := Int.lt_floor_add_one (v / w)
  change 5 ≤ |⌊u / w⌋ - ⌊v / w⌋| at hcol
  have hcol' : (5 : ℝ) ≤ |((⌊u / w⌋ - ⌊v / w⌋ : ℤ) : ℝ)| := by exact_mod_cast hcol
  push_cast at hcol'
  have hq : 4 ≤ |u / w - v / w| := by
    rcases le_abs'.mp hcol' with h | h
    · rw [le_abs']
      left
      linarith
    · rw [le_abs']
      right
      linarith
  have heq : u - v = w * (u / w - v / w) := by field_simp
  have hmain : 4 * w ≤ |u - v| := by
    rw [heq, abs_mul, abs_of_pos hw]
    nlinarith
  linarith

/-- The final slope tag at the zoomed width is the source slope tag at the
relative precision. -/
theorem slopeTag_lineZoom {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (i : Fin 2 → ℤ) (l : Plane) :
    slopeTag (ρ / (2 * a)) (lineZoom a i l) = slopeTag (ρ / a) l := by
  change ⌊lineZoom a i l 0 / (ρ / (2 * a))⌋ = ⌊l 0 / (ρ / a)⌋
  rw [lineZoom_zero]
  congr 1
  field_simp

/-- Through one source point, two lines in the same zoomed slope column have
zoomed intercept classes at most `5` apart, when the class width is an eighth
of the final width. -/
theorem klass_snd_close {ρ a w : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hw : w = ρ / (8 * a))
    {i : Fin 2 → ℤ} {x l l' : Plane} (hx : pointTag a x = i)
    (hl : |x 1 - l 0 * x 0 - l 1| ≤ ρ) (hl' : |x 1 - l' 0 * x 0 - l' 1| ≤ ρ)
    (hcol : (klass a w i l).1 = (klass a w i l').1) :
    |(klass a w i l).2 - (klass a w i l').2| ≤ 5 := by
  have hw0 : 0 < w := by rw [hw]; positivity
  have h0 : |lineZoom a i l 0 - lineZoom a i l' 0| < w :=
    abs_sub_lt_of_floor_eq hw0 hcol
  have hs : |l 0 - l' 0| < 2 * w := by
    rw [lineZoom_zero_sub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h0
    linarith
  have h1 := lineZoom_one_sub_le ha hx hl hl'
  have hρw : 2 * ρ / a = 16 * w := by rw [hw]; field_simp; ring
  rw [hρw] at h1
  have hint : |lineZoom a i l 1 - lineZoom a i l' 1| < (9 / 2) * w := by
    have : (|l 0 - l' 0| + 16 * w) / 4 < (2 * w + 16 * w) / 4 := by linarith
    linarith
  set u := lineZoom a i l 1
  set v := lineZoom a i l' 1
  have hq : |u / w - v / w| < 9 / 2 := by
    have heq : u / w - v / w = (u - v) / w := by field_simp
    rw [heq, abs_div, abs_of_pos hw0, div_lt_iff₀ hw0]
    linarith
  change |⌊u / w⌋ - ⌊v / w⌋| ≤ 5
  have h1 := Int.floor_le (u / w)
  have h2 := Int.lt_floor_add_one (u / w)
  have h3 := Int.floor_le (v / w)
  have h4 := Int.lt_floor_add_one (v / w)
  rw [abs_lt] at hq
  have hlt : ((⌊u / w⌋ - ⌊v / w⌋ : ℤ) : ℝ) < 6 := by push_cast; linarith
  have hgt : (-6 : ℝ) < ((⌊u / w⌋ - ⌊v / w⌋ : ℤ) : ℝ) := by push_cast; linarith
  have hlt' : ⌊u / w⌋ - ⌊v / w⌋ < 6 := by exact_mod_cast hlt
  have hgt' : -6 < ⌊u / w⌋ - ⌊v / w⌋ := by exact_mod_cast hgt
  rw [abs_le]
  constructor <;> omega

end Submission.Obl.br3_rw_degree_controlled_collision_localization
