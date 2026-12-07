import Mathlib
import Submission.Lib.BR3Incidence
import Submission.Lib.BR3HighLow

/-!
# Tube charts of coarse line cells

A coarse line cell is a box of side `w = 1/B` in the (slope, intercept) chart;
its lines lie within `w` of the base line `y = a x + b` at its corner.  The
tube chart keeps the abscissa of a point and divides its vertical offset from
the base line by `σ`; lines are recentred at `(a, b)` and dilated by `1/σ`.
The incidence residual is divided by `σ` exactly and line distances are
divided by `σ`.  Points of the chart need not be separated: chart points
closer than `r` share every cell line at a slightly larger width.

With `σ = 3/B`, the configuration inside one occupied cell, in its chart at
the scale `ρ B / 3`, satisfies every condition of the incidence predicate
`Config` of the frozen statements except the point ball bound
(`chart_config`); its line union injects into the lines of the cell
(`chart_union_card_le`).  Lines split exactly over their occupied cells, so a
bound valid for all configurations at the chart scale gives the tube
two-scale inequality `tube_two_scale`.  `representative_count` and
`incidenceCount_chart` prepare the planar high-low inequality inside a cell.

Adapted from: here:o034

The packing lemmas (`packingCell`, `separated_rectangle_card`,
`coordinate_dist_le`, `separated_ball_card`) come from accepted o034
(`Submission/Obl/br3_discrete_high_low/Packing.lean`).  Everything else is
session x0533's own code from its o145 branch (modules TubeRescale,
TubeCells, TubeDecomposition, TubeConfig, TubeSpread, TubeUniform), and
`Config.toConfiguration` follows x0560's `Config.lean` on o145.
-/

namespace Submission.Lib.BR3TubeChart

open Finset
open Submission.Lib.BR3Incidence (plane_dist_sq plane_dist_le)
open Submission.Lib.BR3HighLow (incidenceCount)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

section Packing
-- Adapted from here:o034, Submission/Obl/br3_discrete_high_low/Packing.lean.

/-- A square grid at one quarter of the separation scale. -/
noncomputable def packingCell (ρ : ℝ) (x : Plane) : ℤ × ℤ :=
  (⌊4 * x 0 / ρ⌋, ⌊4 * x 1 / ρ⌋)

theorem packingCell_injective {ρ : ℝ} (hρ : 0 < ρ) (S : Finset Plane)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y) :
    Set.InjOn (packingCell ρ) (S : Set Plane) := by
  intro x hx y hy hc
  by_contra hne
  have h₀ := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst hc)
  have h₁ := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd hc)
  have hclose (i : Fin 2)
      (h : |4 * x i / ρ - 4 * y i / ρ| < 1) : |x i - y i| < ρ / 4 := by
    have heq : 4 * x i / ρ - 4 * y i / ρ = (4 / ρ) * (x i - y i) := by ring
    rw [heq, abs_mul, abs_of_pos (div_pos (by norm_num) hρ)] at h
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    have hh := (mul_lt_mul_iff_right₀ hρ).mpr h
    field_simp at hh
    nlinarith
  have h0 := hclose 0 h₀
  have h1 := hclose 1 h₁
  have hd := plane_dist_le x y
  have hs := hsep x hx y hy hne
  linarith

theorem cast_card_Icc_floor_le {a b : ℝ} (hab : a ≤ b) :
    ((Finset.Icc ⌊a⌋ ⌊b⌋).card : ℝ) ≤ b - a + 2 := by
  have hf : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab
  have hz : 0 ≤ ⌊b⌋ + 1 - ⌊a⌋ := by omega
  have hcast : ((⌊b⌋ + 1 - ⌊a⌋).toNat : ℝ) = ((⌊b⌋ + 1 - ⌊a⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hz
  rw [Int.card_Icc, hcast]
  push_cast
  have hlow := Int.lt_floor_add_one a
  have hhigh := Int.floor_le b
  linarith

theorem separated_rectangle_card {ρ a b c d : ℝ} (hρ : 0 < ρ)
    (hab : a ≤ b) (hcd : c ≤ d) (S : Finset Plane)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)
    (hbox : ∀ x ∈ S, a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d) :
    (S.card : ℝ) ≤ (4 * (b - a) / ρ + 2) * (4 * (d - c) / ρ + 2) := by
  classical
  let A : Finset ℤ := Finset.Icc ⌊4 * a / ρ⌋ ⌊4 * b / ρ⌋
  let B : Finset ℤ := Finset.Icc ⌊4 * c / ρ⌋ ⌊4 * d / ρ⌋
  have hsub : S.image (packingCell ρ) ⊆ A ×ˢ B := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ha, hb, hc, hd⟩ := hbox x hx
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨Int.floor_mono (by gcongr), Int.floor_mono (by gcongr)⟩
    · exact Finset.mem_Icc.mpr ⟨Int.floor_mono (by gcongr), Int.floor_mono (by gcongr)⟩
  have hcard : (S.card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
    have hh := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (packingCell_injective hρ S hsep),
      Finset.card_product] at hh
    exact_mod_cast hh
  have hA : (A.card : ℝ) ≤ 4 * (b - a) / ρ + 2 := by
    have hh := cast_card_Icc_floor_le (a := 4 * a / ρ) (b := 4 * b / ρ) (by gcongr)
    convert hh using 1 <;> ring
  have hB : (B.card : ℝ) ≤ 4 * (d - c) / ρ + 2 := by
    have hh := cast_card_Icc_floor_le (a := 4 * c / ρ) (b := 4 * d / ρ) (by gcongr)
    convert hh using 1 <;> ring
  exact hcard.trans (mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity))

theorem coordinate_dist_le (x z : Plane) (i : Fin 2) : |x i - z i| ≤ dist x z := by
  have hh := plane_dist_sq x z
  have h0 := sq_nonneg (x 0 - z 0)
  have h1 := sq_nonneg (x 1 - z 1)
  have hn := dist_nonneg (x := x) (y := z)
  fin_cases i
  · change |x 0 - z 0| ≤ dist x z
    nlinarith [sq_abs (x 0 - z 0), abs_nonneg (x 0 - z 0)]
  · change |x 1 - z 1| ≤ dist x z
    nlinarith [sq_abs (x 1 - z 1), abs_nonneg (x 1 - z 1)]

/-- Planar packing with an explicit constant, valid above the separation scale. -/
theorem separated_ball_card {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (S : Finset Plane) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)
    (z : Plane) :
    ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ 100 * (r / ρ) ^ 2 := by
  classical
  have hr : 0 < r := hρ.trans_le hρr
  have hsub : ∀ x ∈ S.filter (fun x => dist x z ≤ r),
      z 0 - r ≤ x 0 ∧ x 0 ≤ z 0 + r ∧ z 1 - r ≤ x 1 ∧ x 1 ≤ z 1 + r := by
    intro x hx
    have hd := (Finset.mem_filter.mp hx).2
    have h0 := abs_le.mp ((coordinate_dist_le x z 0).trans hd)
    have h1 := abs_le.mp ((coordinate_dist_le x z 1).trans hd)
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have hb := separated_rectangle_card hρ (by linarith : z 0 - r ≤ z 0 + r)
    (by linarith : z 1 - r ≤ z 1 + r) (S.filter (fun x => dist x z ≤ r))
    (fun x hx y hy hne => hsep x (Finset.mem_filter.mp hx).1 y
      (Finset.mem_filter.mp hy).1 hne) hsub
  have hratio : 1 ≤ r / ρ := (le_div_iff₀ hρ).mpr (by linarith)
  calc
    _ ≤ (8 * (r / ρ) + 2) ^ 2 := by convert hb using 1 <;> ring
    _ ≤ 100 * (r / ρ) ^ 2 := by nlinarith


end Packing




/-- Points in the chart of the tube with base line `y = a x + b` and transverse
scale `σ`. -/
noncomputable def pt (a b σ : ℝ) (x : Plane) : Plane :=
  !₂[x 0, (x 1 - a * x 0 - b) / σ]

/-- Lines in the chart of the tube: recentred at `(a,b)`, dilated by `1/σ`. -/
noncomputable def ln (a b σ : ℝ) (l : Plane) : Plane :=
  !₂[(l 0 - a) / σ, (l 1 - b) / σ]

@[simp] theorem pt_zero (a b σ : ℝ) (x : Plane) : pt a b σ x 0 = x 0 := by
  simp [pt]

@[simp] theorem pt_one (a b σ : ℝ) (x : Plane) :
    pt a b σ x 1 = (x 1 - a * x 0 - b) / σ := by
  simp [pt]

@[simp] theorem ln_zero (a b σ : ℝ) (l : Plane) : ln a b σ l 0 = (l 0 - a) / σ := by
  simp [ln]

@[simp] theorem ln_one (a b σ : ℝ) (l : Plane) : ln a b σ l 1 = (l 1 - b) / σ := by
  simp [ln]

/-- The incidence residual is divided by the transverse scale. -/
theorem residual_pt_ln {a b σ : ℝ} (hσ : σ ≠ 0) (x l : Plane) :
    pt a b σ x 1 - ln a b σ l 0 * pt a b σ x 0 - ln a b σ l 1 =
      (x 1 - l 0 * x 0 - l 1) / σ := by
  simp only [pt_zero, pt_one, ln_zero, ln_one]
  field_simp
  ring

/-- Line distances are divided by the transverse scale. -/
theorem dist_ln {a b σ : ℝ} (hσ : 0 < σ) (l l' : Plane) :
    dist (ln a b σ l) (ln a b σ l') = dist l l' / σ := by
  have h1 := plane_dist_sq (ln a b σ l) (ln a b σ l')
  have h2 := plane_dist_sq l l'
  simp only [ln_zero, ln_one] at h1
  have hsq : dist (ln a b σ l) (ln a b σ l') ^ 2 = (dist l l' / σ) ^ 2 := by
    rw [h1, div_pow, h2]
    field_simp
    ring
  have hA := dist_nonneg (x := ln a b σ l) (y := ln a b σ l')
  have hB : 0 ≤ dist l l' / σ := div_nonneg dist_nonneg hσ.le
  nlinarith [sq_nonneg (dist (ln a b σ l) (ln a b σ l') - dist l l' / σ),
    sq_nonneg (dist (ln a b σ l) (ln a b σ l') + dist l l' / σ)]

theorem ln_injective {a b σ : ℝ} (hσ : 0 < σ) : Function.Injective (ln a b σ) := by
  intro l l' h
  have := dist_ln (a := a) (b := b) hσ l l'
  rw [h, dist_self] at this
  have h0 : dist l l' = 0 := by
    have := this.symm
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h hσ.ne'
  exact dist_eq_zero.mp h0

/-- Separated lines stay separated at the rescaled width. -/
theorem ln_separated {a b σ ρ : ℝ} (hσ : 0 < σ) {l l' : Plane}
    (h : ρ ≤ dist l l') : ρ / σ ≤ dist (ln a b σ l) (ln a b σ l') := by
  rw [dist_ln hσ]
  exact div_le_div_of_nonneg_right h hσ.le

/-- A line of the cell lies in the unit box of the chart. -/
theorem ln_box {a b σ w : ℝ} (hσ : 0 < σ) (hw : w ≤ σ) {l : Plane}
    (h0 : |l 0 - a| ≤ w) (h1 : |l 1 - b| ≤ w) :
    |ln a b σ l 0| ≤ 1 ∧ |ln a b σ l 1| ≤ 1 := by
  simp only [ln_zero, ln_one, abs_div, abs_of_pos hσ]
  constructor
  · rw [div_le_one hσ]; linarith
  · rw [div_le_one hσ]; linarith

/-- The vertical offset of an incident point from the base line. -/
theorem offset_le_of_incident {a b w ρ : ℝ} {x l : Plane}
    (hx : |x 0| ≤ 1) (h0 : |l 0 - a| ≤ w) (h1 : |l 1 - b| ≤ w)
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |x 1 - a * x 0 - b| ≤ ρ + 2 * w := by
  have hw : 0 ≤ w := (abs_nonneg _).trans h0
  have hprod : |(l 0 - a) * x 0| ≤ w := by
    rw [abs_mul]
    calc |l 0 - a| * |x 0| ≤ w * 1 :=
          mul_le_mul h0 hx (abs_nonneg _) hw
      _ = w := mul_one w
  have hsplit : x 1 - a * x 0 - b =
      (x 1 - l 0 * x 0 - l 1) + (l 0 - a) * x 0 + (l 1 - b) := by ring
  rw [hsplit]
  calc |(x 1 - l 0 * x 0 - l 1) + (l 0 - a) * x 0 + (l 1 - b)|
      ≤ |(x 1 - l 0 * x 0 - l 1) + (l 0 - a) * x 0| + |l 1 - b| := abs_add_le _ _
    _ ≤ |x 1 - l 0 * x 0 - l 1| + |(l 0 - a) * x 0| + |l 1 - b| := by
        gcongr; exact abs_add_le _ _
    _ ≤ ρ + w + w := by linarith
    _ = ρ + 2 * w := by ring

/-- An incident point of the cell lies in the unit box of the chart. -/
theorem pt_box {a b σ w ρ : ℝ} (hσ : 0 < σ) (hρw : ρ + 2 * w ≤ σ) {x l : Plane}
    (hx : |x 0| ≤ 1) (h0 : |l 0 - a| ≤ w) (h1 : |l 1 - b| ≤ w)
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |pt a b σ x 0| ≤ 1 ∧ |pt a b σ x 1| ≤ 1 := by
  refine ⟨by simpa using hx, ?_⟩
  simp only [pt_one, abs_div, abs_of_pos hσ]
  rw [div_le_one hσ]
  exact (offset_le_of_incident hx h0 h1 hinc).trans hρw

/-- Incidence at width `ρ` becomes incidence at width `ρ / σ` in the chart. -/
theorem incident_chart {a b σ ρ : ℝ} (hσ : 0 < σ) {x l : Plane}
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |pt a b σ x 1 - ln a b σ l 0 * pt a b σ x 0 - ln a b σ l 1| ≤ ρ / σ := by
  rw [residual_pt_ln hσ.ne' x l, abs_div, abs_of_pos hσ]
  exact div_le_div_of_nonneg_right hinc hσ.le

/-- Chart incidence at any width pulls back to the original width times `σ`. -/
theorem incident_of_chart {a b σ r : ℝ} (hσ : 0 < σ) {x l : Plane}
    (hinc : |pt a b σ x 1 - ln a b σ l 0 * pt a b σ x 0 - ln a b σ l 1| ≤ r) :
    |x 1 - l 0 * x 0 - l 1| ≤ σ * r := by
  rw [residual_pt_ln hσ.ne' x l, abs_div, abs_of_pos hσ, div_le_iff₀ hσ] at hinc
  linarith

/-- Two chart points closer than `r` are close along the tube and within
`σ r` of each other across it. -/
theorem collision_bounds {a b σ r : ℝ} (hσ : 0 < σ) {x y : Plane}
    (h : dist (pt a b σ x) (pt a b σ y) < r) :
    |x 0 - y 0| < r ∧ |(x 1 - a * x 0) - (y 1 - a * y 0)| < σ * r := by
  have hsq := plane_dist_sq (pt a b σ x) (pt a b σ y)
  simp only [pt_zero, pt_one] at hsq
  have hd := dist_nonneg (x := pt a b σ x) (y := pt a b σ y)
  have hr : 0 < r := hd.trans_lt h
  have hlt : dist (pt a b σ x) (pt a b σ y) ^ 2 < r ^ 2 := by
    exact pow_lt_pow_left₀ h hd two_ne_zero
  constructor
  · have h0 : (x 0 - y 0) ^ 2 < r ^ 2 := by
      nlinarith [sq_nonneg ((x 1 - a * x 0 - b) / σ - (y 1 - a * y 0 - b) / σ)]
    exact abs_lt_of_sq_lt_sq' h0 hr.le |>.2 |> fun h' =>
      abs_lt.mpr ⟨(abs_lt_of_sq_lt_sq' h0 hr.le).1, h'⟩
  · have h1 : ((x 1 - a * x 0 - b) / σ - (y 1 - a * y 0 - b) / σ) ^ 2 < r ^ 2 := by
      nlinarith [sq_nonneg (x 0 - y 0)]
    have hid : (x 1 - a * x 0 - b) / σ - (y 1 - a * y 0 - b) / σ =
        ((x 1 - a * x 0) - (y 1 - a * y 0)) / σ := by
      field_simp
      ring
    rw [hid, div_pow] at h1
    have h2 : ((x 1 - a * x 0) - (y 1 - a * y 0)) ^ 2 < (σ * r) ^ 2 := by
      have hσ2 : 0 < σ ^ 2 := by positivity
      rw [div_lt_iff₀ hσ2] at h1
      nlinarith
    exact abs_lt_of_sq_lt_sq h2 (by positivity)

/-- Collided points share every line of the cell at a slightly larger width. -/
theorem collision_shares_line {a b σ w ρ r : ℝ} (hσ : 0 < σ) {x y l : Plane}
    (h : dist (pt a b σ x) (pt a b σ y) < r) (h0 : |l 0 - a| ≤ w)
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |y 1 - l 0 * y 0 - l 1| ≤ ρ + σ * r + w * r := by
  obtain ⟨hx0, hx1⟩ := collision_bounds hσ h
  have hw : 0 ≤ w := (abs_nonneg _).trans h0
  have hsplit : y 1 - l 0 * y 0 - l 1 = (x 1 - l 0 * x 0 - l 1)
      - ((x 1 - a * x 0) - (y 1 - a * y 0)) + (l 0 - a) * (x 0 - y 0) := by ring
  rw [hsplit]
  have hprod : |(l 0 - a) * (x 0 - y 0)| ≤ w * r := by
    rw [abs_mul]
    exact mul_le_mul h0 hx0.le (abs_nonneg _) hw
  calc |(x 1 - l 0 * x 0 - l 1) - ((x 1 - a * x 0) - (y 1 - a * y 0))
        + (l 0 - a) * (x 0 - y 0)|
      ≤ |(x 1 - l 0 * x 0 - l 1) - ((x 1 - a * x 0) - (y 1 - a * y 0))|
          + |(l 0 - a) * (x 0 - y 0)| := abs_add_le _ _
    _ ≤ |x 1 - l 0 * x 0 - l 1| + |(x 1 - a * x 0) - (y 1 - a * y 0)|
          + |(l 0 - a) * (x 0 - y 0)| := by gcongr; exact abs_sub _ _
    _ ≤ ρ + σ * r + w * r := by linarith



/-- The grid cell of mesh `1/B` containing a line. -/
noncomputable def cellOf (B : ℝ) (l : Plane) : Fin 2 → ℤ := fun j => ⌊B * l j⌋

/-- Offsets inside a cell of mesh `1/B`. -/
theorem cell_offset {B : ℝ} (hB : 0 < B) {l : Plane} {i : Fin 2 → ℤ}
    (h : cellOf B l = i) (j : Fin 2) :
    0 ≤ l j - (i j : ℝ) / B ∧ l j - (i j : ℝ) / B < 1 / B := by
  have hj : ⌊B * l j⌋ = i j := congrFun h j
  have h1 := Int.floor_le (B * l j)
  have h2 := Int.lt_floor_add_one (B * l j)
  rw [hj] at h1 h2
  constructor
  · rw [sub_nonneg, div_le_iff₀ hB]; linarith
  · have : l j < ((i j : ℝ) + 1) / B := by rw [lt_div_iff₀ hB]; linarith
    have hsplit : ((i j : ℝ) + 1) / B = (i j : ℝ) / B + 1 / B := by ring
    linarith

theorem cell_offset_abs {B : ℝ} (hB : 0 < B) {l : Plane} {i : Fin 2 → ℤ}
    (h : cellOf B l = i) (j : Fin 2) :
    |l j - (i j : ℝ) / B| ≤ 1 / B := by
  obtain ⟨h0, h1⟩ := cell_offset hB h j
  rw [abs_of_nonneg h0]; exact h1.le

/-- The chart of cell `i`: base line at the corner, transverse scale `3/B`. -/
noncomputable def cpt (B : ℝ) (i : Fin 2 → ℤ) : Plane → Plane :=
  pt ((i 0 : ℝ) / B) ((i 1 : ℝ) / B) (3 / B)

noncomputable def cln (B : ℝ) (i : Fin 2 → ℤ) : Plane → Plane :=
  ln ((i 0 : ℝ) / B) ((i 1 : ℝ) / B) (3 / B)

theorem cln_box {B : ℝ} (hB : 0 < B) {i : Fin 2 → ℤ} {l : Plane}
    (h : cellOf B l = i) : |cln B i l 0| ≤ 1 ∧ |cln B i l 1| ≤ 1 :=
  ln_box (by positivity) (by rw [div_le_div_iff_of_pos_right hB]; norm_num)
    (cell_offset_abs hB h 0) (cell_offset_abs hB h 1)

theorem cpt_box {B ρ : ℝ} (hB : 0 < B) (hρ : 3 * ρ ≤ 1 / B) {i : Fin 2 → ℤ}
    {x l : Plane} (hx : |x 0| ≤ 1) (h : cellOf B l = i)
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ 3 * ρ) :
    |cpt B i x 0| ≤ 1 ∧ |cpt B i x 1| ≤ 1 :=
  pt_box (by positivity) (by
      have : 3 / B = 3 * (1 / B) := by ring
      rw [this]; linarith)
    hx (cell_offset_abs hB h 0) (cell_offset_abs hB h 1) hinc

/-- The chart width of an incidence at width `3ρ`. -/
theorem chart_incident {B ρ : ℝ} (hB : 0 < B) {i : Fin 2 → ℤ} {x l : Plane}
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ 3 * ρ) :
    |cpt B i x 1 - cln B i l 0 * cpt B i x 0 - cln B i l 1| ≤ ρ * B := by
  have h := incident_chart (a := (i 0 : ℝ) / B) (b := (i 1 : ℝ) / B)
    (σ := 3 / B) (by positivity) hinc
  have hid : 3 * ρ / (3 / B) = ρ * B := by field_simp
  rw [hid] at h
  exact h

/-- Chart incidence at width `r` pulls back to width `3 r / B`. -/
theorem incident_of_chart_cell {B r : ℝ} (hB : 0 < B) {i : Fin 2 → ℤ}
    {x l : Plane}
    (hinc : |cpt B i x 1 - cln B i l 0 * cpt B i x 0 - cln B i l 1| ≤ r) :
    |x 1 - l 0 * x 0 - l 1| ≤ 3 / B * r :=
  incident_of_chart (by positivity) hinc

theorem cln_injective {B : ℝ} (hB : 0 < B) (i : Fin 2 → ℤ) :
    Function.Injective (cln B i) := ln_injective (by positivity)




theorem pt_injective {a b σ : ℝ} (hσ : 0 < σ) : Function.Injective (pt a b σ) := by
  intro x y h
  have h0 : x 0 = y 0 := by
    have := congrArg (fun z : Plane => z 0) h
    simpa using this
  have h1 : x 1 = y 1 := by
    have := congrArg (fun z : Plane => z 1) h
    simp only [pt_one] at this
    rw [div_left_inj' hσ.ne', h0] at this
    linarith
  ext j
  fin_cases j
  · exact h0
  · exact h1

theorem cpt_injective {B : ℝ} (hB : 0 < B) (i : Fin 2 → ℤ) :
    Function.Injective (cpt B i) := pt_injective (by positivity)

/-- Chart incidences are original incidences at width `3 r / B`. -/
theorem incidenceCount_chart {B : ℝ} (hB : 0 < B) (i : Fin 2 → ℤ)
    (Q L0 : Finset Plane) (r : ℝ) :
    incidenceCount r (Q.image (cpt B i)) (L0.image (cln B i)) =
      ∑ y ∈ Q, ((L0.filter (fun l => |y 1 - l 0 * y 0 - l 1| ≤ 3 / B * r)).card : ℝ) := by
  classical
  have hσ : (0 : ℝ) < 3 / B := by positivity
  unfold incidenceCount
  rw [sum_image (fun x _ y _ h => cpt_injective hB i h)]
  apply sum_congr rfl
  intro y _
  congr 1
  rw [filter_image, card_image_of_injective _ (cln_injective hB i)]
  congr 1
  apply filter_congr
  intro l _
  simp only [cpt, cln]
  rw [residual_pt_ln hσ.ne', abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
  constructor <;> intro h <;> linarith




theorem coord_le_dist (x y : Plane) (j : Fin 2) : |x j - y j| ≤ dist x y :=
  coordinate_dist_le x y j

/-- Moving a line by less than `ρ` costs at most `2ρ` in the residual of a
point of the unit strip. -/
theorem residual_move {ρ : ℝ} {y l l' : Plane} (hy : |y 0| ≤ 1) (h : dist l l' < ρ)
    (hinc : |y 1 - l 0 * y 0 - l 1| ≤ ρ) : |y 1 - l' 0 * y 0 - l' 1| ≤ 3 * ρ := by
  have h0 := (coord_le_dist l l' 0).trans h.le
  have h1 := (coord_le_dist l l' 1).trans h.le
  have hρ : 0 ≤ ρ := dist_nonneg.trans h.le
  have hprod : |(l 0 - l' 0) * y 0| ≤ ρ := by
    rw [abs_mul]
    calc |l 0 - l' 0| * |y 0| ≤ ρ * 1 := mul_le_mul h0 hy (abs_nonneg _) hρ
      _ = ρ := mul_one ρ
  have hsplit : y 1 - l' 0 * y 0 - l' 1 =
      (y 1 - l 0 * y 0 - l 1) + (l 0 - l' 0) * y 0 + (l 1 - l' 1) := by ring
  rw [hsplit]
  calc |(y 1 - l 0 * y 0 - l 1) + (l 0 - l' 0) * y 0 + (l 1 - l' 1)|
      ≤ |(y 1 - l 0 * y 0 - l 1) + (l 0 - l' 0) * y 0| + |l 1 - l' 1| := abs_add_le _ _
    _ ≤ |y 1 - l 0 * y 0 - l 1| + |(l 0 - l' 0) * y 0| + |l 1 - l' 1| := by
        gcongr; exact abs_add_le _ _
    _ ≤ 3 * ρ := by linarith

/-- Separated incident lines keep, up to the factor `100`, their count after
replacement by representatives closer than `ρ`. -/
theorem representative_count {ρ : ℝ} (hρ : 0 < ρ) {y : Plane} (hy : |y 0| ≤ 1)
    (S L0 : Finset Plane)
    (hSsep : ∀ l ∈ S, ∀ l' ∈ S, l ≠ l' → ρ ≤ dist l l')
    (hSinc : ∀ l ∈ S, |y 1 - l 0 * y 0 - l 1| ≤ ρ)
    (hcover : ∀ l ∈ S, ∃ l0 ∈ L0, dist l l0 < ρ) :
    (S.card : ℝ) ≤
      100 * ((L0.filter (fun l0 => |y 1 - l0 0 * y 0 - l0 1| ≤ 3 * ρ)).card : ℝ) := by
  classical
  let rep : Plane → Plane := fun l =>
    if h : ∃ l0 ∈ L0, dist l l0 < ρ then Classical.choose h else l
  have hrep : ∀ l ∈ S, rep l ∈ L0 ∧ dist l (rep l) < ρ := by
    intro l hl
    have h := hcover l hl
    simp only [rep, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hmaps : ∀ l ∈ S, rep l ∈ L0.filter (fun l0 => |y 1 - l0 0 * y 0 - l0 1| ≤ 3 * ρ) := by
    intro l hl
    obtain ⟨h1, h2⟩ := hrep l hl
    exact mem_filter.mpr ⟨h1, residual_move hy h2 (hSinc l hl)⟩
  have hfib : ∀ l0 ∈ L0.filter (fun l0 => |y 1 - l0 0 * y 0 - l0 1| ≤ 3 * ρ),
      (S.filter (fun l => rep l = l0)).card ≤ 100 := by
    intro l0 _
    have hsub : S.filter (fun l => rep l = l0) ⊆ S.filter (fun l => dist l l0 ≤ ρ) := by
      intro l hl
      obtain ⟨hlS, hl0⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨hlS, by rw [← hl0]; exact (hrep l hlS).2.le⟩
    have hpack := separated_ball_card hρ le_rfl S hSsep l0
    rw [div_self hρ.ne'] at hpack
    norm_num at hpack
    have := card_le_card hsub
    exact_mod_cast (Nat.cast_le.mpr this).trans hpack
  have := card_le_mul_card_image_of_maps_to hmaps 100 hfib
  exact_mod_cast this

/-- A maximal subset separated under a map; every point is close to it. -/
theorem exists_maximal_separated {X : Type*} [DecidableEq X] (A : Finset X) (f : X → Plane) {r : ℝ} (hr : 0 < r) :
    ∃ S ⊆ A, (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → r ≤ dist (f y) (f y')) ∧
      ∀ x ∈ A, ∃ y ∈ S, dist (f x) (f y) < r := by
  classical
  let good : Finset (Finset X) := A.powerset.filter
    (fun S => ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → r ≤ dist (f y) (f y'))
  have hne : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨S, hS, hmax⟩ := good.exists_max_image Finset.card hne
  simp only [good, mem_filter, mem_powerset] at hS
  refine ⟨S, hS.1, hS.2, ?_⟩
  intro x hx
  by_contra hcon
  push Not at hcon
  have hxS : x ∉ S := by
    intro hxS
    have := hcon x hxS
    rw [dist_self] at this
    linarith
  have hgood : insert x S ∈ good := by
    simp only [good, mem_filter, mem_powerset]
    refine ⟨insert_subset hx hS.1, ?_⟩
    intro y hy y' hy' hne
    rcases mem_insert.mp hy with hyx | hyS
    · rcases mem_insert.mp hy' with hyx' | hyS'
      · exact absurd (hyx.trans hyx'.symm) hne
      · rw [hyx]; exact hcon y' hyS'
    · rcases mem_insert.mp hy' with hyx' | hyS'
      · rw [hyx', dist_comm]; exact hcon y hyS
      · exact hS.2 y hyS y' hyS' hne
  have := hmax _ hgood
  rw [card_insert_of_notMem hxS] at this
  omega

/-- Covering by separated centres bounds the cardinality by the multiplicity. -/
theorem card_le_of_cover {X : Type*} [DecidableEq X] (A S : Finset X) (f : X → Plane) (r : ℝ) (μ : ℕ)
    (hcover : ∀ x ∈ A, ∃ y ∈ S, dist (f x) (f y) < r)
    (hμ : ∀ y ∈ S, (A.filter (fun x => dist (f x) (f y) < r)).card ≤ μ) :
    A.card ≤ S.card * μ := by
  classical
  calc A.card ≤ (S.biUnion (fun y => A.filter (fun x => dist (f x) (f y) < r))).card := by
        apply card_le_card
        intro x hx
        obtain ⟨y, hy, hxy⟩ := hcover x hx
        exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hx, hxy⟩⟩
    _ ≤ ∑ y ∈ S, (A.filter (fun x => dist (f x) (f y) < r)).card := card_biUnion_le
    _ ≤ ∑ _y ∈ S, μ := sum_le_sum hμ
    _ = S.card * μ := by simp

/-- Lines split exactly over their occupied cells. -/
theorem card_eq_sum_cells (L : Finset Plane) (f : Plane → Fin 2 → ℤ) :
    (L.card : ℝ) = ∑ i ∈ L.image f, ((L.filter (fun l => f l = i)).card : ℝ) := by
  classical
  rw [card_eq_sum_card_image f L]
  push_cast
  rfl

/-- Points counted over the cells their fibres occupy. -/
theorem sum_cells_points (P : Finset Plane) (T : Plane → Finset Plane)
    (f : Plane → Fin 2 → ℤ) :
    ∑ i ∈ (P.biUnion T).image f,
        ((P.filter (fun x => i ∈ (T x).image f)).card : ℝ) =
      ∑ x ∈ P, (((T x).image f).card : ℝ) := by
  classical
  have hcard : ∀ i ∈ (P.biUnion T).image f,
      ((P.filter (fun x => i ∈ (T x).image f)).card : ℝ) =
        ∑ x ∈ P, if i ∈ (T x).image f then (1 : ℝ) else 0 := by
    intro i _
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl hcard, sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext i
  simp only [mem_filter, and_iff_right_iff_imp]
  intro hi
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨l, mem_biUnion.mpr ⟨x, hx, hl⟩, rfl⟩

/-- The points of `P` whose fibre meets cell `i`. -/
noncomputable def tubePoints (B : ℝ) (P : Finset Plane) (T : Plane → Finset Plane)
    (i : Fin 2 → ℤ) : Finset Plane := by
  classical
  exact P.filter (fun x => i ∈ (T x).image (cellOf B))



/-- The inverse of the point chart. -/
noncomputable def ipt (a b σ : ℝ) (u : Plane) : Plane :=
  !₂[u 0, σ * u 1 + a * u 0 + b]

theorem ipt_pt {a b σ : ℝ} (hσ : σ ≠ 0) (x : Plane) : ipt a b σ (pt a b σ x) = x := by
  ext j
  fin_cases j
  · simp [ipt, pt]
  · simp only [ipt, pt]
    simp
    field_simp
    ring

/-- The inverse of the line chart. -/
noncomputable def iln (a b σ : ℝ) (v : Plane) : Plane :=
  !₂[σ * v 0 + a, σ * v 1 + b]

theorem iln_ln {a b σ : ℝ} (hσ : σ ≠ 0) (l : Plane) : iln a b σ (ln a b σ l) = l := by
  ext j
  fin_cases j
  · simp only [iln, ln]; simp; field_simp; ring
  · simp only [iln, ln]; simp; field_simp; ring

theorem ln_iln {a b σ : ℝ} (hσ : σ ≠ 0) (v : Plane) : ln a b σ (iln a b σ v) = v := by
  ext j
  fin_cases j
  · simp only [iln, ln]; simp; field_simp
  · simp only [iln, ln]; simp; field_simp

/-- Chart distance to a chart point is the original distance to its preimage,
divided by `σ`. -/
theorem dist_ln_iln {a b σ : ℝ} (hσ : 0 < σ) (l v : Plane) :
    dist (ln a b σ l) v = dist l (iln a b σ v) / σ := by
  have h := dist_ln (a := a) (b := b) hσ l (iln a b σ v)
  rwa [ln_iln hσ.ne' v] at h

/-- The incidence configuration predicate of the frozen statements, written for
`Plane` and its coordinates. -/
def Config (ρ η s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) : Prop := by
  classical
  exact P.Nonempty ∧
    (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧
    (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card) ∧
    0 < m ∧
    (∀ x ∈ P, (T x).card = m ∧
      (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
      (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
        (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
          ρ ^ (-η) * r ^ s * (T x).card) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))

/-- The inverse of the point chart of cell `i`. -/
noncomputable def cipt (B : ℝ) (i : Fin 2 → ℤ) : Plane → Plane :=
  ipt ((i 0 : ℝ) / B) ((i 1 : ℝ) / B) (3 / B)

theorem cipt_cpt {B : ℝ} (hB : 0 < B) (i : Fin 2 → ℤ) (x : Plane) :
    cipt B i (cpt B i x) = x := ipt_pt (by positivity) x

/-- The chart fibre of a chart point: the cell lines of the fibre of its
preimage, in the line chart. -/
noncomputable def cfib (B : ℝ) (i : Fin 2 → ℤ) (T : Plane → Finset Plane) (u : Plane) :
    Finset Plane := by
  classical
  exact ((T (cipt B i u)).filter (fun l => cellOf B l = i)).image (cln B i)

/-- The configuration inside one coarse line cell, in its chart at the scale
`ρ B / 3`, satisfies every condition of `Config` except the point ball bound,
which is a hypothesis.  The fibre ball bound costs the explicit factor
`ρ^(-η) (3/B)^s #T(y) / mf`, the fibre excess of the cell. -/
theorem chart_config {B ρ η η' s d' : ℝ} {mf : ℕ} (hB : 3 ≤ B) (hρ : 0 < ρ)
    (hρB : 3 * ρ ≤ 1 / B) (i : Fin 2 → ℤ) (P : Finset Plane)
    (T : Plane → Finset Plane) (S : Finset Plane)
    (hS : S ⊆ tubePoints B P T i) (hSne : S.Nonempty)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1)
    (hTsep : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l')
    (hTnc : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card)
    (hTinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hpop : ∀ y ∈ S, ((T y).filter (fun l => cellOf B l = i)).card = mf)
    (hmf : 0 < mf)
    (hfib : ∀ y ∈ S, ρ ^ (-η) * (3 / B) ^ s * ((T y).card : ℝ) ≤
      (ρ * B / 3) ^ (-η') * mf)
    (hSsep : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → ρ * B / 3 ≤ dist (cpt B i y) (cpt B i y'))
    (hSnc : ∀ (z : Plane) (r : ℝ), ρ * B / 3 ≤ r → r ≤ 1 →
      (((S.image (cpt B i)).filter (fun u => dist u z ≤ r)).card : ℝ) ≤
        (ρ * B / 3) ^ (-η') * r ^ d' * (S.image (cpt B i)).card) :
    Config (ρ * B / 3) η' s d' (S.image (cpt B i)) mf (cfib B i T) := by
  classical
  have hB0 : 0 < B := by linarith
  have hσ : (0 : ℝ) < 3 / B := by positivity
  have hρσ : ρ / (3 / B) = ρ * B / 3 := by field_simp
  have hSP : ∀ y ∈ S, y ∈ P := fun y hy => (mem_filter.mp (hS hy)).1
  refine ⟨hSne.image _, ?_, ?_, hSnc, hmf, ?_⟩
  · intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨_, hyi⟩ := mem_filter.mp (hS hy)
    obtain ⟨l, hl, hli⟩ := mem_image.mp hyi
    exact cpt_box hB0 hρB (hPbox y (hSP y hy)) hli
      ((hTinc y (hSP y hy) l hl).trans (by linarith))
  · intro u hu v hv huv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hv
    exact hSsep y hy y' hy' (fun h => huv (by rw [h]))
  · intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    have hyP := hSP y hy
    have hfibre : cfib B i T (cpt B i y) =
        ((T y).filter (fun l => cellOf B l = i)).image (cln B i) := by
      simp only [cfib, cipt_cpt hB0]
    rw [hfibre]
    have hcard : (((T y).filter (fun l => cellOf B l = i)).image (cln B i)).card = mf := by
      rw [card_image_of_injective _ (cln_injective hB0 i), hpop y hy]
    refine ⟨hcard, ?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
      exact cln_box hB0 (mem_filter.mp hl).2
    · intro v hv v' hv' hvv
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
      obtain ⟨l', hl', rfl⟩ := mem_image.mp hv'
      have hne : l ≠ l' := fun h => hvv (by rw [h])
      have h := ln_separated (a := (i 0 : ℝ) / B) (b := (i 1 : ℝ) / B) hσ
        (hTsep y hyP l (mem_filter.mp hl).1 l' (mem_filter.mp hl').1 hne)
      rw [hρσ] at h
      exact h
    · intro z r hr hr1
      rw [hcard]
      have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
      -- pull the chart ball back to an original ball of radius 3 r / B
      have hsub : (((T y).filter (fun l => cellOf B l = i)).image (cln B i)).filter
            (fun v => dist v z ≤ r) ⊆
          (((T y).filter (fun l => dist l (iln ((i 0 : ℝ) / B) ((i 1 : ℝ) / B) (3 / B) z)
            ≤ 3 / B * r)).image (cln B i)) := by
        intro v hv
        obtain ⟨hv1, hv2⟩ := mem_filter.mp hv
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hv1
        refine mem_image.mpr ⟨l, mem_filter.mpr ⟨(mem_filter.mp hl).1, ?_⟩, rfl⟩
        have h := dist_ln_iln (a := (i 0 : ℝ) / B) (b := (i 1 : ℝ) / B) hσ l z
        simp only [cln] at hv2
        rw [h, div_le_iff₀ hσ] at hv2
        linarith
      have hcard2 := card_le_card hsub
      rw [card_image_of_injective _ (cln_injective hB0 i)] at hcard2
      have hlo : ρ ≤ 3 / B * r := by
        have : ρ * B / 3 * (3 / B) = ρ := by field_simp
        nlinarith
      have hhi : 3 / B * r ≤ 1 := by
        have : 3 / B ≤ 1 := by rw [div_le_one hB0]; exact hB
        nlinarith
      have hnc := hTnc y hyP (iln ((i 0 : ℝ) / B) ((i 1 : ℝ) / B) (3 / B) z) (3 / B * r) hlo hhi
      have hmul : (3 / B * r) ^ s = (3 / B) ^ s * r ^ s :=
        Real.mul_rpow hσ.le hr0.le
      rw [hmul] at hnc
      calc ((((T y).filter (fun l => cellOf B l = i)).image (cln B i)).filter
            (fun v => dist v z ≤ r)).card
          ≤ (((T y).filter (fun l => dist l
              (iln ((i 0 : ℝ) / B) ((i 1 : ℝ) / B) (3 / B) z) ≤ 3 / B * r)).card : ℝ) := by
            exact_mod_cast hcard2
        _ ≤ ρ ^ (-η) * ((3 / B) ^ s * r ^ s) * ((T y).card : ℝ) := hnc
        _ = (ρ ^ (-η) * (3 / B) ^ s * ((T y).card : ℝ)) * r ^ s := by ring
        _ ≤ ((ρ * B / 3) ^ (-η') * mf) * r ^ s :=
            mul_le_mul_of_nonneg_right (hfib y hy) (Real.rpow_nonneg hr0.le _)
        _ = (ρ * B / 3) ^ (-η') * r ^ s * (mf : ℝ) := by ring
    · intro v hv
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
      have h := incident_chart (a := (i 0 : ℝ) / B) (b := (i 1 : ℝ) / B) hσ
        (hTinc y hyP l (mem_filter.mp hl).1)
      rw [hρσ] at h
      exact h

/-- The chart lines of the chart configuration are chart images of lines of
the cell, so their number is at most the number of lines in the cell. -/
theorem chart_union_card_le {B : ℝ} (hB : 0 < B) (i : Fin 2 → ℤ)
    (P : Finset Plane) (T : Plane → Finset Plane) (S : Finset Plane)
    (hS : S ⊆ tubePoints B P T i) :
    ((S.image (cpt B i)).biUnion (cfib B i T)).card ≤
      ((P.biUnion T).filter (fun l => cellOf B l = i)).card := by
  classical
  have hsub : (S.image (cpt B i)).biUnion (cfib B i T) ⊆
      ((P.biUnion T).filter (fun l => cellOf B l = i)).image (cln B i) := by
    intro v hv
    obtain ⟨u, hu, hv⟩ := mem_biUnion.mp hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    simp only [cfib, cipt_cpt hB] at hv
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
    obtain ⟨hlT, hli⟩ := mem_filter.mp hl
    have hyP : y ∈ P := (mem_filter.mp (hS hy)).1
    exact mem_image.mpr ⟨l, mem_filter.mpr ⟨mem_biUnion.mpr ⟨y, hyP, hlT⟩, hli⟩, rfl⟩
  calc _ ≤ (((P.biUnion T).filter (fun l => cellOf B l = i)).image (cln B i)).card :=
        card_le_card hsub
    _ = _ := card_image_of_injective _ (cln_injective hB i)


/-- The tube two-scale inequality.  If a lower bound `G` for the line union
holds for every configuration at the chart scale `ρ B / 3` (for instance the
conclusion of an `R` or `A` family there), and every occupied coarse cell
contains a valid chart configuration (the separation and point ball bound of
its chart points are the only geometric inputs), then every occupied cell
contributes `G` lines, so the lines are at least the number of occupied
cells times `G`. -/
theorem tube_two_scale {B ρ η η' s d' G : ℝ} {mf : ℕ} (hB : 3 ≤ B) (hρ : 0 < ρ)
    (hρB : 3 * ρ ≤ 1 / B) (P : Finset Plane) (T : Plane → Finset Plane)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1)
    (hTsep : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l')
    (hTnc : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card)
    (hTinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hmf : 0 < mf)
    (hbound : ∀ (P' : Finset Plane) (T' : Plane → Finset Plane),
      Config (ρ * B / 3) η' s d' P' mf T' → G ≤ ((P'.biUnion T').card : ℝ))
    (hvalid : ∀ i ∈ (P.biUnion T).image (cellOf B), ∃ S : Finset Plane,
      S ⊆ tubePoints B P T i ∧ S.Nonempty ∧
      (∀ y ∈ S, ((T y).filter (fun l => cellOf B l = i)).card = mf) ∧
      (∀ y ∈ S, ρ ^ (-η) * (3 / B) ^ s * ((T y).card : ℝ) ≤ (ρ * B / 3) ^ (-η') * mf) ∧
      (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → ρ * B / 3 ≤ dist (cpt B i y) (cpt B i y')) ∧
      (∀ (z : Plane) (r : ℝ), ρ * B / 3 ≤ r → r ≤ 1 →
        (((S.image (cpt B i)).filter (fun u => dist u z ≤ r)).card : ℝ) ≤
          (ρ * B / 3) ^ (-η') * r ^ d' * (S.image (cpt B i)).card)) :
    (((P.biUnion T).image (cellOf B)).card : ℝ) * G ≤ ((P.biUnion T).card : ℝ) := by
  classical
  have hB0 : 0 < B := by linarith
  have hcell : ∀ i ∈ (P.biUnion T).image (cellOf B),
      G ≤ (((P.biUnion T).filter (fun l => cellOf B l = i)).card : ℝ) := by
    intro i hi
    obtain ⟨S, hS, hSne, hpop, hfib, hsep, hnc⟩ := hvalid i hi
    have hcfg := chart_config hB hρ hρB i P T S hS hSne hPbox hTsep hTnc hTinc
      hpop hmf hfib hsep hnc
    have hG := hbound _ _ hcfg
    have hcard := chart_union_card_le hB0 i P T S hS
    exact hG.trans (by exact_mod_cast hcard)
  calc (((P.biUnion T).image (cellOf B)).card : ℝ) * G
      = ∑ _i ∈ (P.biUnion T).image (cellOf B), G := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ (P.biUnion T).image (cellOf B),
        (((P.biUnion T).filter (fun l => cellOf B l = i)).card : ℝ) := sum_le_sum hcell
    _ = ((P.biUnion T).card : ℝ) := (card_eq_sum_cells _ _).symm




/-- A chart ball of radius `r` pulls back into the parallelogram of length `r`
along the base line and width `σ r` across it. -/
theorem chart_ball_parallelogram {a b σ r : ℝ} (hσ : 0 < σ) {x y : Plane}
    (h : dist (pt a b σ x) (pt a b σ y) ≤ r) :
    |x 0 - y 0| ≤ r ∧ |(x 1 - a * x 0) - (y 1 - a * y 0)| ≤ σ * r := by
  have hsq := plane_dist_sq (pt a b σ x) (pt a b σ y)
  simp only [pt_zero, pt_one] at hsq
  have hd := dist_nonneg (x := pt a b σ x) (y := pt a b σ y)
  have hr : 0 ≤ r := hd.trans h
  have hle : dist (pt a b σ x) (pt a b σ y) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hd h 2
  constructor
  · have h0 : (x 0 - y 0) ^ 2 ≤ r ^ 2 := by
      nlinarith [sq_nonneg ((x 1 - a * x 0 - b) / σ - (y 1 - a * y 0 - b) / σ)]
    exact abs_le_of_sq_le_sq' h0 hr |> fun h' => abs_le.mpr h'
  · have h1 : ((x 1 - a * x 0 - b) / σ - (y 1 - a * y 0 - b) / σ) ^ 2 ≤ r ^ 2 := by
      nlinarith [sq_nonneg (x 0 - y 0)]
    have hid : (x 1 - a * x 0 - b) / σ - (y 1 - a * y 0 - b) / σ =
        ((x 1 - a * x 0) - (y 1 - a * y 0)) / σ := by
      field_simp
      ring
    rw [hid, div_pow] at h1
    have h2 : ((x 1 - a * x 0) - (y 1 - a * y 0)) ^ 2 ≤ (σ * r) ^ 2 := by
      have hσ2 : 0 < σ ^ 2 := by positivity
      rw [div_le_iff₀ hσ2] at h1
      nlinarith
    exact abs_le_of_sq_le_sq h2 (by positivity)

/-- In the chart of cell `i`, a chart ball of radius `r` pulls back into the
parallelogram of length `r` and width `3 r / B` along the corner slope. -/
theorem cpt_ball_parallelogram {B r : ℝ} (hB : 0 < B) (i : Fin 2 → ℤ) {x y : Plane}
    (h : dist (cpt B i x) (cpt B i y) ≤ r) :
    |x 0 - y 0| ≤ r ∧
      |(x 1 - (i 0 : ℝ) / B * x 0) - (y 1 - (i 0 : ℝ) / B * y 0)| ≤ 3 / B * r :=
  chart_ball_parallelogram (by positivity) h



/-- The frozen predicate as the lib structure (conversion adapted from x0560's
`Config.lean` on origin/x0560 of this obligation). -/
theorem Config.toConfiguration {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : Config ρ η s d P m T) :
    Submission.Lib.BR3Incidence.Configuration ρ η s d m P T := by
  rcases h with ⟨hne, hbox, hsep, hnc, hm, hfib⟩
  exact {
    nonempty := hne
    point_bound := hbox
    point_sep := hsep
    point_nc := hnc
    card_lower := fun x hx => by rw [(hfib x hx).1]
    card_upper := fun x hx => by
      rw [(hfib x hx).1]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    line_bound := fun x hx => (hfib x hx).2.1
    line_sep := fun x hx => (hfib x hx).2.2.1
    line_nc := fun x hx => (hfib x hx).2.2.2.1
    incident := fun x hx => (hfib x hx).2.2.2.2 }

/-- Larger tolerance and smaller dimensions weaken the predicate. -/
theorem Config.weaken {ρ η η' s s' d d' : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : Config ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η ≤ η') (hs : s' ≤ s) (hd : d' ≤ d) :
    Config ρ η' s' d' P m T := by
  have h' := h.toConfiguration.weaken hρ hρ1 hη hs hd
  rcases h with ⟨hne, hbox, hsep, hnc, hm, hfib⟩
  exact ⟨hne, hbox, hsep, h'.point_nc, hm, fun x hx =>
    ⟨(hfib x hx).1, h'.line_bound x hx, h'.line_sep x hx,
      h'.line_nc x hx, h'.incident x hx⟩⟩

/-- The `R` family of the frozen statements on the window of `κ`, at the
exponent `(d+s)/2 - γ`. -/
def RFamily (κ γ : ℝ) : Prop :=
  ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
    ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Config ρ η s d P m T → c * ρ ^ (-((d + s) / 2 - γ) + α) * m ≤ ((P.biUnion T).card : ℝ)

/-- One tolerance, one threshold and one constant serve every dimension pair
at distance `μ` inside the window, with any fixed output loss `α`: compare
with a finite grid of pairs below, using monotonicity of the predicate. -/
theorem uniform_R {κ γ μ α : ℝ} (hR : RFamily κ γ) (hκ : 0 ≤ κ) (hμ : 0 < μ) (hα : 0 < α) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ s d : ℝ, κ + μ ≤ s → s ≤ 1 - κ → s + κ + μ ≤ d → d ≤ 2 - s →
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ ≤ 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Config ρ η s d P m T → c * ρ ^ (-((d + s) / 2 - γ) + α) * m ≤
          ((P.biUnion T).card : ℝ) := by
  classical
  set ε := min μ (α / 2) with hεdef
  have hε : 0 < ε := lt_min hμ (by linarith)
  have hεμ : ε ≤ μ := min_le_left _ _
  have hεα : ε ≤ α / 2 := min_le_right _ _
  -- grid pairs and their witnesses
  let sg : ℕ → ℝ := fun j => κ + j * ε
  let dg : ℕ → ℝ := fun j => j * ε
  let core : ℕ × ℕ → Prop := fun g =>
    κ ≤ sg g.1 ∧ sg g.1 ≤ 1 - κ ∧ sg g.1 + κ ≤ dg g.2 ∧ dg g.2 ≤ 2 - sg g.1
  have hW : ∀ g : ℕ × ℕ, ∃ w : ℝ × ℝ × ℝ, 0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2 ∧
      (core g → ∀ ρ : ℝ, 0 < ρ → ρ < w.2.1 → ∀ (P : Finset Plane) (m : ℕ)
        (T : Plane → Finset Plane), Config ρ w.1 (sg g.1) (dg g.2) P m T →
          w.2.2 * ρ ^ (-((dg g.2 + sg g.1) / 2 - γ) + α / 2) * m ≤
            ((P.biUnion T).card : ℝ)) := by
    intro g
    by_cases hc : core g
    · obtain ⟨h1, h2, h3, h4⟩ := hc
      obtain ⟨η, D, c, hη, hD, hc', hbound⟩ := hR (sg g.1) (dg g.2) h1 h2 h3 h4 (α / 2)
        (by linarith)
      exact ⟨(η, D, c), hη, hD, hc', fun _ => hbound⟩
    · exact ⟨(1, 1, 1), one_pos, one_pos, one_pos, fun h => absurd h hc⟩
  choose w hw1 hw2 hw3 hwb using hW
  let G : Finset (ℕ × ℕ) := range (⌈1 / ε⌉₊ + 1) ×ˢ range (⌈2 / ε⌉₊ + 1)
  have hG : G.Nonempty := ⟨(0, 0), by simp [G]⟩
  let η := G.inf' hG (fun g => (w g).1)
  let D := G.inf' hG (fun g => (w g).2.1)
  let c := G.inf' hG (fun g => (w g).2.2)
  have hη : 0 < η := (lt_inf'_iff hG).mpr (fun g _ => hw1 g)
  have hD : 0 < D := (lt_inf'_iff hG).mpr (fun g _ => hw2 g)
  have hc : 0 < c := (lt_inf'_iff hG).mpr (fun g _ => hw3 g)
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro s d hs1 hs2 hd1 hd2 ρ hρ hρD hρ1 P m T hcfg
  -- the grid pair below `(s, d)`
  have hsκ : 0 ≤ (s - κ) / ε := div_nonneg (by linarith) hε.le
  have hd0 : 0 ≤ d / ε := div_nonneg (by linarith) hε.le
  set j₁ := ⌊(s - κ) / ε⌋₊ with hj₁
  set j₂ := ⌊d / ε⌋₊ with hj₂
  have hj₁le : (j₁ : ℝ) * ε ≤ s - κ := by
    have := Nat.floor_le hsκ
    rwa [le_div_iff₀ hε] at this
  have hj₁gt : s - κ < ((j₁ : ℝ) + 1) * ε := by
    have := Nat.lt_floor_add_one ((s - κ) / ε)
    rwa [div_lt_iff₀ hε] at this
  have hj₂le : (j₂ : ℝ) * ε ≤ d := by
    have := Nat.floor_le hd0
    rwa [le_div_iff₀ hε] at this
  have hj₂gt : d < ((j₂ : ℝ) + 1) * ε := by
    have := Nat.lt_floor_add_one (d / ε)
    rwa [div_lt_iff₀ hε] at this
  have hmem : (j₁, j₂) ∈ G := by
    simp only [G, mem_product, mem_range]
    constructor
    · have h1 : (j₁ : ℝ) ≤ 1 / ε := by
        rw [le_div_iff₀ hε]; nlinarith
      have := (Nat.cast_le (α := ℝ)).mp (h1.trans (Nat.le_ceil _) |>.trans (le_refl _))
      omega
    · have h2 : (j₂ : ℝ) ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith
      have := (Nat.cast_le (α := ℝ)).mp (h2.trans (Nat.le_ceil _) |>.trans (le_refl _))
      omega
  have hsg : sg j₁ ≤ s := by simp only [sg]; linarith
  have hsg' : s - ε < sg j₁ := by simp only [sg]; nlinarith
  have hdg : dg j₂ ≤ d := by simp only [dg]; linarith
  have hdg' : d - ε < dg j₂ := by simp only [dg]; nlinarith
  have hcore : core (j₁, j₂) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [sg]; nlinarith [Nat.cast_nonneg (α := ℝ) j₁]
    · exact hsg.trans hs2
    · show sg j₁ + κ ≤ dg j₂
      linarith
    · show dg j₂ ≤ 2 - sg j₁
      linarith
  have hηle : η ≤ (w (j₁, j₂)).1 := inf'_le _ hmem
  have hDle : D ≤ (w (j₁, j₂)).2.1 := inf'_le _ hmem
  have hcle : c ≤ (w (j₁, j₂)).2.2 := inf'_le _ hmem
  have hcfg' := hcfg.weaken hρ hρ1 hηle hsg hdg
  have hb := hwb (j₁, j₂) hcore ρ hρ (hρD.trans_le hDle) P m T hcfg'
  have hexp : ρ ^ (-((d + s) / 2 - γ) + α) ≤
      ρ ^ (-((dg j₂ + sg j₁) / 2 - γ) + α / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  calc c * ρ ^ (-((d + s) / 2 - γ) + α) * m
      ≤ (w (j₁, j₂)).2.2 * ρ ^ (-((dg j₂ + sg j₁) / 2 - γ) + α / 2) * m := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg m)
        exact mul_le_mul hcle hexp (Real.rpow_nonneg hρ.le _) (hw3 _).le
    _ ≤ _ := hb


end Submission.Lib.BR3TubeChart
