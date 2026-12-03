/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/TubeChart.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.CellGraph

/-!
# Actual point collisions in an anisotropic tube chart

The point chart scales the transverse coordinate only.  Both affine line
parameters have the matching scale, so the residual identity is exact.
Its floor-cell collisions are contained in the physical rectangles used
for the light/rich incidence dichotomy.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open Submission.Obl.br3_weighted_projection_of_ren_wang (pointCell scalarCell)

/-- A point in a tube of width `h`, with a fixed factor four giving a bounded chart. -/
noncomputable def tubePoint (h a b : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![x 0, (x 1 - a * x 0 - b) / (4 * h)]

/-- The corresponding affine line parameters in the transverse chart. -/
noncomputable def tubeLine (h a b : ℝ) (l : Plane) : Plane :=
  WithLp.toLp 2 ![(l 0 - a) / (4 * h), (l 1 - b) / (4 * h)]

theorem tubePoint_zero (h a b : ℝ) (x : Plane) : tubePoint h a b x 0 = x 0 := rfl

theorem tubePoint_one (h a b : ℝ) (x : Plane) :
    tubePoint h a b x 1 = (x 1 - a * x 0 - b) / (4 * h) := rfl

theorem tubeLine_zero (h a b : ℝ) (l : Plane) :
    tubeLine h a b l 0 = (l 0 - a) / (4 * h) := rfl

theorem tubeLine_one (h a b : ℝ) (l : Plane) :
    tubeLine h a b l 1 = (l 1 - b) / (4 * h) := rfl

/-- The actual incidence width in the new chart is exactly `rho/(4h)`. -/
theorem tubeChart_residual (h a b : ℝ) (x l : Plane) :
    tubePoint h a b x 1 - tubeLine h a b l 0 * tubePoint h a b x 0 -
        tubeLine h a b l 1 = (x 1 - l 0 * x 0 - l 1) / (4 * h) := by
  simp only [tubePoint_zero, tubePoint_one, tubeLine_zero, tubeLine_one,
    div_mul_eq_mul_div, ← sub_div]
  congr 1
  ring

/-- An assigned physical incidence stays assigned at the rescaled precision. -/
theorem tubeChart_incident {ρ h a b : ℝ} (hh : 0 < h) {x l : Plane}
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |tubePoint h a b x 1 - tubeLine h a b l 0 * tubePoint h a b x 0 -
        tubeLine h a b l 1| ≤ ρ / (4 * h) := by
  rw [tubeChart_residual, abs_div, abs_of_pos (by positivity : 0 < 4 * h)]
  exact div_le_div_of_nonneg_right hinc (by positivity)

/-- Coordinates of an actual line are within one mesh of its lower corner. -/
theorem coordinate_cell_corner {h : ℝ} (hh : 0 < h) {l : Plane} {c : Fin 2 → ℤ}
    (hcell : pointCell h l = c) (i : Fin 2) :
    0 ≤ l i - h * (c i : ℝ) ∧ l i - h * (c i : ℝ) < h := by
  have hi : ⌊l i / h⌋ = c i := congrFun hcell i
  have hlo := Int.floor_le (l i / h)
  have hhi := Int.lt_floor_add_one (l i / h)
  rw [hi] at hlo hhi
  have hlo' := (le_div_iff₀ hh).mp hlo
  have hhi' := (div_lt_iff₀ hh).mp hhi
  constructor <;> nlinarith

/-- Lines from the chosen coarse tube cell stay inside the bounded affine chart. -/
theorem tubeLine_box_of_cell {h : ℝ} (hh : 0 < h) {l : Plane} {c : Fin 2 → ℤ}
    (hcell : pointCell h l = c) :
    |tubeLine h (h * (c 0 : ℝ)) (h * (c 1 : ℝ)) l 0| ≤ 1 / 4 ∧
      |tubeLine h (h * (c 0 : ℝ)) (h * (c 1 : ℝ)) l 1| ≤ 1 / 4 := by
  have hcoord (i : Fin 2) : |l i - h * (c i : ℝ)| ≤ h := by
    obtain ⟨hlo, hhi⟩ := coordinate_cell_corner hh hcell i
    rw [abs_of_nonneg hlo]
    exact hhi.le
  constructor
  · rw [tubeLine_zero, abs_div, abs_of_pos (by positivity : 0 < 4 * h)]
    apply (div_le_iff₀ (by positivity : 0 < 4 * h)).mpr
    linarith [hcoord 0]
  · rw [tubeLine_one, abs_div, abs_of_pos (by positivity : 0 < 4 * h)]
    apply (div_le_iff₀ (by positivity : 0 < 4 * h)).mpr
    linarith [hcoord 1]

/-- An actual supporting point is bounded in the same chart as its attached
line, using the physical incidence and the line's actual cell membership. -/
theorem tubePoint_box_of_incident_cell {ρ h : ℝ} (hh : 0 < h) (hρh : ρ ≤ h)
    {x l : Plane} {c : Fin 2 → ℤ} (hx : |x 0| ≤ 1)
    (hcell : pointCell h l = c) (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |tubePoint h (h * (c 0 : ℝ)) (h * (c 1 : ℝ)) x 0| ≤ 1 ∧
      |tubePoint h (h * (c 0 : ℝ)) (h * (c 1 : ℝ)) x 1| ≤ 3 / 4 := by
  have hcoord (i : Fin 2) : |l i - h * (c i : ℝ)| ≤ h := by
    obtain ⟨hlo, hhi⟩ := coordinate_cell_corner hh hcell i
    rw [abs_of_nonneg hlo]
    exact hhi.le
  have hmul : |(l 0 - h * (c 0 : ℝ)) * x 0| ≤ h := by
    rw [abs_mul]
    exact (mul_le_mul (hcoord 0) hx (abs_nonneg _) hh.le).trans_eq (by ring)
  have hsum : |x 1 - h * (c 0 : ℝ) * x 0 - h * (c 1 : ℝ)| ≤ 3 * h := by
    have heq : x 1 - h * (c 0 : ℝ) * x 0 - h * (c 1 : ℝ) =
        ((x 1 - l 0 * x 0 - l 1) + (l 0 - h * (c 0 : ℝ)) * x 0) +
          (l 1 - h * (c 1 : ℝ)) := by ring
    rw [heq]
    calc
      _ ≤ |x 1 - l 0 * x 0 - l 1| + |(l 0 - h * (c 0 : ℝ)) * x 0| +
          |l 1 - h * (c 1 : ℝ)| := (abs_add_le _ _).trans
            (by
              have ht := abs_add_le (x 1 - l 0 * x 0 - l 1) ((l 0 - h * (c 0 : ℝ)) * x 0)
              linarith)
      _ ≤ 3 * h := by linarith [hcoord 1]
  refine ⟨hx, ?_⟩
  rw [tubePoint_one, abs_div, abs_of_pos (by positivity : 0 < 4 * h)]
  apply (div_le_iff₀ (by positivity : 0 < 4 * h)).mpr
  linarith

/-- Line separation rescales exactly; no assumption on global union
separation is made when this identity is applied to individual pencils. -/
theorem tubeLine_dist {h : ℝ} (hh : 0 < h) (a b : ℝ) (l l' : Plane) :
    dist (tubeLine h a b l) (tubeLine h a b l') = dist l l' / (4 * h) := by
  have heq : tubeLine h a b l - tubeLine h a b l' = (4 * h)⁻¹ • (l - l') := by
    ext i
    fin_cases i <;>
      simp [tubeLine, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by positivity : 0 < 4 * h), ← dist_eq_norm]
  ring

/-- Floor-cell equality in the chart implies membership in an actual narrow
rectangle, with no replacement of its population by an isotropic profile. -/
theorem tubePoint_cell_collision {ρ h a b : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    {x y : Plane}
    (hcell : pointCell (ρ / (4 * h)) (tubePoint h a b y) =
      pointCell (ρ / (4 * h)) (tubePoint h a b x)) :
    |y 0 - x 0| ≤ ρ / h ∧ |y 1 - x 1 - a * (y 0 - x 0)| ≤ ρ := by
  have hδ : 0 < ρ / (4 * h) := by positivity
  have hc₀ := Submission.Obl.br3_weighted_projection_of_ren_wang.scalarCell_close hδ
    (congrFun hcell 0)
  have hc₁ := Submission.Obl.br3_weighted_projection_of_ren_wang.scalarCell_close hδ
    (congrFun hcell 1)
  change |y 0 - x 0| < ρ / (4 * h) at hc₀
  change |(y 1 - a * y 0 - b) / (4 * h) -
    (x 1 - a * x 0 - b) / (4 * h)| < ρ / (4 * h) at hc₁
  have heq : (y 1 - a * y 0 - b) / (4 * h) -
      (x 1 - a * x 0 - b) / (4 * h) =
      (y 1 - x 1 - a * (y 0 - x 0)) / (4 * h) := by ring
  rw [heq, abs_div, abs_of_pos (by positivity : 0 < 4 * h)] at hc₁
  have hh' : 0 < 4 * h := by positivity
  have hc₁' : |y 1 - x 1 - a * (y 0 - x 0)| < ρ :=
    (div_lt_div_iff_of_pos_right hh').mp hc₁
  refine ⟨hc₀.le.trans ?_, hc₁'.le⟩
  have hρh : 0 ≤ ρ / h := by positivity
  have heq' : ρ / (4 * h) = (ρ / h) / 4 := by ring
  rw [heq']
  linarith

/-- The full population of a point's chart cell is charged to its actual
physical collision rectangle, including all supporting points in that cell. -/
theorem tubePoint_cell_card_le_rectangle {ρ h a b : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (S : Finset Plane) (x : Plane) :
    (S.filter (fun y => pointCell (ρ / (4 * h)) (tubePoint h a b y) =
      pointCell (ρ / (4 * h)) (tubePoint h a b x))).card ≤
      (S.filter (fun y => |y 0 - x 0| ≤ ρ / h ∧
        |y 1 - x 1 - a * (y 0 - x 0)| ≤ ρ)).card := by
  classical
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,
    tubePoint_cell_collision hρ hh (mem_filter.mp hy).2⟩

/-- Light physical incidences have the claimed actual chart-cell population. -/
theorem tubePoint_cell_card_le_of_light {ρ h a b M : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (S : Finset Plane) (x : Plane)
    (hlight : ((S.filter (fun y => |y 0 - x 0| ≤ ρ / h ∧
      |y 1 - x 1 - a * (y 0 - x 0)| ≤ ρ)).card : ℝ) ≤ M) :
    ((S.filter (fun y => pointCell (ρ / (4 * h)) (tubePoint h a b y) =
      pointCell (ρ / (4 * h)) (tubePoint h a b x))).card : ℝ) ≤ M :=
  (Nat.cast_le.mpr (tubePoint_cell_card_le_rectangle hρ hh S x)).trans hlight

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
