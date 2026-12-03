-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/TubeLabels.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.Concrete
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.Retained
import Submission.Obl.br3_rw_regularize.Grid

/-!
# The tube and chart labels on the original incidence space

Own code of session x0827. Fix the block length `N`, the spatial zoom level `a₀`, the
relative tube level `k`, and the chart mesh `σ`. For an incidence `(x, l)`:

* `cellRep x` is the actual representative of the level-`a₀` cell of `x`;
* `tubeTag x l = canonicalCell δ₀ R (cellRep x) l` is its zoomed tube, `R = 2^{-Nk}`,
  `δ₀ = R 2^{-N a₀}`;
* `chartPt x l` and `chartLn x l` are the rounded zoomed-tube chart point and line.

The tube label is the pair (cell key, tube tag); the chart point and chart line depend on the
incidence only through the point, the line, and this pair. This file proves the box,
separation and incidence conditions of `tube_wwcfg`.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (residual)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (roundGrid roundGrid_coordinate_close roundGrid_separated)

section Labels

variable (N a₀ k : ℕ) (σ : ℝ) (P : Finset Plane)

/-- The cell side, the slope mesh and the tube width. -/
noncomputable def cside : ℝ := 1 / (2 : ℝ) ^ (N * a₀)
noncomputable def smesh : ℝ := 1 / (2 : ℝ) ^ (N * k)
noncomputable def twidth : ℝ := smesh N k * cside N a₀

/-- The actual representative of the zoom cell of a point. -/
noncomputable def cellRep (x : Plane) : Plane := Coarse.rep P (blockGrid N a₀) (blockGrid N a₀ x)

/-- The zoomed tube of an incidence. -/
noncomputable def tubeTag (x l : Plane) : ℤ × ℤ :=
  canonicalCell (twidth N a₀ k) (smesh N k) (cellRep N a₀ P x) l

/-- The base line of the zoomed tube of an incidence. -/
noncomputable def tubeAnchor (x l : Plane) : Plane :=
  anchorOf (smesh N k) (twidth N a₀ k) (cellRep N a₀ P x) (tubeTag N a₀ k P x l)

/-- The rounded chart point. -/
noncomputable def chartPt (x l : Plane) : Plane :=
  roundGrid σ (zpt (cside N a₀) (twidth N a₀ k) (cellRep N a₀ P x) (tubeAnchor N a₀ k P x l) x)

/-- The rounded chart line. -/
noncomputable def chartLn (x l : Plane) : Plane :=
  roundGrid σ (zln (smesh N k) (twidth N a₀ k) (cellRep N a₀ P x) (tubeAnchor N a₀ k P x l) l)

/-- The key of the tube label. -/
noncomputable def tubeKey (x l : Plane) : (Fin 2 → ℤ) × (ℤ × ℤ) :=
  (blockGrid N a₀ x, tubeTag N a₀ k P x l)

end Labels

theorem cside_pos (N a₀ : ℕ) : 0 < cside N a₀ := by unfold cside; positivity
theorem smesh_pos (N k : ℕ) : 0 < smesh N k := by unfold smesh; positivity
theorem twidth_pos (N a₀ k : ℕ) : 0 < twidth N a₀ k := by
  unfold twidth; exact mul_pos (smesh_pos N k) (cside_pos N a₀)

theorem smesh_le_one (N k : ℕ) : smesh N k ≤ 1 := by
  unfold smesh
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

theorem cside_le_one (N a₀ : ℕ) : cside N a₀ ≤ 1 := by
  unfold cside
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

variable {N a₀ k : ℕ} {σ : ℝ} {P : Finset Plane}

/-- A point of `P` is within one cell side of its cell representative. -/
theorem abs_sub_cellRep {x : Plane} (hx : x ∈ P) (i : Fin 2) :
    |x i - cellRep N a₀ P x i| ≤ cside N a₀ := by
  have hc : blockGrid N a₀ x ∈ P.image (blockGrid N a₀) := mem_image_of_mem _ hx
  have hrep := Coarse.rep_spec hc
  have hM : (0 : ℝ) < (2 : ℝ) ^ (N * a₀) := by positivity
  have h := Coarse.coord_close_of_floor_eq (M := (2 : ℝ) ^ (N * a₀)) hM
    (g := blockGrid N a₀) (fun x i => rfl) (x := x) (y := cellRep N a₀ P x) hrep.2.symm i
  unfold cside
  exact h.le

/-- Equal cell keys give equal representatives. -/
theorem cellRep_congr {x x' : Plane} (h : blockGrid N a₀ x = blockGrid N a₀ x') :
    cellRep N a₀ P x = cellRep N a₀ P x' := by
  unfold cellRep; rw [h]

/-- Equal tube keys give equal anchors. -/
theorem tubeAnchor_congr {x x' l l' : Plane}
    (h : tubeKey N a₀ k P x l = tubeKey N a₀ k P x' l') :
    tubeAnchor N a₀ k P x l = tubeAnchor N a₀ k P x' l' := by
  have h1 : blockGrid N a₀ x = blockGrid N a₀ x' := congrArg Prod.fst h
  have h2 : tubeTag N a₀ k P x l = tubeTag N a₀ k P x' l' := congrArg Prod.snd h
  unfold tubeAnchor
  rw [cellRep_congr (P := P) h1, h2]

/-- Chart points lie in the unit box. -/
theorem chartPt_box {ρ : ℝ} (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) (hρ : ρ ≤ twidth N a₀ k)
    {x l : Plane} (hx : x ∈ P) (hinc : |residual x l| ≤ ρ) :
    |chartPt N a₀ k σ P x l 0| ≤ 1 ∧ |chartPt N a₀ k σ P x l 1| ≤ 1 := by
  have hb := zpt_mem_box (cside_pos N a₀) (smesh_pos N k) rfl hρ (q₀ := cellRep N a₀ P x)
    (l := l) (t := tubeTag N a₀ k P x l) rfl (abs_sub_cellRep hx 0) hinc
  unfold chartPt tubeAnchor
  exact roundGrid_unit_box hσ hσ4 (hb.1.trans (by norm_num)) hb.2

/-- Rounding down moves a coordinate by less than `σ`, downwards. -/
theorem roundGrid_floor_bounds {σ : ℝ} (hσ : 0 < σ) (v : Plane) (i : Fin 2) :
    v i - σ < roundGrid σ v i ∧ roundGrid σ v i ≤ v i := by
  have hlo := Int.floor_le (v i / σ)
  have hhi := Int.lt_floor_add_one (v i / σ)
  have hl := mul_le_mul_of_nonneg_right hlo hσ.le
  have hh := mul_lt_mul_of_pos_right hhi hσ
  rw [div_mul_cancel₀ _ hσ.ne'] at hl hh
  change v i - σ < (⌊v i / σ⌋ : ℝ) * σ ∧ (⌊v i / σ⌋ : ℝ) * σ ≤ v i
  constructor <;> nlinarith

/-- Chart lines lie in the unit box. -/
theorem chartLn_box (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) (x l : Plane) :
    |chartLn N a₀ k σ P x l 0| ≤ 1 ∧ |chartLn N a₀ k σ P x l 1| ≤ 1 := by
  have hb := zln_mem_box (smesh_pos N k) (twidth_pos N a₀ k) (q₀ := cellRep N a₀ P x)
    (l := l) (t := tubeTag N a₀ k P x l) rfl
  have e0 := roundGrid_floor_bounds hσ (zln (smesh N k) (twidth N a₀ k) (cellRep N a₀ P x)
    (tubeAnchor N a₀ k P x l) l) 0
  have e1 := roundGrid_floor_bounds hσ (zln (smesh N k) (twidth N a₀ k) (cellRep N a₀ P x)
    (tubeAnchor N a₀ k P x l) l) 1
  unfold tubeAnchor at e0 e1
  unfold chartLn tubeAnchor
  constructor
  · rw [abs_le]; constructor <;> linarith [hb.1, hb.2.1]
  · rw [abs_le]; constructor <;> linarith [hb.2.2.1, hb.2.2.2]

/-- Rounded chart incidence. -/
theorem chartPt_chartLn_incident {ρ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hρσ : ρ / (4 * twidth N a₀ k) ≤ σ) (hρ : ρ ≤ twidth N a₀ k)
    {x l : Plane} (hx : x ∈ P) (hinc : |residual x l| ≤ ρ) :
    |chartPt N a₀ k σ P x l 1 - chartLn N a₀ k σ P x l 0 * chartPt N a₀ k σ P x l 0 -
      chartLn N a₀ k σ P x l 1| ≤ 8 * σ := by
  have hbp := zpt_mem_box (cside_pos N a₀) (smesh_pos N k) rfl hρ (q₀ := cellRep N a₀ P x)
    (l := l) (t := tubeTag N a₀ k P x l) rfl (abs_sub_cellRep hx 0) hinc
  have hbl := zln_mem_box (smesh_pos N k) (twidth_pos N a₀ k) (q₀ := cellRep N a₀ P x)
    (l := l) (t := tubeTag N a₀ k P x l) rfl
  unfold chartPt chartLn tubeAnchor
  simp only [twidth] at hbp hbl hρσ ⊢
  exact rounded_zchart_incident (cside_pos N a₀) (smesh_pos N k) rfl hσ hσ1 hρσ hinc
    (hbp.1.trans (by norm_num)) (by rw [abs_le]; constructor <;> linarith [hbl.1, hbl.2.1])

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
