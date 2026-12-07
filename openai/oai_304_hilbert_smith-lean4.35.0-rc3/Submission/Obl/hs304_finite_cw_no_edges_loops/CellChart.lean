import Submission.Obl.hs304_finite_cw_no_edges_loops.CellDeletion
import Mathlib.Tactic.Linarith

namespace Submission.Obl.hs304_finite_cw_no_edges_loops

noncomputable section

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous retraction of a normed space onto its closed unit ball. -/
def diskClamp (x : E) : E := (max 1 ‖x‖)⁻¹ • x

theorem continuous_diskClamp : Continuous (diskClamp (E := E)) := by
  exact ((continuous_const.max continuous_norm).inv₀
    (fun x => (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)).ne')).smul continuous_id

theorem diskClamp_mem (x : E) : diskClamp x ∈ closedBall 0 1 := by
  apply mem_closedBall_zero_iff.mpr
  have hm : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)
  rw [diskClamp, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm), inv_mul_eq_div]
  exact (div_le_one hm).mpr (le_max_right 1 ‖x‖)

theorem diskClamp_eq {x : E} (hx : x ∈ closedBall 0 1) : diskClamp x = x := by
  simp [diskClamp, max_eq_left (mem_closedBall_zero_iff.mp hx)]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable (C : Set Y) [Topology.CWComplex C]

/-- A characteristic map, extended continuously to all coordinates, taking values in `C`. -/
def cellChart (n : ℕ) (i : Topology.CWComplex.cell C n) : C(Fin n → ℝ, C) where
  toFun x := ⟨Topology.CWComplex.map (C := C) n i (diskClamp x),
    Topology.CWComplex.closedCell_subset_complex (C := C) n i
      ⟨diskClamp x, diskClamp_mem x, rfl⟩⟩
  continuous_toFun := ((Topology.CWComplex.continuousOn (C := C) n i).comp_continuous
    continuous_diskClamp diskClamp_mem).subtype_mk _

theorem cellChart_eq (n : ℕ) (i : Topology.CWComplex.cell C n) {x : Fin n → ℝ}
    (hx : x ∈ closedBall 0 1) :
    (cellChart C n i x : Y) = Topology.CWComplex.map (C := C) n i x := by
  change Topology.CWComplex.map (C := C) n i (diskClamp x) = _
  rw [diskClamp_eq hx]

theorem cellChart_injOn (n : ℕ) (i : Topology.CWComplex.cell C n) :
    InjOn (cellChart C n i) (ball 0 1) := by
  intro x hx y hy hxy
  apply (Topology.CWComplex.map (C := C) n i).injOn
    (by rwa [Topology.CWComplex.source_eq]) (by rwa [Topology.CWComplex.source_eq])
  have h := congrArg (fun z : C => (z : Y)) hxy
  simpa only [cellChart_eq C n i (ball_subset_closedBall hx),
    cellChart_eq C n i (ball_subset_closedBall hy)] using h

theorem cellChart_leftInverse (n : ℕ) (i : Topology.CWComplex.cell C n) :
    LeftInvOn (fun z : C => (Topology.CWComplex.map (C := C) n i).symm z)
      (cellChart C n i) (ball 0 1) := by
  intro x hx
  change (Topology.CWComplex.map (C := C) n i).symm (cellChart C n i x : Y) = x
  rw [cellChart_eq C n i (ball_subset_closedBall hx)]
  exact (Topology.CWComplex.map (C := C) n i).left_inv
    (by rwa [Topology.CWComplex.source_eq])

theorem cellChart_image (n : ℕ) (i : Topology.CWComplex.cell C n)
    (s : Set (Fin n → ℝ)) (hs : s ⊆ closedBall 0 1) :
    (cellChart C n i) '' s = Subtype.val ⁻¹' ((Topology.CWComplex.map (C := C) n i) '' s) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (cellChart_eq C n i (hs hx)).symm⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, Subtype.ext ((cellChart_eq C n i (hs hx)).trans h)⟩

theorem cellChart_image_ball (n : ℕ) (i : Topology.CWComplex.cell C n) :
    (cellChart C n i) '' ball 0 1 =
      Subtype.val ⁻¹' (Topology.CWComplex.openCell (C := C) n i) := by
  rw [cellChart_image C n i _ ball_subset_closedBall]
  simp only [Topology.CWComplex.openCell, Topology.CWComplex.map_def]

theorem cellChart_image_closedBall (n : ℕ) (i : Topology.CWComplex.cell C n) :
    (cellChart C n i) '' closedBall 0 1 =
      Subtype.val ⁻¹' (Topology.CWComplex.closedCell (C := C) n i) := by
  rw [cellChart_image C n i _ Subset.rfl]
  simp only [Topology.CWComplex.closedCell, Topology.CWComplex.map_def]

theorem cellChart_image_sphere (n : ℕ) (i : Topology.CWComplex.cell C n) :
    (cellChart C n i) '' sphere 0 1 =
      Subtype.val ⁻¹' (Topology.CWComplex.cellFrontier (C := C) n i) := by
  rw [cellChart_image C n i _ sphere_subset_closedBall]
  simp only [Topology.CWComplex.cellFrontier, Topology.CWComplex.map_def]

theorem cellChart_continuousOn_symm (n : ℕ) (i : Topology.CWComplex.cell C n) :
    ContinuousOn (fun z : C => (Topology.CWComplex.map (C := C) n i).symm (z : Y))
      ((cellChart C n i) '' ball 0 1) := by
  apply (Topology.CWComplex.continuousOn_symm (C := C) n i).comp
    continuous_subtype_val.continuousOn
  rintro z ⟨x, hx, rfl⟩
  change (cellChart C n i x : Y) ∈ (Topology.CWComplex.map (C := C) n i).target
  rw [cellChart_eq C n i (ball_subset_closedBall hx)]
  exact (Topology.CWComplex.map (C := C) n i).map_source
    (by rwa [Topology.CWComplex.source_eq])

end

end Submission.Obl.hs304_finite_cw_no_edges_loops
