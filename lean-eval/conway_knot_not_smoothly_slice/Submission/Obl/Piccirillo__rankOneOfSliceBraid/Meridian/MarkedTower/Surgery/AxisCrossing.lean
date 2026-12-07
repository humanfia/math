-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/AxisCrossing.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/AxisCrossing.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/AxisCrossing.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PolygonSigns
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk

/-! A locally embedded sheet crosses the marked core on both sides. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology Metric
open Piccirillo__plBallOfPolyhedralBoundaryImage (DiskPlane)
open Piccirillo__collarTriangulatedRegion (open_range_disk)

noncomputable section

/-- A planar source locally embedded in a cylinder over a marked circle
cannot touch its central circle on only one side. Radial coordinates identify
a small piece of the cylinder with a planar open set. -/
theorem axis_crosses {U : Set DiskPlane} (op : IsOpen U) (p : U)
    (dir : U → DiskPlane) (h : U → ℝ) (cd : Continuous dir) (ch : Continuous h)
    (unit : ∀ x, ‖dir x‖ = 1) (inject : Injective (fun x => (dir x,h x)))
    (hp : h p = 0) (R : ℝ) (positive : ∀ x, 0 < R+h x) :
    (∃ x, h x < 0) ∧ (∃ x, 0 < h x) := by
  let g (x : U) := (R+h x) • dir x
  have normg (x : U) : ‖g x‖ = R+h x := by
    rw [show g x = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (positive x),unit,mul_one]
  have injg : Injective g := by
    intro x y eq
    have radii : R+h x = R+h y := (normg x).symm.trans ((congrArg norm eq).trans (normg y))
    have scalar : h x = h y := add_left_cancel radii
    have dirs : dir x = dir y := by
      change (R+h x) • dir x = (R+h y) • dir y at eq
      rw [← radii] at eq
      exact (smul_right_injective _ (positive x).ne') eq
    exact inject (Prod.ext dirs scalar)
  have rangeOpen := open_range_disk op g ((continuous_const.add ch).smul cd) injg
  let line (t : ℝ) := (R+t) • dir p
  have zero : line 0 ∈ range g := ⟨p,by simp [g,line,hp]⟩
  have nb := (rangeOpen.preimage ((continuous_const.add continuous_id).smul continuous_const :
    Continuous line)).mem_nhds zero
  obtain ⟨δ,pos,window⟩ := Metric.mem_nhds_iff.mp nb
  have rpos : 0 < R := by simpa [hp] using positive p
  let t : ℝ := min (δ/2) (R/2)
  have good : 0 < t := lt_min (by positivity) (by positivity)
  have tδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have tR : t < R := (min_le_right _ _).trans_lt (by linarith)
  have atValue (s : ℝ) (near : |s| < δ) (nonneg : 0 ≤ R+s) : ∃ x, h x = s := by
    obtain ⟨x,eq⟩ : line s ∈ range g := window (mem_ball_zero_iff.mpr near)
    have e := (normg x).symm.trans (congrArg norm eq)
    rw [show line s = (R+s) • dir p from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg nonneg,unit,mul_one] at e
    exact ⟨x,add_left_cancel e⟩
  obtain ⟨x,hx⟩ := atValue (-t) (by simpa [abs_of_pos good] using tδ) (by linarith)
  obtain ⟨y,hy⟩ := atValue t (by simpa [abs_of_pos good] using tδ) (by linarith)
  exact ⟨⟨x,hx ▸ neg_lt_zero.mpr good⟩,⟨y,hy ▸ good⟩⟩

/-- The actual rim map of an embedded component gives a unit direction on
the marked target core, using arbitrary round coordinates on its source polygon. -/
theorem direction_on_core {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (J : Piccirillo__collarTriangulatedRegion.Moise.PolygonalCircle) (mark : K ≃ₜ J.carrier) :
    ∃ d : K → DiskPlane, Continuous d ∧ Injective d ∧ ∀ x, ‖d x‖ = 1 := by
  obtain ⟨e,rim,_⟩ := polygon_round_region J
  exact ⟨fun x => e (mark x).val,e.continuous.comp (continuous_subtype_val.comp mark.continuous),
    e.injective.comp (Subtype.val_injective.comp mark.injective),fun x =>
      mem_sphere_zero_iff_norm.mp (rim ▸ mem_image_of_mem e (mark x).property)⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
