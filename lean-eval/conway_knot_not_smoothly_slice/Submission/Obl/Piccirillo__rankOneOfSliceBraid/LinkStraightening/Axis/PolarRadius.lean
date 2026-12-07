-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PolarRadius.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ShellSurface

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter Geometry LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

def polarMark (h : R3 ≃ₜ R3) (d : ℝ) : Set R3 :=
  h '' (radialShell d ∩ range axialPoint)

theorem compact_polar_mark (h : R3 ≃ₜ R3) (d : ℝ) : IsCompact (polarMark h d) := by
  have eq : range axialPoint = axisNormal ⁻¹' {0} := Set.ext (fun x => (axisNormal_zero_iff x).symm)
  exact ((radialShell_compact d).inter_right (eq ▸ isClosed_singleton.preimage axisNormal.continuous)).image
    h.continuous

theorem radialShell_mono {d e : ℝ} (le : d ≤ e) : radialShell d ⊆ radialShell e := by
  intro x hx
  exact ⟨(sub_le_sub_left le 1).trans hx.1,hx.2.trans (add_le_add_right le _)⟩

/-- On the two marked shell intervals the Euclidean source radius is a
global finite-affine scalar measurement of the physical point. The formula
on a full neighborhood of the intervals is the absolute axial coordinate. -/
theorem polar_radius_model (h : R3 ≃ₜ R3) {d : ℝ}
    (pl : ∀ x ∈ radialShell d, axisNormal x = 0 → PLAt h.symm (h x)) :
    ∃ (g : R3 → ℝ) (W : Set R3), Continuous g ∧ Formulas g ∧ IsOpen W ∧
      polarMark h d ⊆ W ∧ EqOn g (fun y => |h.symm y 1|) W ∧
      EqOn (fun y => ‖h.symm y‖) g (polarMark h d) := by
  have cc := compact_polar_mark h d
  obtain ⟨p,W,cp,Fp,ow,sub,same,_⟩ := relative_coordinate_approximation cc cc h.symm h.symm.continuous
    (by rintro _ ⟨x,⟨hx,on⟩,rfl⟩; exact pl x hx ((axisNormal_zero_iff x).mpr on)) zero_lt_one
  let j := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let f := j ∘ p
  have cf : Continuous f := j.continuous.comp cp
  have Ff : Formulas f := (Formulas.affine j.toLinearMap.toAffineMap).comp Fp
  have Fn : Formulas (fun x => -f x) := by simpa only [zero_sub] using! (Formulas.const 0).sub Ff
  have Fabs : Formulas (fun x => |f x|) := by
    simpa only [abs_eq_max_neg] using Ff.max Fn
  have agrees : EqOn (fun x => |f x|) (fun x => |h.symm x 1|) W := by
    intro x hx
    change |p x 1| = _
    rw [same hx]
  refine ⟨_,W,cf.abs,Fabs,ow,sub,agrees,?_⟩
  rintro y ⟨x,⟨hx,⟨t,rfl⟩⟩,rfl⟩
  have hy := sub (mem_image_of_mem h (show axialPoint t ∈ radialShell d ∩ range axialPoint from
    ⟨hx,mem_range_self t⟩))
  rw [agrees hy]
  change ‖h.symm (h (axialPoint t))‖ = |h.symm (h (axialPoint t)) 1|
  rw [h.symm_apply_apply,axial_norm]
  rfl

/-- Shrink any given shell so the two parameter intervals carry an exact
finite-affine model of the true radius. -/
theorem shrink_to_radius_model (h : R3 ≃ₜ R3) (neg : PLAt h (axialPoint (-1)))
    (pos : PLAt h (axialPoint 1)) {e : ℝ} (he : 0 < e) :
    ∃ (d : ℝ) (g : R3 → ℝ), d ∈ Ioo 0 1 ∧ d ≤ e ∧ Continuous g ∧ Formulas g ∧
      EqOn (fun y => ‖h.symm y‖) g (polarMark h d) := by
  obtain ⟨r,hr,good⟩ := shell_inverse_PL_on_axis h neg pos
  let d := min e r
  have le : d ≤ r := min_le_right e r
  obtain ⟨g,W,cg,fg,_,_,_,same⟩ := polar_radius_model h (d := d)
    (fun x hx => good x (radialShell_mono le hx))
  exact ⟨d,g,⟨lt_min he hr.1,le.trans_lt hr.2⟩,min_le_left ..,cg,fg,same⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
