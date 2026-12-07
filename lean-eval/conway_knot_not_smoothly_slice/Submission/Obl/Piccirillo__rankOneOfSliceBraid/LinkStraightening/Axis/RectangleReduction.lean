-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RectangleReduction.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RectangleReference
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PolarSegments

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory BallPlaneFrame
open scoped Topology

/-- A rectangular unknot in the physical collar. The parameter on its left
edge is normalized to the unit diameter, and the sphere in physical space
is the image by the original chart of the radius-`r` sphere. -/
structure MarkedRectangleAt (h : R3 ≃ₜ R3) (r : ℝ) where
  chart : R3 ≃ₜ R3
  negative : ⇑chart =ᶠ[𝓝 (axialPoint (-1))] fun x => h (r • x)
  positive : ⇑chart =ᶠ[𝓝 (axialPoint 1)] fun x => h (r • x)
  polygon : TraceFormulasOn (fun t : ℝ => chart (axialPoint t)) (Icc (-1) 1)
  inner : ∀ x ∈ openAxis, ‖h.symm (chart x)‖ < r
  outer : ∀ x ∈ modelRectangle, 1 < ‖x‖ → r < ‖h.symm (chart x)‖

/-- Realize the inner marked rectangle on the ball of its original radius,
with its clock rescaled back to the original axial parameter. -/
theorem MarkedRectangleAt.polygonalize {h : R3 ≃ₜ R3} {r : ℝ}
    (C : MarkedRectangleAt h r) (pos : 0 < r) :
    ∃ W : R3 ≃ₜ R3, SupportedIn W (ball 0 r) ∧
      TraceFormulasOn (fun t : ℝ => h (W (axialPoint t))) (Icc (-r) r) := by
  classical
  let D : R3 ≃ₜ R3 := Homeomorph.smulOfNeZero r pos.ne'
  let hr := D.trans h
  let g := C.chart.trans hr.symm
  have fixed {z : R3} (e : ⇑C.chart =ᶠ[𝓝 z] fun x => h (r • x)) : ⇑g =ᶠ[𝓝 z] id := by
    filter_upwards [e] with x hx
    exact hr.symm_apply_eq.mpr hx
  have gn (x : R3) : ‖g x‖ = ‖h.symm (C.chart x)‖ / r := by
    change ‖r⁻¹ • h.symm (C.chart x)‖ = _
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,div_eq_inv_mul]
  obtain ⟨w,sw,line⟩ := realize_rectangle_diameter g (fixed C.negative) (fixed C.positive)
    (fun x hx => mem_ball_zero_iff.mpr (by rw [gn,div_lt_one pos]; exact C.inner x hx))
    (fun x hx hx' => by rw [gn,one_lt_div pos]; exact C.outer x hx hx')
  let W := (D.symm.trans w).trans D
  have support : SupportedIn W (ball 0 r) := by
    obtain ⟨K,cK,inK,off⟩ := sw
    refine ⟨D '' K,cK.image D.continuous,?_,fun x hx => ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      apply mem_ball_zero_iff.mpr
      change ‖r • x‖ < r
      simpa only [norm_smul,Real.norm_of_nonneg pos.le] using
        (show r * ‖x‖ < r from (mul_lt_of_lt_one_right pos (mem_ball_zero_iff.mp (inK hx))))
    · have nk : D.symm x ∉ K := fun hk => hx ⟨_,hk,D.apply_symm_apply x⟩
      change D (w (D.symm x)) = x
      rw [off nk,id_eq,D.apply_symm_apply]
  let a : ℝ →ᵃ[ℝ] ℝ := r⁻¹ • AffineMap.id ℝ ℝ
  have av (t : ℝ) : a t = t/r := by change r⁻¹*t = _; rw [div_eq_inv_mul]
  obtain ⟨F,fF⟩ := C.polygon
  refine ⟨W,support,F.image (fun L => L.comp a),fun t ht => ?_⟩
  have bound : |t/r| ≤ 1 := by rwa [abs_div,abs_of_pos pos,div_le_one pos,abs_le]
  have ax : D.symm (axialPoint t) = axialPoint (t/r) := by
    change r⁻¹ • axialPoint t = _
    rw [axial_smul,div_eq_inv_mul]
  have keep := line (show axialPoint (t/r) ∈ closedAxis from ⟨mem_closedBall_zero_iff.mpr
    ((axial_norm _).symm ▸ bound),mem_range_self _⟩)
  obtain ⟨L,hL,eq⟩ := fF (t/r) (abs_le.mp bound)
  refine ⟨_,Finset.mem_image_of_mem _ hL,?_⟩
  change hr (w (D.symm (axialPoint t))) = L (a t)
  rw [ax,keep,av]
  exact (hr.apply_symm_apply _).trans eq

/-- It suffices to find the rectangular model at a radius in any prescribed
inward collar of the unit sphere. -/
theorem polygonalization_of_collar_rectangles
    (models : ∀ h : R3 ≃ₜ R3, PLAt h (axialPoint (-1)) → PLAt h (axialPoint 1) →
      ∀ η ∈ Ioo (0:ℝ) 1, ∃ r ∈ Ioo η 1, Nonempty (MarkedRectangleAt h r)) :
    PolygonalizesAxis := by
  intro h hl hr
  obtain ⟨d,hd,extend⟩ := extend_inner_polar_trace h hl hr
  have hη : 1-d ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hd.2,sub_lt_self _ hd.1⟩
  obtain ⟨r,br,⟨C⟩⟩ := models h hl hr (1-d) hη
  obtain ⟨W,support,poly⟩ := C.polygonalize (hη.1.trans br.1)
  exact ⟨W,extend r br W support poly⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
