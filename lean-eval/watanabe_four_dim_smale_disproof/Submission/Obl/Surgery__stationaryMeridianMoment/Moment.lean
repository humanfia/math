import Submission.Obl.Surgery__stationaryMeridianMoment.Release

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Moment

open Submission.Lib.SurgeryVertex Submission.Lib.StaticSurgeryCoordinates
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open Coordinates Excursion Readouts Area.StaticVertexFields MeridianForm PrismFaces Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section

private theorem circle_neg (z : ℂ) : circle (-z) = -circle z := by
  simp [circle_eq, NormedSpace.normalize_neg]

private theorem neg_row {n : ℕ} {b : Local n → Plane} (x : Local n) (hb : DifferentiableAt ℝ b x) :
    pullCircle (fun y ↦ -b y) x = pullCircle b x := by
  unfold pullCircle
  change (circleRow (-(b x))).comp (fderiv ℝ (-b) x) = _
  rw [hb.hasFDerivAt.neg.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp [circleRow,sub_eq_add_neg,add_comm]

variable (S : Stationary) (F : S.Flags)

theorem original_value {x : Local 4} (hx : x ∈ domain S) :
    Box.value (Flatten.selected S F 0) x = S.density F true x := by
  let point c (y : Local 4) := S.position F true (pagePoint y) c
  let a (y : Local 4) := circle ((point .tunnel y).fst - (-1))
  let b (y : Local 4) := circle ((point .peg y).fst - 1)
  let v (y : Local 4) := sphere (point .mark y)
  have hp c : ContDiff ℝ ∞ (point c) := (position_smooth S F true c).comp smooth_page
  have hs c := position_clear S F c true (p := pagePoint x) hx
  have han : (point .tunnel x).fst - (-1) ≠ 0 := norm_pos_iff.mp (hs .tunnel)
  have hbn : (point .peg x).fst - 1 ≠ 0 := norm_pos_iff.mp (hs .peg)
  have hvn : point .mark x ≠ 0 := norm_pos_iff.mp (hs .mark)
  have hz c : ContDiff ℝ ∞ (fun y ↦ (point c y).fst) := (WithLp.fstL 2 ℝ ℂ ℝ).contDiff.comp (hp c)
  have ha : DifferentiableAt ℝ a x := by
    change DifferentiableAt ℝ (circle ∘ (fun y ↦ (point .tunnel y).fst - (-1))) x
    exact ((smooth_circle han).differentiableAt (by simp)).comp x
      (((hz .tunnel).sub (contDiff_const (c := (-1:ℂ)))).differentiable (by simp) x)
  have hb : DifferentiableAt ℝ b x := by
    change DifferentiableAt ℝ (circle ∘ (fun y ↦ (point .peg y).fst - 1)) x
    exact ((smooth_circle hbn).differentiableAt (by simp)).comp x
      (((hz .peg).sub (contDiff_const (c := (1:ℂ)))).differentiable (by simp) x)
  have hv : DifferentiableAt ℝ v x :=
    ((smooth_sphere hvn).comp x (hp .mark).contDiffAt).differentiableAt (by simp)
  have he : Flatten.selected S F 0 = MeridianForm.read a (fun y ↦ -b y) v := by
    funext y
    simp only [Flatten.selected,leftRaw,rightRaw,pointRaw,clock,Flatten.physical,
      Real.smoothTransition.zero,Area.TunnelAxes.deform_zero,sub_zero,one_smul,zero_smul,
      add_zero,MeridianForm.read,a,b,v,point]
    rw [sub_neg_eq_add, sub_neg_eq_add, add_comm 1, ← circle_neg, neg_sub]
  rw [Box.value,he,pull_rows (a := a) (b := fun y ↦ -b y) (v := v) ha hb.neg hv,
    neg_row x hb,wedge_apply]
  simp only [End.frame_eq]
  rfl

/-- Identification of the full switched-minus-ordinary moment with its
calibrated integrand, for every choice of smooth separated flags. -/
theorem eq_end : S.moment F = ∫ x in domain S, End.density S F x := by
  rw [Area.Unswitched.moment]
  change (∫ x in domain S, S.density F true x) = _
  calc
    _ = ∫ x in domain S, Box.value (Flatten.selected S F 0) x :=
      setIntegral_congr_fun (measurable_domain S) fun _ hx ↦ (original_value S F hx).symm
    _ = ∫ x in domain S, Box.value (Flatten.selected S F 1) x := (Flatten.invariance S F).symm
    _ = Box.integral (baseLow S) (baseHigh S 1) (Box.slice (Release.family S F) 0 0) := by
      rw [PrismFaces.restrict le_rfl _ (fun _ ↦ Release.hole_zero S F 0)]
      exact setIntegral_congr_fun (measurable_domain S) fun _ hx ↦
        (Flatten.value_congr (Release.initial S F hx)).symm
    _ = Box.integral (baseLow S) (baseHigh S 1) (Box.slice (Release.family S F) 0 1) :=
      (Release.released S F).symm
    _ = _ := by
      rw [PrismFaces.restrict le_rfl _ (fun _ ↦ Release.hole_zero S F 1)]
      exact setIntegral_congr_fun (measurable_domain S) fun _ hx ↦
        (Flatten.value_congr (Release.endpoint S F hx)).trans (End.value S F hx)

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Moment
