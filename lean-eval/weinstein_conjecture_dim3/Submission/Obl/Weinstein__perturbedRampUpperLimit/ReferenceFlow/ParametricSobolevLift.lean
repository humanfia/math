-- Adapted from this LOT tree, o058/x0145 at 1190b0f, ParametricSobolevLift.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SobolevLift
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth parameter dependence of the first elliptic regularity gain -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SobolevLift

open Set Filter Function
open scoped Topology ContDiff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Lift a smooth family of solutions to the next graph domain. The large
smooth part of the field is fixed on each parameter neighborhood. -/
theorem smooth_quadratic_gain (J : X →L[ℝ] Y) (inj : Injective J) (dense : DenseRange J) (S : Y ≃L[ℝ] X)
    (B : X →L[ℝ] X →L[ℝ] Y) (L R : X →L[ℝ] X →L[ℝ] X)
    (left : ∀ e w, J (L e w) = B e (S (J w)))
    (right : ∀ e w, J (R e w) = B (S (J w)) e)
    (x f : ℝ → X) (hx : ContDiff ℝ ∞ x) (hf : ContDiff ℝ ∞ f)
    (eqn : ∀ t, S.symm (x t) + B (x t) (x t) = J (f t)) :
    ∃ w : ℝ → X, ContDiff ℝ ∞ w ∧ ∀ t, S (J (w t)) = x t := by
  choose w hw using fun t => quadratic_gain J dense S B L R left right (x t) (f t) (eqn t)
  refine ⟨w,contDiff_iff_contDiffAt.mpr (fun t => ?_),hw⟩
  let I := S.toContinuousLinearMap.comp J
  let idX := ContinuousLinearMap.id ℝ X
  let K (e : X) := idX + L e
  have id_inv : idX.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ X,rfl⟩
  have ik : (K 0).IsInvertible := by simpa [K] using id_inv
  have cK : ContDiff ℝ ∞ K := contDiff_const.add L.contDiff
  have near := (cK.continuous.tendsto 0).eventually ik.eventually_nhds
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp near
  have denseI : DenseRange I := S.surjective.denseRange.comp dense S.continuous
  obtain ⟨z,hz⟩ := denseI.exists_dist_lt (x t) hδ
  let e (s : ℝ) := x s-I z
  have he : ContDiff ℝ ∞ e := hx.sub contDiff_const
  have small : (K (e t)).IsInvertible := hball (by simpa only [e,dist_zero_right,← dist_eq_norm] using hz)
  have ki : ContDiffAt ℝ ∞ (fun q : X →L[ℝ] X => q.inverse) (K (e t)) := small.contDiffAt_map_inverse
  have Kt : ContDiffAt ℝ ∞ (fun s => (K (e s)).inverse) t := by
    simpa only [Function.comp_def] using ki.comp t (cK.comp he).contDiffAt
  let src (s : ℝ) := f s - R (x s) z
  have hs : ContDiff ℝ ∞ src := hf.sub ((R.contDiff.comp hx).clm_apply contDiff_const)
  apply (Kt.clm_apply hs.contDiffAt).congr_of_eventuallyEq
  filter_upwards [((cK.comp he).continuous.tendsto t).eventually small.eventually_nhds] with s hi
  apply (hi.inverse_apply_eq.mpr _).symm
  change f s-R (x s) z = w s+L (e s) (w s)
  apply inj
  rw [map_sub,map_add,right,left,hw]
  have bj : B (x s) (x s) = B (e s) (x s) + B (I z) (x s) := by
    rw [← add_apply,← B.map_add]
    simp only [e,sub_add_cancel]
  have jy : J (w s) = S.symm (x s) := (S.symm_apply_eq.mpr (hw s).symm).symm
  rw [jy,← eqn,bj]
  change S.symm (x s)+(B (e s) (x s)+B (I z) (x s))-B (I z) (x s) = _
  abel

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SobolevLift
