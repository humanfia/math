-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/Unswitched.lean.
-- Adapted from: here:o050
import Submission.Lib.SurgeryVertex
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The unswitched stationary density has zero height column everywhere. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.Unswitched

open Submission.Lib.SurgeryVertex MeasureTheory
noncomputable section

private theorem kernel_of_line {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (g : E → W) (x u : E)
    (h : ∀ t : ℝ, g (x+t • u) = g x) : fderiv ℝ g x u = 0 := by
  by_cases hd : DifferentiableAt ℝ g x
  · have hl : HasDerivAt (fun t : ℝ ↦ x+t • u) u 0 := by
      simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const u).const_add x)
    have hd' : HasFDerivAt g (fderiv ℝ g x) (x+(0:ℝ) • u) := by simpa using hd.hasFDerivAt
    have he : HasDerivAt (g ∘ (fun t : ℝ ↦ x+t • u)) (fderiv ℝ g x u) 0 :=
      hd'.comp_hasDerivAt (f := fun t : ℝ ↦ x+t • u) 0 hl
    have hc : HasDerivAt (fun t : ℝ ↦ g (x+t • u)) 0 0 :=
      (hasDerivAt_const (0:ℝ) (g x)).congr_of_eventuallyEq (Filter.Eventually.of_forall h)
    exact he.unique hc
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

private def height : Local 4 := Pi.basisFun ℝ (Fin 4) 3

private theorem spatial (x : Local 4) (t : ℝ) :
    (pagePoint (x+t • height)).2 = (pagePoint x).2 := by
  delta pagePoint
  simp [height,Pi.basisFun_apply,Pi.add_apply,Pi.smul_apply]

theorem density_zero (S : Stationary) (F : S.Flags) (x : Local 4) : S.density F false x = 0 := by
  have hk {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) :
      fderiv ℝ (fun z ↦ f (pagePoint z).2) x height = 0 :=
    kernel_of_line _ _ _ (fun t ↦ congrArg f (spatial x t))
  have hC (g : V → Plane) : pullCircle (fun z ↦ g (pagePoint z).2) x height = 0 := by
    change circleRow _ (fderiv ℝ _ x height) = 0
    rw [hk g,map_zero]
  have hS (i : Fin 2) : pullSphere (fun z ↦ sphere (pagePoint z).2) x i height = 0 := by
    change sphereRows _ i (fderiv ℝ _ x height) = 0
    rw [hk sphere,map_zero]
  apply Matrix.det_eq_zero_of_column_eq_zero (3 : Fin 4)
  intro i
  fin_cases i
  · exact hC (fun v ↦ circle (v.fst-(-1)))
  · exact hC (fun v ↦ circle (v.fst-1))
  · exact hS 0
  · exact hS 1

theorem moment (S : Stationary) (F : S.Flags) :
    S.moment F = ∫ x in pagePoint ⁻¹' body false S.push.r S.push.R, S.density F true x := by
  delta Stationary.moment
  simp only [density_zero,MeasureTheory.integral_zero,sub_zero]

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.Unswitched
