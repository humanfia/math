import Mathlib
import Submission.Lib.TetrahedronDegree
import Submission.Lib.TetrahedronIntegral
import Submission.Obl.Configuration__tetrahedronSignedAreaFormula.EdgeCharts
import Submission.Obl.Configuration__tetrahedronSignedAreaFormula.MinorIntegral
import Submission.Obl.Configuration__tetrahedronSignedAreaFormula.RadialMeasure

/-!
# The signed area formula for the tetrahedron

The six directions have a finite cover by smooth expressions in bounded
fractional coordinates. This gives absolute integrability of the framed
Jacobian. Applying change of variables after adjoining six radii computes
the normalized integral from the almost-everywhere signed count.
-/

namespace Submission.Obl.Configuration__tetrahedronSignedAreaFormula

open Set MeasureTheory
open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronDegree Submission.Lib.DiskAngular

noncomputable section

private def parameterLinear : Total →L[ℝ] Base :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

private def vertexLinear (i : Fin 4) : Total →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 4 ↦ EuclideanSpace.proj ⟨2 + 4*i.val + j.val, by omega⟩)

private theorem cover_edge {p : SmoothLoop} (g : DirectionMap p) (e : Fin 6) :
    FractionCover configurationInterior (edgeMap g e) := by
  let a : Fin 4 := ![0,0,0,1,1,2] e
  let b : Fin 4 := ![1,2,3,2,3,3] e
  apply cover_pair g parameterLinear (vertexLinear a) (vertexLinear b)
  · exact fun _ hz ↦ (interior_subset hz).1
  · intro z hz
    apply hz.2.ne
    change (![0,0,0,1,1,2] e : Fin 4) ≠ ![1,2,3,2,3,3] e
    fin_cases e <;> decide

private theorem continuous_frame (j : Fin 3) : Continuous (fun x : E ↦ sphereFrame x j) := by
  fin_cases j <;> simp [sphereFrame] <;> fun_prop

/-- The singularities of the pair projections and the noncompact ends
both give finite absolute integral in the six-edge determinant. -/
theorem integrableOn_jacobian {p : SmoothLoop} (g : DirectionMap p) :
    IntegrableOn (jacobian g) configurationInterior := by
  let f (z : Total) (e : Fin 6) := edgeMap g e z
  let w (i : Fin 18) (y : Fin 6 → E) : (Fin 6 → E) →L[ℝ] ℝ :=
    let ej : Fin 6 × Fin 3 := finProdFinEquiv.symm i
    (innerSL ℝ (sphereFrame (y ej.1) ej.2)).comp (ContinuousLinearMap.proj ej.1)
  have hw (i) : Continuous (w i) := by
    let ej : Fin 6 × Fin 3 := finProdFinEquiv.symm i
    exact ((innerSL ℝ).continuous.comp ((continuous_frame ej.2).comp (continuous_apply ej.1))).clm_comp_const _
  have hf : FractionCover configurationInterior f := FractionCover.pi_fin (cover_edge g)
  apply (hf.integrableOn_det open_configurationInterior w hw).congr_fun _ open_configurationInterior.measurableSet
  intro z hz
  have hd : DifferentiableAt ℝ f z := differentiableAt_pi.mpr
    (fun e ↦ (edge_smooth_unit g (interior_subset hz) e).1.differentiableAt (by simp))
  apply congrArg Matrix.det
  ext i j
  let ej : Fin 6 × Fin 3 := finProdFinEquiv.symm i
  have he : fderiv ℝ (edgeMap g ej.1) z =
      (ContinuousLinearMap.proj ej.1).comp (fderiv ℝ f z) := fderiv_apply hd ej.1
  change inner ℝ (sphereFrame (edgeMap g ej.1 z) ej.2) ((fderiv ℝ f z
    (EuclideanSpace.basisFun (Fin 18) ℝ j)) ej.1) =
    inner ℝ (sphereFrame (edgeMap g ej.1 z) ej.2) (fderiv ℝ (edgeMap g ej.1) z
      (EuclideanSpace.basisFun (Fin 18) ℝ j))
  rw [he]
  rfl

end

end Submission.Obl.Configuration__tetrahedronSignedAreaFormula

theorem Submission.Configuration.tetrahedronSignedAreaFormula : ∀ (p : Submission.Lib.TetrahedronIntegral.SmoothLoop) (G : Submission.Lib.TetrahedronDegree.DirectionMap p) (k : ℤ), Submission.Lib.TetrahedronDegree.HasSignedCount G k → Submission.Lib.TetrahedronDegree.pullbackIntegral G = (k : ℝ) := by
  intro p G k h
  exact Submission.Obl.Configuration__tetrahedronSignedAreaFormula.signed_area_of_integrable G k h
    (Submission.Obl.Configuration__tetrahedronSignedAreaFormula.integrableOn_jacobian G)
