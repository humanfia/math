-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/ReflectedForms.lean.
import Mathlib
import Submission.Obl.Surgery__localizedTetrahedronTori.VertexDirections
import Submission.Obl.Surgery__localizedTetrahedronTori.MovingVertices

/-! The two reflections in a paired meridian act on its normalized
three-form by the product of their determinants. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.ReflectedForms

open Submission.Lib.TetrahedronIntegral
open RoundLink PhysicalNormals VertexDirections
open scoped ContDiff

noncomputable section

private abbrev coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

def linear (n : ℕ) (i : Fin 4) : coord n →L[ℝ] coord n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k ↦ (if k.val = 0 then orientation i else 1) • EuclideanSpace.proj k)

def pair (i j : Fin 4) : LinkPair →L[ℝ] LinkPair := (linear 2 i).prodMap (linear 3 j)

theorem linear_apply (n i) (v : coord n) (k : Fin n) :
    linear n i v k = (if k.val = 0 then orientation i else 1) * v k := rfl

theorem pair_apply (i j) (p : LinkPair) :
    pair i j p = (reflectPlane i p.1,reflectSpace j p.2) := by
  apply Prod.ext
  · ext k
    change linear 2 i p.1 k = _
    fin_cases k <;> simp [linear_apply,reflectPlane]
  · ext k
    change linear 3 j p.2 k = _
    fin_cases k <;> simp [linear_apply,reflectSpace]

open private linkProductForm_apply phaseCovector circleCovector sphereCovector pairMinor_apply
  from Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink.IntrinsicLink

private theorem phase (i j : Fin 4) (p v : LinkPair) :
    phaseCovector (pair i j p) (pair i j v) = orientation i * phaseCovector p v := by
  simp [pair_apply,phaseCovector,circleCovector,reflectPlane]
  ring

private theorem area (i j : Fin 4) (p v w : LinkPair) :
    linkSphereArea (pair i j p) ![pair i j v,pair i j w] =
      orientation j * linkSphereArea p ![v,w] := by
  simp [pair_apply,linkSphereArea,sphereCovector,pairMinor_apply,reflectSpace]
  ring

theorem form (i j : Fin 4) (p : LinkPair) :
    (linkProductForm (pair i j p)).compContinuousLinearMap (pair i j) =
      (orientation i * orientation j) • linkProductForm p := by
  ext w
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.smul_apply,
    linkProductForm_apply,Function.comp_apply,phase,area,smul_eq_mul]
  ring

theorem pull_form {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (i j : Fin 4)
    {g : X → LinkPair} {x : X} (hg : DifferentiableAt ℝ g x) :
    pull (pair i j ∘ g) linkProductForm x = (orientation i * orientation j) • pull g linkProductForm x := by
  let _ : ContinuousSMul ℝ LinkPair := Prod.continuousSMul
  rw [pull, Function.comp_apply, fderiv_comp _ (pair i j).differentiableAt hg, (pair i j).fderiv]
  ext w
  exact congrArg (fun A : LinkPair [⋀^Fin 3]→L[ℝ] ℝ ↦ A (fun k ↦ fderiv ℝ g x (w k))) (form i j (g x))

end

end Submission.Obl.Surgery__localizedTetrahedronTori.ReflectedForms
