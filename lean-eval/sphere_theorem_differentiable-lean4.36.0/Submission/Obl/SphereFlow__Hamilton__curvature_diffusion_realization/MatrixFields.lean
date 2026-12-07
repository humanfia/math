import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.SpatialMaximum
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.MetricTransport

open Set Filter Finset
open scoped Topology ContDiff Matrix
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__PIC__adapted_frame_model

variable {n : ℕ}

/-- A matrix as a continuous operator on coordinate vectors. -/
noncomputable def matrixOperator (A : Matrix (Fin n) (Fin n) ℝ) : Vec n →L[ℝ] Vec n :=
  (Matrix.toLin' A).toContinuousLinearMap

theorem matrixOperator_apply (A : Matrix (Fin n) (Fin n) ℝ) (v : Vec n) (i : Fin n) :
    matrixOperator A v i = ∑ j, A i j * v j := rfl

theorem matrixOperator_unit (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixOperator A (unitVector j) i = A i j := by
  simp [matrixOperator_apply, unitVector, Pi.single_apply]

/-- A matrix as a continuous bilinear form on coordinate vectors. -/
noncomputable def matrixForm (A : Matrix (Fin n) (Fin n) ℝ) : Vec n →L[ℝ] Vec n →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toBilin' A)).toContinuousLinearMap

theorem matrixForm_apply (A : Matrix (Fin n) (Fin n) ℝ) (v w : Vec n) :
    matrixForm A v w = ∑ i, ∑ j, v i * A i j * w j := Matrix.toBilin'_apply A v w

theorem matrixForm_unit (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixForm A (unitVector i) (unitVector j) = A i j := Matrix.toBilin'_single A i j

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive definiteness makes a finite-dimensional bilinear form invertible. -/
theorem form_isInvertible_of_positive [FiniteDimensional ℝ E]
    (G : E →L[ℝ] E →L[ℝ] ℝ) (hG : ∀ v, G v v = 0 → v = 0) : G.IsInvertible := by
  have hinj : Function.Injective G := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    exact hG v (by rw [hv]; rfl)
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq,
      Subspace.dual_finrank_eq]
  have hsurj : Function.Surjective G :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact ⟨(LinearEquiv.ofBijective G.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩

/-- Converting smooth matrix entries into an operator preserves smoothness. -/
theorem contDiffOn_matrixOperator {U : Set E} {k : WithTop ℕ∞}
    {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ k (fun y => A y i j) U) :
    ContDiffOn ℝ k (fun y => matrixOperator (A y)) U := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_pi.mpr
  intro i
  simp only [matrixOperator_apply]
  exact ContDiffOn.sum fun j _ => (hA i j).mul contDiffOn_const

/-- Converting smooth metric coefficients into a bilinear form preserves smoothness. -/
theorem contDiffOn_matrixForm {U : Set E} {k : WithTop ℕ∞}
    {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ k (fun y => A y i j) U) :
    ContDiffOn ℝ k (fun y => matrixForm (A y)) U := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  simp only [matrixForm_apply]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (contDiffOn_const.mul (hA i j)).mul contDiffOn_const

/-- Differentiating a family of bilinear forms and then evaluating commutes. -/
theorem fderiv_bilinear_apply {G : E → Vec n →L[ℝ] Vec n →L[ℝ] ℝ} {y : E}
    (hG : DifferentiableAt ℝ G y) (v : E) (a b : Vec n) :
    fderiv ℝ (fun z => G z a b) y v = fderiv ℝ G y v a b := by
  rw [fderiv_clm_apply (hG.clm_apply (differentiableAt_const a)) (differentiableAt_const b),
    fderiv_clm_apply hG (differentiableAt_const a)]
  simp

/-- A bilinear identity may be checked on the coordinate unit vectors. -/
theorem bilinear_eq_of_unit (G H : Vec n →L[ℝ] Vec n →L[ℝ] ℝ)
    (h : ∀ i j, G (unitVector i) (unitVector j) = H (unitVector i) (unitVector j)) : G = H := by
  have hv (v : Vec n) : (∑ i, v i • unitVector i) = v := by
    ext j
    simp [unitVector, Pi.single_apply]
  ext v w
  rw [← hv v, ← hv w]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    h]

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
