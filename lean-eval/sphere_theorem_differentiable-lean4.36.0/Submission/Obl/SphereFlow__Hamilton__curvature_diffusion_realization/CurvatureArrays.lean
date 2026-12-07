import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Coordinates
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.FrameCalculus
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.MatrixFields

open Set Finset
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lowering the output of the trilinear curvature map. -/
noncomputable def lowerCurvature (G : E →L[ℝ] E →L[ℝ] ℝ)
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) :
    E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun v := {
    toFun := fun w => {
      toFun := fun z => (G (R v w z)).toLinearMap
      map_add' := by intro z z'; ext a; simp
      map_smul' := by intro c z; ext a; simp }
    map_add' := by intro w w'; ext z a; simp
    map_smul' := by intro c w; ext z a; simp }
  map_add' := by intro v v'; ext w z a; simp
  map_smul' := by intro c v; ext w z a; simp

noncomputable def intrinsicArray {n : ℕ} (G : E →L[ℝ] E →L[ℝ] ℝ)
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (V : Fin n → E) :
    Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k l => G (R (V i) (V j) (V l)) (V k)

theorem intrinsicArray_combination {n : ℕ} (G : E →L[ℝ] E →L[ℝ] ℝ)
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (V : Fin n → E)
    (A : Fin n → Fin n → ℝ) :
    intrinsicArray G R (fun i => ∑ a, A i a • V a) =
      Submission.Obl.SphereFlow__PIC2__curvature_compact.action (intrinsicArray G R V) A := by
  funext i j k l
  exact Submission.Obl.SphereFlow__PIC2__curvature_compact.quadrilinear_combination
    (lowerCurvature G R) V (A i) (A j) (A k) (A l)

theorem intrinsicArray_basis {n : ℕ} (G : E →L[ℝ] E →L[ℝ] ℝ)
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (e : Module.Basis (Fin n) ℝ E)
    (V : Fin n → E) :
    intrinsicArray G R V = Submission.Obl.SphereFlow__PIC2__curvature_compact.action
      (intrinsicArray G R e) (fun i => e.repr (V i)) := by
  convert intrinsicArray_combination G R e (fun i => e.repr (V i)) using 1
  congr 1
  funext i
  exact (e.sum_repr (V i)).symm

theorem metric_combination {n : ℕ} (G : E →L[ℝ] E →L[ℝ] ℝ) (V : Fin n → E)
    (a b : Fin n → ℝ) :
    G (∑ i, a i • V i) (∑ j, b j • V j) =
      matrixForm (fun i j => G (V i) (V j)) a b := by
  rw [matrixForm_apply]
  have h := Submission.Obl.SphereFlow__PIC2__curvature_compact.bilinear_combination (bil G) V a b
  convert h using 1
  · rfl
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change a i * G (V i) (V j) * b j = a i * b j * G (V i) (V j)
  ring

/-- An orthonormal tuple is linearly independent for any bilinear form. -/
theorem gram_identity_linearIndependent {n : ℕ} (G : E →L[ℝ] E →L[ℝ] ℝ)
    (V : Fin n → E) (hV : ∀ i j, G (V i) (V j) = if i = j then 1 else 0) :
    LinearIndependent ℝ V := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h := congrArg (fun v => G v (V i)) hc
  simpa [map_sum, map_smul, hV] using h

variable [FiniteDimensional ℝ E]

/-- A full orthonormal tuple is a basis, also in dimension zero. -/
noncomputable def gramIdentityBasis (G : E →L[ℝ] E →L[ℝ] ℝ)
    (V : Fin (Module.finrank ℝ E) → E)
    (hV : ∀ i j, G (V i) (V j) = if i = j then 1 else 0) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank' V (gram_identity_linearIndependent G V hV) (by simp)

theorem gramIdentityBasis_apply (G : E →L[ℝ] E →L[ℝ] ℝ)
    (V : Fin (Module.finrank ℝ E) → E)
    (hV : ∀ i j, G (V i) (V j) = if i = j then 1 else 0) (i : Fin (Module.finrank ℝ E)) :
    gramIdentityBasis G V hV i = V i := by
  simp only [gramIdentityBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

theorem basis_repr_eq_metric {n : ℕ} (G : E →L[ℝ] E →L[ℝ] ℝ)
    (e : Module.Basis (Fin n) ℝ E) (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0)
    (v : E) (i : Fin n) : e.repr v i = G v (e i) := by
  classical
  have h := congrArg (fun w => G w (e i)) (e.sum_repr v)
  simpa only [map_sum, map_smul, _root_.sum_apply, smul_apply, he, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
