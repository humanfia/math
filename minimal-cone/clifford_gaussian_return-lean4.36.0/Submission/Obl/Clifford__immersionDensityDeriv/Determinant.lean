import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace

open Module
open scoped ContDiff

noncomputable section
namespace Submission.Obl.Clifford__immersionDensityDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Evaluating the multilinear determinant on the images of a basis gives
smoothness, and replacing one vector at a time gives the trace at the identity. -/
theorem det_contDiff_fderiv_one :
    ContDiff ℝ ∞ (fun B : E →L[ℝ] E => B.det) ∧
    ∀ K : E →L[ℝ] E, fderiv ℝ (fun B : E →L[ℝ] E => B.det) 1 K =
      LinearMap.trace ℝ E K.toLinearMap := by
  let b := finBasis ℝ E
  let d : ContinuousMultilinearMap ℝ (fun _ : Fin (finrank ℝ E) => E) ℝ :=
    ⟨b.det.toMultilinearMap, by
      change Continuous (fun v : Fin (finrank ℝ E) → E => (b.toMatrix v).det)
      exact (continuous_matrix (fun i j =>
        (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))).matrix_det⟩
  let L : (E →L[ℝ] E) →L[ℝ] (Fin (finrank ℝ E) → E) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ E (b i)
  have hd : (fun B : E →L[ℝ] E => B.det) = d ∘ L := by
    funext B
    change LinearMap.det B.toLinearMap = b.det (B.toLinearMap ∘ b)
    rw [b.det_comp, b.det_self, mul_one]
  rw [hd]
  refine ⟨d.contDiff.comp L.contDiff, fun K => ?_⟩
  rw [((d.hasFDerivAt (L 1)).comp 1 L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.linearDeriv_apply, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b.det (Function.update b i (K (b i))) = b.repr (K (b i)) i
  rw [b.det_apply, b.toMatrix_update, b.toMatrix_self]
  simpa [Matrix.one_apply] using
    Matrix.det_updateCol_sum (1 : Matrix _ _ ℝ) i (b.repr (K (b i)))

end Submission.Obl.Clifford__immersionDensityDeriv
