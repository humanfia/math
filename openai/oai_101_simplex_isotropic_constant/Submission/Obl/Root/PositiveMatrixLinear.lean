import Submission.Obl.Root.HazardCoordinates
import Submission.Obl.Root.DensityLone

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The invertible Euclidean linear map defined by a positive definite matrix. -/
noncomputable def positiveMatrixEquiv (P : PositiveMatrix ι) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  (ContinuousLinearEquiv.unitsEquiv ℝ (EuclideanSpace ℝ ι))
    ((P.property.isUnit.map (Matrix.toEuclideanCLM (𝕜 := ℝ))).unit)

lemma positiveMatrixEquiv_clm (P : PositiveMatrix ι) :
    (positiveMatrixEquiv P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (P.val : Matrix ι ι ℝ) := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι => L x)
    (P.property.isUnit.map (Matrix.toEuclideanCLM (𝕜 := ℝ))).unit_spec

lemma continuous_positiveMatrixEquiv_clm :
    Continuous (fun P : PositiveMatrix ι =>
      (positiveMatrixEquiv P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) := by
  simp_rw [positiveMatrixEquiv_clm]
  have h : Continuous (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact h.comp (continuous_subtype_val.comp continuous_subtype_val)

set_option synthInstance.maxHeartbeats 200000 in
lemma continuous_positiveMatrixEquiv_symm_clm :
    Continuous (fun P : PositiveMatrix ι =>
      ((positiveMatrixEquiv P).symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) := by
  rw [continuous_iff_continuousAt]
  intro P
  have hi : ContinuousAt Ring.inverse
      (positiveMatrixEquiv P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    NormedRing.inverse_continuousAt
      ((ContinuousLinearEquiv.unitsEquiv ℝ (EuclideanSpace ℝ ι)).symm (positiveMatrixEquiv P))
  have h := hi.comp (f := fun Q : PositiveMatrix ι =>
    (positiveMatrixEquiv Q : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
    (continuous_positiveMatrixEquiv_clm.continuousAt (x := P))
  simpa only [Function.comp_def, ContinuousLinearMap.ringInverse_equiv,
    ContinuousLinearMap.inverse_equiv] using h

/-- The affine maps and their inverses are bounded on compact sets of positive matrices. -/
theorem positiveMatrixEquiv_compact_bounds {K : Set (PositiveMatrix ι)} (hK : IsCompact K) :
    ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧ ∀ P ∈ K,
      ‖(positiveMatrixEquiv P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ ≤ M ∧
      ‖((positiveMatrixEquiv P).symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ ≤ N := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image continuous_positiveMatrixEquiv_clm.norm.continuousOn
  obtain ⟨N, hN⟩ := hK.bddAbove_image continuous_positiveMatrixEquiv_symm_clm.norm.continuousOn
  exact ⟨max 0 M, max 0 N, le_max_left _ _, le_max_left _ _, fun P hP =>
    ⟨(hM ⟨P, hP, rfl⟩).trans (le_max_right _ _),
      (hN ⟨P, hP, rfl⟩).trans (le_max_right _ _)⟩⟩

end Submission.Obl.Root
