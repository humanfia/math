import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.TensorEvaluation

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
open SystemGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Compactness supplies a finite smooth spanning family with smooth coefficients. -/
lemma exists_smoothSpanningFrame :
    ∃ (κ : Type) (_ : Fintype κ), Nonempty (SmoothSpanningFrame (I := I) (M := M) κ) := by
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] Sys.Rn n := ContinuousLinearEquiv.ofFinrankEq (by simp [Sys.Rn, n])
  obtain ⟨A, pt, hch, -, hσ⟩ := exists_system_atlas (I := I) (M := M) e
  letI := A.instFintype
  refine ⟨A.ι × Fin n, inferInstance, ⟨partitionSpanningFrame (Module.finBasis ℝ E)
    pt A.σ hσ ?_ A.σ_sum⟩⟩
  intro i
  have h := A.σ_supp i
  rwa [hch i, euclideanChart_source] at h

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
