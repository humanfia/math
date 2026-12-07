import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SurfacePackage
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.PathCoverManifold
import Submission.LeanPool.JacobianDiffgeo.Surface.Identity

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A nonzero differential rules out constancy. -/
theorem nonconstant_of_mfderiv_ne_zero {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {P : X → ℂ} {a : X}
    (hP : mfderiv 𝓘(ℂ) 𝓘(ℂ) P a ≠ 0) : ¬ ∃ z, ∀ x, P x = z := by
  rintro ⟨z, hz⟩
  have he : P = fun _ => z := funext hz
  exact hP (by rw [he, mfderiv_const])

/-- A surface carrying a nonconstant holomorphic function is noncompact. -/
theorem noncompact_of_holomorphic_function {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X]
    {P : X → ℂ} (hP : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω P) (hn : ¬ ∃ z, ∀ x, P x = z) :
    NoncompactSpace X := by
  apply not_compactSpace_iff.mp
  intro hcompact
  letI : CompactSpace X := hcompact
  have hs := RS.surjective_of_not_const hP hn
  have hc : IsCompact (univ : Set ℂ) := by
    rw [← range_eq_univ.mpr hs]
    exact isCompact_range hP.continuous
  exact NoncompactSpace.noncompact_univ hc

scoped instance {c z : ℂ} {E : ℂ → ℂ} {V : Set ℂ}
    (D : ParabolicContinuationSurface c z E V) : ConnectedSpace D.space :=
  isConnected_iff_connectedSpace.mp D.connected

scoped instance {c z : ℂ} {E : ℂ → ℂ} {V : Set ℂ}
    (D : ParabolicContinuationSurface c z E V) : NoncompactSpace D.space :=
  noncompact_of_holomorphic_function D.first_holomorphic
    (nonconstant_of_mfderiv_ne_zero D.regular_at_point)

theorem PathCover.noncompact_of_holomorphic_function
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [ConnectedSpace X] (a : X) {P : X → ℂ}
    (hP : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω P) (hn : ¬ ∃ z, ∀ x, P x = z) :
    NoncompactSpace (PathCover a) := by
  apply Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.noncompact_of_holomorphic_function
    (hP.comp (contMDiff_proj a))
  rintro ⟨z, hz⟩
  apply hn
  refine ⟨z, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := complex_proj_surjective a x
  exact hz p

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
