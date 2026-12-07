import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.DiskModel

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- The precise uniformization data used below. Existence of such data is
not asserted here: it is the remaining global analytic input. The chosen
coordinate is required to be unramified at the marked point. -/
def HasPlaneOrDiskCover
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    (P : S → ℂ) (s : S) : Prop :=
  (∃ π : ℂ → S, IsCoveringMap π ∧ Surjective π ∧
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π ∧
    (∀ w : ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) π w ≠ 0) ∧
    π 0 = s ∧ deriv (P ∘ π) 0 ≠ 0) ∨
  (∃ π : continuationDisk → S, IsCoveringMap π ∧
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π ∧
    (∀ w : continuationDisk, mfderiv 𝓘(ℂ) 𝓘(ℂ) π w ≠ 0) ∧
    π continuationDiskCenter = s ∧
    deriv (openDomainExtension continuationDisk (P ∘ π)) 0 ≠ 0)

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
