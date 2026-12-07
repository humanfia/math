import Mathlib
import Submission.AmbientHomeomorph

noncomputable section

namespace Submission

theorem schoenflies (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (_hcont : Continuous r) (_hinj : Function.Injective r) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      h '' Set.range r = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  letI : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hr : Topology.IsClosedEmbedding r := _hcont.isClosedEmbedding _hinj
  have hJcompact : IsCompact (Set.range r) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image _hcont
  have hJclosed : IsClosed (Set.range r) := hJcompact.isClosed
  have hJordan : JordanDomainData r := jordanDomainData r hr hJcompact hJclosed
  let ambientData := jordanAmbientHomeomorphData hJordan
  refine ⟨ambientData.homeomorph.symm, ?_⟩
  rw [← ambientData.sphere_image]
  exact ambientData.homeomorph.toEquiv.symm_image_image _

end Submission
