import Mathlib
import ChallengeDeps

/-! Closed disk-boundary inclusions and their disjoint unions. -/

namespace Submission.Obl.hs304_high_class_disk_attachment

open CategoryTheory Topology

noncomputable section

/-- The lifted disk carries the usual Hausdorff topology. -/
theorem disk_t2Space (n : ℕ) : T2Space (TopCat.disk.{0} n) := by
  dsimp [TopCat.disk]
  exact Homeomorph.ulift.symm.t2Space

/-- The disk boundary inclusion is a closed embedding in every dimension. -/
theorem diskBoundaryInclusion_isClosedEmbedding (n : ℕ) :
    IsClosedEmbedding (TopCat.diskBoundaryInclusion.{0} n) := by
  let := disk_t2Space n
  exact (TopCat.diskBoundaryInclusion n).hom.continuous.isClosedEmbedding
    ((TopCat.mono_iff_injective (TopCat.diskBoundaryInclusion n)).mp inferInstance)

/-- Disjoint unions preserve closed embeddings when the index is unchanged. -/
theorem sigmaMap_isClosedEmbedding {ι : Type*} {A B : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    (f : ∀ i, A i → B i) (hf : ∀ i, IsClosedEmbedding (f i)) :
    IsClosedEmbedding (Sigma.map id f) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_sigma_map.mpr (fun i => (hf i).continuous))
    (Function.Injective.sigma_map Function.injective_id (fun i => (hf i).injective))
  intro s hs
  apply isClosed_sigma_iff.mpr
  intro i
  have he : Sigma.mk i ⁻¹' (Sigma.map id f '' s) = f i '' (Sigma.mk i ⁻¹' s) := by
    ext b
    constructor
    · rintro ⟨⟨k, a⟩, ha, hab⟩
      have hki : k = i := congrArg Sigma.fst hab
      subst k
      exact ⟨a, ha, sigma_mk_injective hab⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨i, a⟩, ha, rfl⟩
  exact he.symm ▸ (hf i).isClosedMap _ ((isClosed_sigma_iff.mp hs) i)

end

end Submission.Obl.hs304_high_class_disk_attachment
