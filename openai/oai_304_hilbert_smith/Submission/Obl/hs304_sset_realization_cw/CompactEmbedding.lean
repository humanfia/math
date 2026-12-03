import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas

open Set Topology

namespace Submission.Obl.hs304_sset_realization_cw

/-- A saturated subset on which a compact-to-Hausdorff map is injective embeds in the target.
No openness of the subset is needed. -/
lemma isEmbedding_on_saturated
    {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [T2Space B] {f : A → B} (hf : Continuous f)
    {s : Set A} (hinj : InjOn f s) (hsat : f ⁻¹' (f '' s) = s) :
    IsEmbedding (fun x : s ↦ f x.1) := by
  let e : s ≃ₜ f ⁻¹' (f '' s) := Homeomorph.setCongr hsat.symm
  have hinj' : Function.Injective ((f '' s).restrictPreimage f) := by
    intro x y h
    apply Subtype.ext
    apply hinj
    · simpa only [hsat] using x.2
    · simpa only [hsat] using y.2
    · exact congrArg Subtype.val h
  have hemb : IsEmbedding ((f '' s).restrictPreimage f) :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap
      hf.restrictPreimage hinj' (hf.isClosedMap.restrictPreimage (f '' s))).isEmbedding
  exact IsEmbedding.subtypeVal.comp (hemb.comp e.isEmbedding)

end Submission.Obl.hs304_sset_realization_cw
