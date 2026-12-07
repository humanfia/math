import Mathlib

namespace Submission.Obl.hs304_test_map_compactifications

open Set Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Closed subrelations of the pullback of a proper map have proper first projection. -/
theorem proper_fst_of_closed_relation {f : X → Z} (hf : Continuous f)
    {g : Y → Z} (hg : IsProperMap g) {F : Set (X × Y)} (hF : IsClosed F)
    (hrel : ∀ z ∈ F, f z.1 = g z.2) :
    IsProperMap (fun z : F => z.val.1) := by
  have hid : IsProperMap (id : X → X) := (Homeomorph.refl X).isHomeomorph.isProperMap
  have hp : IsProperMap (fun z : F => (z.val.1, g z.val.2)) :=
    (hid.prodMap hg).comp hF.isProperMap_subtypeVal
  have heq : (fun x : X => (x, f x)) ∘ (fun z : F => z.val.1) =
      (fun z : F => (z.val.1, g z.val.2)) := by
    funext z
    exact Prod.ext rfl (hrel z.val z.property)
  apply isProperMap_of_comp_of_inj (continuous_fst.comp continuous_subtype_val)
    (continuous_id.prodMk hf) _ (isEmbedding_graph hf).injective
  change IsProperMap ((fun x : X => (x, f x)) ∘ (fun z : F => z.val.1))
  rwa [heq]

/-- The analogous second projection is proper when the first structural map is proper. -/
theorem proper_snd_of_closed_relation {f : X → Z} (hf : IsProperMap f)
    {g : Y → Z} (hg : Continuous g) {F : Set (X × Y)} (hF : IsClosed F)
    (hrel : ∀ z ∈ F, f z.1 = g z.2) :
    IsProperMap (fun z : F => z.val.2) := by
  have hid : IsProperMap (id : Y → Y) := (Homeomorph.refl Y).isHomeomorph.isProperMap
  have hp : IsProperMap (fun z : F => (f z.val.1, z.val.2)) :=
    (hf.prodMap hid).comp hF.isProperMap_subtypeVal
  have heq : (fun y : Y => (g y, y)) ∘ (fun z : F => z.val.2) =
      (fun z : F => (f z.val.1, z.val.2)) := by
    funext z
    exact Prod.ext (hrel z.val z.property).symm rfl
  apply isProperMap_of_comp_of_inj (continuous_snd.comp continuous_subtype_val)
    (hg.prodMk continuous_id) _ (fun x y h => congrArg Prod.snd h)
  change IsProperMap ((fun y : Y => (g y, y)) ∘ (fun z : F => z.val.2))
  rwa [heq]

end Submission.Obl.hs304_test_map_compactifications
