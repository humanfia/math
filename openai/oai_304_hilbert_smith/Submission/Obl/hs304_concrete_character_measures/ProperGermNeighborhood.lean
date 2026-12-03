import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Maps.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_character_measures

open TopologicalSpace Set

/-- The canonical target open whose entire inverse image lies in N.
The kernel-image construction is also used on this LOT tree by x0111/o004,
CovarianceNeighborhood.lean (35b1843), and x0861/o217 PhaseCutoffTopology.lean. -/
def properGermTargetOpen {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : IsClosedMap f)
    (N : Opens X) : Opens Y :=
  ⟨Set.kernImage f N, isClosedMap_iff_kernImage.mp hf N.isOpen⟩

theorem properGermTargetOpen_preimage {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : IsClosedMap f)
    (N : Opens X) : f ⁻¹' (properGermTargetOpen f hf N : Set Y) ⊆ N :=
  fun _ hx => hx rfl

/-- A single target open works near an arbitrary whole target subset,
provided the source open contains its entire inverse image. -/
theorem subset_properGermTargetOpen {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : IsClosedMap f)
    (N : Opens X) (K : Set Y) (hK : f ⁻¹' K ⊆ N) :
    K ⊆ properGermTargetOpen f hf N :=
  Set.subset_kernImage_iff.mpr hK

/-- The target open still omits a marked point whenever its fiber contains
a source point outside N. -/
theorem not_mem_properGermTargetOpen {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : IsClosedMap f)
    (N : Opens X) (x : X) (hx : x ∉ N) :
    f x ∉ properGermTargetOpen f hf N := fun h => hx (h rfl)

end Submission.Obl.hs304_concrete_character_measures
