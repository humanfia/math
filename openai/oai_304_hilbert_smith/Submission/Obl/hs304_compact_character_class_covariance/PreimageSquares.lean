import Submission.Lib.HS304TestTopology.OpenFiber
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304TestTopology

noncomputable section

/-- The literal inverse-image open subtype gives the actual Cartesian
square used by canonical open base change. -/
theorem preimageOpen_isPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (U : Opens Y) :
    IsPullback (openInclusion ((Opens.map f).obj U)) (restrictedProjection f U)
      f (openInclusion U) := by
  have w : openInclusion ((Opens.map f).obj U) ≫ f =
      restrictedProjection f U ≫ openInclusion U := rfl
  apply IsPullback.of_isLimit' ⟨w⟩
  apply PullbackCone.isLimitAux'
  intro S
  have hmem (x : S.pt) : f (S.fst x) ∈ U := by
    have he := ConcreteCategory.congr_hom S.condition x
    change f (S.fst x) = (S.snd x).val at he
    exact he.symm ▸ (S.snd x).property
  let l : S.pt ⟶ TopCat.of ((Opens.map f).obj U) := TopCat.ofHom
    ⟨fun x => ⟨S.fst x, hmem x⟩, S.fst.hom.continuous.subtype_mk _⟩
  refine ⟨l, rfl, ?_, ?_⟩
  · ext x
    exact ConcreteCategory.congr_hom S.condition x
  · intro m hm _
    ext x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom hm x

end
end Submission.Obl.hs304_compact_character_class_covariance
