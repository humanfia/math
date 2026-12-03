import Submission.Obl.hs304_compact_cylinder_neutral.CorePreservationReduction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors

/-- The literal product-source square is cartesian for every continuous map,
with the arbitrary specified homeomorphic cylinder model. -/
theorem cylinderPrism_isPullback {Y : TopCat.{0}} {X Z : TestSpace}
    (e : unitInterval × X.top ≃ₜ Z.top) (f : Y ⟶ X.top) :
    IsPullback (intervalProjection Y) (cylinderPrismMap e f)
      f (TopCat.ofHom (cylinderProjection e)) := by
  refine ⟨⟨(cylinderPrism_square e f).symm⟩, ⟨?_⟩⟩
  apply PullbackCone.isLimitAux'
  intro S
  let l : S.pt ⟶ TopCat.of (unitInterval × Y) :=
    TopCat.ofHom ⟨fun x => ((e.symm (S.snd x)).1, S.fst x), by fun_prop⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · ext x
    rfl
  · ext x
    have h := ConcreteCategory.congr_hom S.condition x
    change f (S.fst x) = (e.symm (S.snd x)).2 at h
    change e ((e.symm (S.snd x)).1, f (S.fst x)) = S.snd x
    rw [h]
    exact e.apply_symm_apply (S.snd x)
  · intro m h₁ h₂
    ext x
    apply Prod.ext
    · have h := congrArg (fun z => (e.symm z).1) (ConcreteCategory.congr_hom h₂ x)
      change (e.symm (e ((m x).1, f (m x).2))).1 = (e.symm (S.snd x)).1 at h
      rw [e.symm_apply_apply] at h
      exact h
    · exact ConcreteCategory.congr_hom h₁ x

/-- Product-source maps of generators stay proper, even without a global
finite triangulation of the prism. -/
theorem cylinderPrismMap_isProper {Y : TopCat.{0}} [CompactSpace Y] {X Z : TestSpace}
    (e : unitInterval × X.top ≃ₜ Z.top) (f : Y ⟶ X.top) :
    IsProperMap (cylinderPrismMap e f) := by
  letI : T2Space Z.top := testSpace_t2 Z
  exact (cylinderPrismMap e f).hom.continuous.isProperMap

end Submission.Obl.hs304_compact_cylinder_neutral
