import Submission.Obl.hs304_compact_character_class_covariance.DualityLift
import Submission.Obl.hs304_compact_character_class_covariance.NativeSquare
import Submission.Obl.hs304_compact_character_class_covariance.RefinementClass

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SemialgebraicWitt
open Intermediates

noncomputable section

local instance refinementDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance refinementTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance refinementLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Enlarging the support open induces an exact functor of the literal quotients
and a compatible factorization of the fixed native localization maps. -/
theorem exists_refinement {j : ℕ} (T : Geometry j) (X : TestSpace)
    (U V : Opens X.top) (hUV : U ≤ V)
    (Q : LocalizedTheory T X U) (R : LocalizedTheory T X V) :
    letI := Q.supportTriangulated
    letI := R.supportTriangulated
    ∃ (F : ExactDualityFunctor Q.duality R.duality)
      (k : WittGroup Q.duality →+ WittGroup R.duality),
      Nonempty (DualityFunctor.CompatibleIso
        (Q.projection.toDualityFunctor.comp F.toDualityFunctor) R.projection.toDualityFunctor) ∧
      (∀ a : Q.duality.Form, k (wittClass Q.duality a) =
        wittClass R.duality (F.toDualityFunctor.mapForm a)) ∧
      ∀ x : WittGroup (T.duality X), k (Q.wittMap x) = R.wittMap x := by
  letI := Q.supportTriangulated
  letI := R.supportTriangulated
  letI := projection_isLocalization T X U Q
  letI := projection_isLocalization T X V R
  have hR : (supportIn T X U).trW.IsInvertedBy R.projection.functor := by
    intro A B f hf
    exact Localization.inverts R.projection.functor (supportIn T X V).trW f
      (ObjectProperty.trW_monotone (supportIn_mono T X hUV) f hf)
  let F := liftExactDualityFunctor Q.projection R.projection (supportIn T X U).trW hR
  let cc := liftCompositionComparison Q.projection.toDualityFunctor R.projection.toDualityFunctor
    (supportIn T X U).trW hR
  let c : DualityFunctor.CompatibleIso
      (Q.projection.toDualityFunctor.comp F.toDualityFunctor) R.projection.toDualityFunctor :=
    ⟨cc.iso, cc.coherent⟩
  let k := nativeMapWittGroup F
  refine ⟨F, k, ⟨c⟩, nativeMapWittGroup_class F, ?_⟩
  exact DFunLike.congr_fun (nativeWitt_square Q.projection.toDualityFunctor F.toDualityFunctor
    R.projection.toDualityFunctor c Q.wittMap k R.wittMap Q.wittMap_class
    (nativeMapWittGroup_class F) R.wittMap_class)

/-- The integral germ-projector lift is independent of the nested support neighborhoods. -/
theorem germIntegralLift_refine {j : ℕ} (T : Geometry j) (X : TestSpace)
    (U V : Opens X.top) (hUV : U ≤ V) (b : X.top) (hb : b ∈ U)
    (Q : LocalizedTheory T X U) (R : LocalizedTheory T X V)
    (G : letI := Q.supportTriangulated; Q.Germs)
    (H : letI := R.supportTriangulated; R.Germs)
    (A : (T.duality X).Form) {Γ : Type}
    (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A)) Γ)
    (E : Set Γ) :
    germIntegralLift Q G b hb A P E = germIntegralLift R H b (hUV hb) A P E := by
  letI := Q.supportTriangulated
  letI := R.supportTriangulated
  obtain ⟨F, k, ⟨c⟩, hk, hsq⟩ := exists_refinement T X U V hUV Q R
  exact germIntegralLift_refine_of_factorization Q R hUV F c k hk hsq G H b hb A P E

end
end Submission.Obl.hs304_compact_character_class_covariance
