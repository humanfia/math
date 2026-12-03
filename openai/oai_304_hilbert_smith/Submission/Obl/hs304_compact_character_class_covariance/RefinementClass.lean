import Submission.Obl.hs304_compact_character_class_covariance.RefineGerm
import Submission.Obl.hs304_compact_character_class_covariance.NativeClassComparison
import Submission.Obl.hs304_compact_character_class_covariance.Intermediates

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SemialgebraicWitt
open Intermediates

noncomputable section

local instance refineClassDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance refineClassTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance refineClassLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} {T : Geometry j} {X : TestSpace} {U V : Opens X.top}
  (Q : LocalizedTheory T X U) (R : LocalizedTheory T X V)
  [hQ : (supportIn T X U).IsTriangulated] [hR : (supportIn T X V).IsTriangulated]

/-- A compatible quotient refinement carries the native two-form germ classes to each other. -/
theorem germProjectorClass_refine (hUV : U ≤ V)
    (F : ExactDualityFunctor Q.duality R.duality)
    (σ : DualityFunctor.CompatibleIso
      (Q.projection.toDualityFunctor.comp F.toDualityFunctor) R.projection.toDualityFunctor)
    (k : WittGroup Q.duality →+ WittGroup R.duality)
    (hk : ∀ a : Q.duality.Form, k (wittClass Q.duality a) =
      wittClass R.duality (F.toDualityFunctor.mapForm a))
    (G : Q.Germs) (H : R.Germs) (b : X.top) (hb : b ∈ U)
    (A : (T.duality X).Form) {Γ : Type}
    (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A)) Γ)
    (E : Set Γ) :
    k (germProjectorClass Q G b hb A P E) =
      germProjectorClass R H b (hUV hb) A P E := by
  letI := F.additive
  let d := (categoricalFunctor Q.projection.toDualityFunctor).compositionFormIsometry
    (categoricalFunctor F.toDualityFunctor) (categoricalForm A)
  let e := (categoricalFunctor (Q.projection.toDualityFunctor.comp F.toDualityFunctor)).isometryOfNatIso
    (categoricalFunctor R.projection.toDualityFunctor) σ.iso σ.coherent (categoricalForm A)
  let w := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
    (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm _ _ d) e
  apply nativeProjectorClass_map_compare Q.duality R.duality F.toDualityFunctor k hk
    (Q.projection.toDualityFunctor.mapForm A) (R.projection.toDualityFunctor.mapForm A)
    (G.mapProjectors Q b hb A P) (H.mapProjectors R b (hUV hb) A P) w E
  have hw : w.iso.hom = σ.iso.hom.app A.obj := by
    change (𝟙 _ ≫ σ.iso.hom.app A.obj) = σ.iso.hom.app A.obj
    exact Category.id_comp _
  change F.functor.map (G.hom b hb A.obj A.obj (P.projector E)) ≫ w.iso.hom =
    w.iso.hom ≫ H.hom b (hUV hb) A.obj A.obj (P.projector E)
  rw [hw]
  exact germHom_refine Q R hUV F.functor σ.iso G H b hb A.obj A.obj (P.projector E)


/-- Cancelling the actual localization equivalence turns the germ-class square
into independence of the integral lift under support refinement. -/
theorem germIntegralLift_refine_of_factorization (hUV : U ≤ V)
    (F : ExactDualityFunctor Q.duality R.duality)
    (σ : DualityFunctor.CompatibleIso
      (Q.projection.toDualityFunctor.comp F.toDualityFunctor) R.projection.toDualityFunctor)
    (k : WittGroup Q.duality →+ WittGroup R.duality)
    (hk : ∀ a : Q.duality.Form, k (wittClass Q.duality a) =
      wittClass R.duality (F.toDualityFunctor.mapForm a))
    (hsq : ∀ x : WittGroup (T.duality X), k (Q.wittMap x) = R.wittMap x)
    (G : Q.Germs) (H : R.Germs) (b : X.top) (hb : b ∈ U)
    (A : (T.duality X).Form) {Γ : Type}
    (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A)) Γ)
    (E : Set Γ) :
    germIntegralLift Q G b hb A P E = germIntegralLift R H b (hUV hb) A P E := by
  apply R.bijective.1
  rw [← hsq]
  change k (Q.equivalence (Q.equivalence.symm (germProjectorClass Q G b hb A P E))) =
    R.equivalence (R.equivalence.symm (germProjectorClass R H b (hUV hb) A P E))
  rw [Q.equivalence.apply_symm_apply, R.equivalence.apply_symm_apply]
  exact germProjectorClass_refine Q R hUV F σ k hk G H b hb A P E

end
end Submission.Obl.hs304_compact_character_class_covariance
