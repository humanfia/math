import Submission.Obl.hs304_compact_character_class_covariance.CompactPushForms
import Submission.Obl.hs304_compact_character_class_covariance.QuotientPushRoofs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance pushedProjectorsDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pushedProjectorsTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

variable {j : ℕ} (T : Geometry j) (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (g : C(Y.top, Z.top))
    (U : TopologicalSpace.Opens Y.top) (V : TopologicalSpace.Opens Z.top)
    (Q : LocalizedTheory T Y U) (R : LocalizedTheory T Z V)
    [hsQ : (supportIn T Y U).IsTriangulated] [hsR : (supportIn T Z V).IsTriangulated]
    (K : Intermediates.QuotientPush T Y Z g U V Q R)
    (v : DualityFunctor.CompositionComparison (T.push X Y f) (T.push Y Z g)
      (T.push X Z (g.comp f))) (A : (T.duality X).Form)

/-- The pushed Boolean family on the actual quotient of the composite
native form, using only the given compatible isometries. -/
def compositeQuotientProjectors {Γ : Type*}
    (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm Q.duality (Q.projection.toDualityFunctor.mapForm ((T.push X Y f).mapForm A))) Γ) :
    Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm R.duality
        (R.projection.toDualityFunctor.mapForm ((T.push X Z (g.comp f)).mapForm A))) Γ := by
  letI := K.exactFunctor.additive
  exact transportedProjectors Q.duality R.duality K.exactFunctor.toDualityFunctor
    (Q.projection.toDualityFunctor.mapForm ((T.push X Y f).mapForm A))
    (R.projection.toDualityFunctor.mapForm ((T.push X Z (g.comp f)).mapForm A))
    (compositeQuotientFormIsometry T X Y Z f g U V Q R K v A) P

/-- Each pushed projector is represented by the literal pushed source
roof, transported by the specified global native composition component. -/
theorem compositeQuotientProjectors_projector {Γ : Type*}
    (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm Q.duality (Q.projection.toDualityFunctor.mapForm ((T.push X Y f).mapForm A))) Γ)
    (E : Set Γ) :
    (compositeQuotientProjectors T X Y Z f g U V Q R K v A P).projector E =
      R.projection.functor.map (v.iso.app A.obj).inv ≫
        quotientPushMap T Y Z g U V Q R K (P.projector E) ≫
          R.projection.functor.map (v.iso.app A.obj).hom := by
  let c := compositeQuotientFormIsometry T X Y Z f g U V Q R K v A
  have hc : c.iso = K.comparison.iso.app ((T.push X Y f).functor.obj A.obj) ≪≫
      R.projection.functor.mapIso (v.iso.app A.obj) := by
    apply Iso.ext
    exact compositeQuotientFormIsometry_hom T X Y Z f g U V Q R K v A
  change c.iso.inv ≫ K.exactFunctor.functor.map (P.projector E) ≫ c.iso.hom = _
  rw [hc]
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    quotientPushMap, Category.assoc]
  rfl

/-- Before comparing canonical spectral projectors, the native class map
is already exactly the class of this actual pushed self-adjoint family. -/
theorem compositeQuotientProjectors_class {Γ : Type*}
    (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm Q.duality (Q.projection.toDualityFunctor.mapForm ((T.push X Y f).mapForm A))) Γ)
    (E : Set Γ) :
    K.classMap (nativeProjectorClass Q.duality
      (Q.projection.toDualityFunctor.mapForm ((T.push X Y f).mapForm A)) P E) =
      nativeProjectorClass R.duality
        (R.projection.toDualityFunctor.mapForm ((T.push X Z (g.comp f)).mapForm A))
        (compositeQuotientProjectors T X Y Z f g U V Q R K v A P) E := by
  letI := K.exactFunctor.additive
  exact nativeProjectorClass_map_transport Q.duality R.duality K.exactFunctor.toDualityFunctor
    K.classMap K.classMap_class _ _ (compositeQuotientFormIsometry T X Y Z f g U V Q R K v A) P E

end
end Submission.Obl.hs304_compact_character_class_covariance
