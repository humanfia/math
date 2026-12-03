import Submission.Lib.HS304CharacterGeometry

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Owned shorthand for refinement and compact covariance. Frozen child statements
use only the existing library definitions, with these formulas expanded. -/

namespace Submission.Obl.hs304_compact_character_class_covariance.Intermediates

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- The native two-form class obtained from the genuine germ lift at an
arbitrary support neighborhood. -/
def germProjectorClass {j : ℕ} {T : Geometry j} {X : TestSpace} {U : Opens X.top}
    (Q : LocalizedTheory T X U)
    (G : letI := Q.supportTriangulated; Q.Germs)
    (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form) {Γ : Type}
    (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A)) Γ)
    (E : Set Γ) : letI := Q.supportTriangulated; WittGroup Q.duality := by
  letI := Q.supportTriangulated
  exact nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm A)
    (G.mapProjectors Q b hb A P) E

/-- Its integral preimage through the specified bijective native class map. -/
def germIntegralLift {j : ℕ} {T : Geometry j} {X : TestSpace} {U : Opens X.top}
    (Q : LocalizedTheory T X U)
    (G : letI := Q.supportTriangulated; Q.Germs)
    (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form) {Γ : Type}
    (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A)) Γ)
    (E : Set Γ) : WittGroup (T.duality X) := by
  letI := Q.supportTriangulated
  exact Q.equivalence.symm (germProjectorClass Q G b hb A P E)

/-- A genuine descended exact-duality pushforward, its compatible projection
square, and its native form-induced Witt map. The final field records the
commuting integral localization square. -/
structure QuotientPush {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (g : C(X.top, Y.top)) (U : Opens X.top) (V : Opens Y.top)
    (Q : LocalizedTheory T X U) (R : LocalizedTheory T Y V) where
  exactFunctor : letI := Q.supportTriangulated; letI := R.supportTriangulated
    ExactDualityFunctor Q.duality R.duality
  comparison : letI := Q.supportTriangulated; letI := R.supportTriangulated
    DualityFunctor.CompatibleIso
      (Q.projection.toDualityFunctor.comp exactFunctor.toDualityFunctor)
      ((T.push X Y g).comp R.projection.toDualityFunctor)
  classMap : letI := Q.supportTriangulated; letI := R.supportTriangulated
    WittGroup Q.duality →+ WittGroup R.duality
  classMap_class : letI := Q.supportTriangulated; letI := R.supportTriangulated
    ∀ A : Q.duality.Form,
      classMap (wittClass Q.duality A) =
        wittClass R.duality (exactFunctor.toDualityFunctor.mapForm A)
  square : letI := Q.supportTriangulated; letI := R.supportTriangulated
    ∀ x : WittGroup (T.duality X),
      classMap (Q.wittMap x) = R.wittMap (T.wittPush X Y g x)

end
end Submission.Obl.hs304_compact_character_class_covariance.Intermediates
