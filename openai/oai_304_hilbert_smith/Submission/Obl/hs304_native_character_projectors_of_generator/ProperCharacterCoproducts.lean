-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/ProperCharacterCoproducts.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o004/x0111, commit 23dc94aa2ee1,
-- Submission/Obl/hs304_local_exclusion/ProperCharacterCoproducts.lean.
import Submission.Obl.hs304_native_character_projectors_of_generator.DerivedOrbitCharacters
import Submission.Lib.HS304SheafCharacters.ProperDerivedCoproducts
import Submission.Lib.HS304SheafCharacters.DerivedSingleCoproducts
import Submission.Lib.HS304DerivedSheaves.DerivedPullback
import Submission.Lib.HS304OrbitQuotient

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Actual derived character coproducts after proper direct image and inverse
image. The coproduct comparison is proved from compactness, not assumed as
part of an orthogonality interface. -/

namespace Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter

open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
  [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X] [CompactSpace X] [T2Space X]
  [HasDerivedCategory.{1} (CoeffSheaf ℝ (TopCat.of X))]
  [HasDerivedCategory.{1} (CoeffSheaf ℝ (orbitBase (p := p) (X := X)))]

scoped instance orbitBase_t2Space : T2Space (orbitBase (p := p) (X := X)) :=
  Submission.Lib.HS304OrbitQuotient.addOrbitQuotient_t2Space (PadicInt p) X

omit [ContinuousVAdd (PadicInt p) X] [CompactSpace X] [T2Space X]
  [HasDerivedCategory.{1} (CoeffSheaf ℝ (TopCat.of X))] in
/-- Scalar restriction and the canonical degree-zero functor preserve the
actual algebraic coproduct of every specified sheaf family. -/
theorem realDegreeZero_preservesCoproduct {ι : Type}
    (F : ι → TopCat.Sheaf (ModuleCat.{0} ℂ) (orbitBase (p := p) (X := X))) :
    PreservesColimit (Discrete.functor F) (realDegreeZero (p := p) (X := X)) := by
  let R := moduleSheafRestrictScalars (algebraMap ℝ ℂ) (orbitBase (p := p) (X := X))
  let S := DerivedCategory.Plus.singleFunctor (CoeffSheaf ℝ (orbitBase (p := p) (X := X))) 0
  have : PreservesColimit (Discrete.functor (R.obj ∘ F)) S :=
    derivedPlus_singleFunctor_preservesCoproduct _ 0
  have : PreservesColimit (Discrete.functor F ⋙ R) S :=
    preservesColimit_of_iso_diagram _ (Discrete.compNatIsoDiscrete F R).symm
  change PreservesColimit (Discrete.functor F) (R ⋙ S)
  exact comp_preservesColimit _ _

variable {Z Z' : TopCat.{0}} [T2Space Z]
  [HasDerivedCategory.{1} (CoeffSheaf ℝ Z)] [HasDerivedCategory.{1} (CoeffSheaf ℝ Z')]

/-- The actual transport from the ordinary complex orbit sheaves to the
real derived category on a test target or its open subspace. -/
def properCharacterFunctor (t : orbitBase (p := p) (X := X) ⟶ Z) (u : Z' ⟶ Z) :
    TopCat.Sheaf (ModuleCat.{0} ℂ) (orbitBase (p := p) (X := X)) ⥤ DerivedSheaves (R := ℝ) Z' :=
  (realDegreeZero ⋙ derivedPushforward (R := ℝ) t) ⋙ derivedPullback (R := ℝ) u

scoped instance properCharacterFunctor_additive (t : orbitBase (p := p) (X := X) ⟶ Z)
    (u : Z' ⟶ Z) : (properCharacterFunctor t u).Additive := by
  dsimp [properCharacterFunctor]
  infer_instance

/-- Compactness of the actual orbit space proves preservation of every
selected character-family coproduct after derived proper direct image.
Inverse image then preserves the resulting genuine derived coproduct. -/
theorem properCharacterFunctor_preservesCoproduct {ι : Type}
    (t : orbitBase (p := p) (X := X) ⟶ Z) (u : Z' ⟶ Z)
    (F : ι → TopCat.Sheaf (ModuleCat.{0} ℂ) (orbitBase (p := p) (X := X))) :
    PreservesColimit (Discrete.functor F) (properCharacterFunctor t u) := by
  let H := realDegreeZero (p := p) (X := X)
  let R := moduleSheafRestrictScalars (algebraMap ℝ ℂ) (orbitBase (p := p) (X := X))
  let P := derivedPushforward (R := ℝ) t
  have ht : IsClosedMap t := t.hom.continuous.isClosedMap
  have hK (z : Z) : IsCompact (t ⁻¹' {z}) := (isClosed_singleton.preimage t.hom.continuous).isCompact
  have : PreservesColimit (Discrete.functor F) H := realDegreeZero_preservesCoproduct F
  have : PreservesColimit (Discrete.functor (H.obj ∘ F)) P :=
    closed_compact_rightDerivedFunctorPlus_preserves_singleCoproduct t ht hK (fun i => R.obj (F i))
  have : PreservesColimit (Discrete.functor F ⋙ H) P :=
    preservesColimit_of_iso_diagram _ (Discrete.compNatIsoDiscrete F H).symm
  have : PreservesColimit (Discrete.functor F) (H ⋙ P) := comp_preservesColimit _ _
  change PreservesColimit (Discrete.functor F) ((H ⋙ P) ⋙ derivedPullback (R := ℝ) u)
  exact comp_preservesColimit _ _

/-- The actual derived coproduct exists, rather than only a degree-zero model. -/
scoped instance (priority := 100) properCharacterFunctor_hasCoproduct {ι : Type}
    (t : orbitBase (p := p) (X := X) ⟶ Z) (u : Z' ⟶ Z)
    (F : ι → TopCat.Sheaf (ModuleCat.{0} ℂ) (orbitBase (p := p) (X := X))) :
    HasCoproduct (fun i => (properCharacterFunctor t u).obj (F i)) := by
  have := properCharacterFunctor_preservesCoproduct t u F
  exact hasCoproduct_of_preservesCoproduct _ F

/-- The canonical comparison is an actual isomorphism in the real derived category. -/
def properCharacterCoproductIso {ι : Type}
    (t : orbitBase (p := p) (X := X) ⟶ Z) (u : Z' ⟶ Z)
    (F : ι → TopCat.Sheaf (ModuleCat.{0} ℂ) (orbitBase (p := p) (X := X))) :
    (properCharacterFunctor t u).obj (∐ F) ≅ ∐ fun i => (properCharacterFunctor t u).obj (F i) := by
  have := properCharacterFunctor_preservesCoproduct t u F
  have := properCharacterFunctor_hasCoproduct t u F
  exact PreservesCoproduct.iso _ _

/-- The actual restricted derived orbit image on the test target. -/
def properOrbitObject (t : orbitBase (p := p) (X := X) ⟶ Z) (u : Z' ⟶ Z) :
    DerivedSheaves (R := ℝ) Z' :=
  (derivedPullback (R := ℝ) u).obj ((derivedPushforward (R := ℝ) t).obj orbitObject)

/-- Its canonical comparison to transported ordinary orbit coefficients. -/
def properCoefficientModelIso (t : orbitBase (p := p) (X := X) ⟶ Z) (u : Z' ⟶ Z) :
    properOrbitObject t u ≅ (properCharacterFunctor t u).obj orbitCoefficientSheaf :=
  (derivedPullback (R := ℝ) u).mapIso
    ((derivedPushforward (R := ℝ) t).mapIso coefficientModelIso)

/-- The full character decomposition after proper derived direct image and
restriction is a genuine ambient derived coproduct. -/
def properOrbitCharacterModelIso (t : orbitBase (p := p) (X := X) ⟶ Z) (u : Z' ⟶ Z) :
    properOrbitObject t u ≅ ∐ fun a : PowerRoot ℂ p =>
      (properCharacterFunctor t u).obj (eigenSheaf orbitCoefficientSheaf orbitGenerator a.1) :=
  properCoefficientModelIso t u ≪≫
    (properCharacterFunctor t u).mapIso orbitCharacterCoproductIso.symm ≪≫
    properCharacterCoproductIso t u _

end
end Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter
