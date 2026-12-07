-- Continued from this LOT tree, o166/x1296, revision f22088e6f6e90a4b1c6e85c8d00b480922632269
-- Source: Submission/Obl/hs304_concrete_character_measures/CharacterHomologyCoproducts.lean; earlier source credits retained.
import Submission.Obl.hs304_concrete_character_measures.DerivedHomologyCoproducts
import Submission.Obl.hs304_native_character_projectors_of_generator.ProperCharacterLocal

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter
open scoped Submission.Lib.HS304SheafCharacters
open scoped Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X] [CompactSpace X] [T2Space X]
    [HasDerivedCategory.{1} (CoeffSheaf ℝ (TopCat.of X))]
    [HasDerivedCategory.{1} (CoeffSheaf ℝ (orbitBase (p := p) (X := X)))]
    {Z Z' : TopCat.{0}} [T2Space Z]
    [HasDerivedCategory.{1} (CoeffSheaf ℝ Z)] [HasDerivedCategory.{1} (CoeffSheaf ℝ Z')]
    (t : orbitBase (p := p) (X := X) ⟶ Z) (u : Z' ⟶ Z)

/-- Every actual cohomology functor preserves the specified proper
character cofan. Its common lower bound follows from the existing
retractions of all its summands into the same derived orbit object. -/
def properCharacter_homologyCofanIsColimit (S : Set (PowerRoot ℂ p)) (q : ℤ) :
    IsColimit ((DerivedCategory.Plus.homologyFunctor (CoeffSheaf ℝ Z') q).mapCocone
      (properCharacterCofan t u S)) :=
  derivedPlus_homology_mapCofan_of_retracts (properOrbitObject t u) _
    (fun a : S => properCharacterSummandRetract t u a.1)
    (properCharacterCofan t u S) (properCharacterCofanIsColimit t u S) q

/-- The same specified cofan remains a coproduct after full local
inclusion followed by actual chosen cohomology. -/
def properLocalCharacter_homologyCofanIsColimit
    (P : ObjectProperty (DerivedSheaves (R := ℝ) Z')) [P.IsStableUnderRetracts]
    (hP : P (properOrbitObject t u)) (S : Set (PowerRoot ℂ p)) (q : ℤ) :
    IsColimit ((P.ι ⋙ DerivedCategory.Plus.homologyFunctor (CoeffSheaf ℝ Z') q).mapCocone
      (properLocalCofan t u P hP S)) := by
  let H := DerivedCategory.Plus.homologyFunctor (CoeffSheaf ℝ Z') q
  refine (isColimitMapCoconeCofanMkEquiv (P.ι ⋙ H)
    (fun a : S => properLocalCharacter t u P hP a.1)
    (fun a => (properLocalCofan t u P hP S).inj a)).symm ?_
  exact (isColimitMapCoconeCofanMkEquiv H _ _)
    (properCharacter_homologyCofanIsColimit t u S q)

end
end Submission.Obl.hs304_concrete_character_measures
