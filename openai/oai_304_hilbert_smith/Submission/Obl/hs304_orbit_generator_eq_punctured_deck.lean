import Mathlib
import ChallengeDeps
import Submission.Lib.HS304PuncturedDeck
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.PuncturedDeckGenerator
set_option linter.unusedVariables false

/-!
# `Submission.hs304_orbit_generator_eq_punctured_deck`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_orbit_generator_eq_punctured_deck/`
belong to this obligation.
-/

theorem Submission.hs304_orbit_generator_eq_punctured_deck : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) (p : ℕ) [hp : Fact p.Prime] (C : Submission.Lib.HS304CharacterGeometry.Chart j p) [TopologicalSpace.MetrizableSpace C.Orbit] (X : Submission.Lib.HS304CharacterGeometry.CompactTest) (t : ContinuousMap C.Orbit X.space.top) [CategoryTheory.IsIso (Submission.Lib.HS304CharacterGeometry.planeCoefficientMap T)] [CategoryTheory.IsIso C.orbitUnit] [CategoryTheory.IsIso (C.kappa T X.space t)] [(T.localData (Submission.Lib.HS304CharacterGeometry.puncture X.space (t C.infinity))).objects.IsTriangulated], (Submission.Lib.HS304SheafWitt.localInclusion (T.localData (Submission.Lib.HS304CharacterGeometry.puncture X.space (t C.infinity)))).map (Submission.Lib.HS304PuncturedDeck.Data.nativeEnd (Submission.Lib.HS304PuncturedDeck.ofChart C X.space t) T) = CategoryTheory.CategoryStruct.comp (Submission.Lib.HS304CharacterGeometry.orbitToNativeIso T C X.space t).inv (CategoryTheory.CategoryStruct.comp ((Submission.Lib.HS304CharacterGeometry.restriction T X.space (t C.infinity)).map ((Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom t)).map ((@DerivedCategory.Plus.singleFunctor (Submission.Lib.HS304SheafWitt.RealSheaf (TopCat.of C.Orbit)) inferInstance inferInstance (Submission.Lib.HS304SheafWitt.derivedChoice (TopCat.of C.Orbit)) 0).map (CategoryTheory.CategoryStruct.comp (@Submission.Lib.HS304SheafCharacters.canonicalRealOrbitCoefficientSheafIso p hp (OnePoint C.W) inferInstance C.compactAction).hom (CategoryTheory.CategoryStruct.comp ((Submission.Lib.HS304SheafCharacters.moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of C.Orbit)).map (@Submission.Lib.HS304SheafCharacters.orbitGenerator p hp (OnePoint C.W) inferInstance C.compactAction C.continuousCompactAction)) (@Submission.Lib.HS304SheafCharacters.canonicalRealOrbitCoefficientSheafIso p hp (OnePoint C.W) inferInstance C.compactAction).inv))))) (Submission.Lib.HS304CharacterGeometry.orbitToNativeIso T C X.space t).hom) := by
  intro j T p hp C _ X t _ _ _ _
  exact Submission.Obl.hs304_orbit_generator_eq_punctured_deck.nativeDeck_eq_pinned T C X.space t

