import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_local_orientation_underlying_normalization.SquareScalar
set_option linter.unusedVariables false

/-!
# `Submission.hs304_local_orientation_underlying_normalization`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_local_orientation_underlying_normalization`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_local_orientation_underlying_normalization/`
belong to this obligation.
-/

theorem Submission.hs304_local_orientation_underlying_normalization : (@id ((∀ (X : Submission.Lib.HS304SheafWitt.TestSpace) (L : Submission.Lib.HS304SheafWitt.LocalCategoryData X), CategoryTheory.ObjectProperty.IsTriangulated L.objects) → Prop) (fun [_U : ∀ (X : Submission.Lib.HS304SheafWitt.TestSpace) (L : Submission.Lib.HS304SheafWitt.LocalCategoryData X), CategoryTheory.ObjectProperty.IsTriangulated L.objects] => ∀ (j : ℕ) (L : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, Submission.Lib.HS304SheafWitt.LocalCategoryData X) (M : Submission.Lib.HS304SheafWitt.LocalTheory j L), ∃ p : ∀ (X Y : Submission.Lib.HS304SheafWitt.TestSpace) (f : ContinuousMap X.top Y.top) (hf : IsProperMap f), CategoryTheory.Iso (CategoryTheory.Functor.comp (M.proper X Y f hf).functor (Submission.Lib.HS304SheafWitt.localInclusion (L Y))) (CategoryTheory.Functor.comp (Submission.Lib.HS304SheafWitt.localInclusion (L X)) (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom f))), Nonempty (Submission.Lib.HS304SheafWitt.OrientationTransport j L (Submission.Lib.HS304SheafWitt.LocalTheory.mk M.duality M.exact M.linear M.ambientRestriction M.restrict M.restrictionUnderlying M.restrictionLinear M.restrictionIdentity M.restrictionComposition M.proper p M.properLinear M.properIdentity M.properComposition M.properOpenBaseChange M.homeoConstantIso M.finiteConstants M.finiteConstantsUnderlying M.finiteDualComparison M.finiteBidualCoherence : Submission.Lib.HS304SheafWitt.LocalTheory j L)))) (fun _ L => L.triangulated) := by
  intro j L M
  exact ⟨Submission.Obl.hs304_local_orientation_underlying_normalization.normalizedUnderlying M,
    Submission.Obl.hs304_local_orientation_underlying_normalization.normalizedUnderlying_orientationTransport
      M⟩
