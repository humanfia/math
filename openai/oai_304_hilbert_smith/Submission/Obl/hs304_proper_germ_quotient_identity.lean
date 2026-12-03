import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_proper_germ_quotient_identity.Descent
set_option linter.unusedVariables false

/-!
# `Submission.hs304_proper_germ_quotient_identity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_proper_germ_quotient_identity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_proper_germ_quotient_identity/`
belong to this obligation.
-/

namespace Submission.Obl.hs304_proper_germ_quotient_identity

theorem _root_.Submission.hs304_proper_germ_quotient_identity : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.GermLocalization T → ∀ (X U : Submission.Lib.HS304SheafWitt.TestSpace) (i : ContinuousMap U.top X.top), Topology.IsOpenEmbedding i → ∀ [hX : (Submission.Lib.HS304SheafWitt.testObjects X.top).IsTriangulated] (C : Type 1) [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts C] (D : Submission.Lib.HS304SheafWitt.Duality C), D.IsExact → ∀ (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor (T.duality X) D), F.functor.IsLocalization (Submission.Lib.HS304SphereWittInputs.openSupport X U i).trW → ∀ (g : ContinuousMap X.top X.top), IsProperMap g → ∀ (N : Submission.Lib.HS304SheafWitt.TestSpace) (k : ContinuousMap N.top X.top), Topology.IsOpenEmbedding k → (Set.range i)ᶜ ⊆ Set.range k → g.comp k = k → CategoryTheory.IsPullback (TopCat.ofHom k) (CategoryTheory.CategoryStruct.id N.top) (TopCat.ofHom g) (TopCat.ofHom k) → Nonempty (Submission.Lib.HS304SheafWitt.DualityFunctor.CompatibleIso ((T.push X X g).comp F.toDualityFunctor) F.toDualityFunctor) := by
  intro j T hT X U i hi hX C _ _ _ _ _ _ _ D hD F hF g hg N k hk hN hfix sq
  letI := F.additive
  obtain ⟨e⟩ := proper_identity_germ T X g hg N k hk sq
  exact compatibleIso_of_germ T hT X U i hi D F.toDualityFunctor hF
    (T.push X X g) N k hk hN e

end Submission.Obl.hs304_proper_germ_quotient_identity
