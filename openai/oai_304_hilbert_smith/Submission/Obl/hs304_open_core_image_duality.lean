import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_open_core_image_duality.OpenCoreImage
set_option linter.unusedVariables false

/-!
# `Submission.hs304_open_core_image_duality`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_open_core_image_duality`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_open_core_image_duality/`
belong to this obligation.
-/

theorem Submission.hs304_open_core_image_duality : match Submission.Lib.HS304SheafWitt.TestSpace with|T=>match Submission.Lib.HS304SheafWitt.TestCategory with|C=>match @Submission.Lib.HS304SheafWitt.ExactDualityFunctor with|E=>match @Submission.Lib.HS304SheafWitt.DualityFunctor.CompatibleIso with|I=>match Submission.Lib.HS304SheafWitt.testInclusion with|inc=>(@id (_→_→Prop) (fun [_T:∀ X:TopCat.{0},(Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] [_U:∀(X:T) (L:Submission.Lib.HS304SheafWitt.LocalCategoryData X),L.objects.IsTriangulated]=>∀(j:ℕ) (D:∀ X:T,Submission.Lib.HS304SheafWitt.Duality (C X.top)) (L:∀ X:T,Submission.Lib.HS304SheafWitt.LocalCategoryData X) (M:Submission.Lib.HS304SheafWitt.LocalTheory j L) (e:∀ X:T,E (D X) (M.duality X)) (_ce:∀ X:T,(e X).functor≅Submission.Lib.HS304SheafWitt.coreToLocal (L X)),∀(U X:T) (i:C(U.top,X.top)) (hi:Topology.IsOpenEmbedding i),∃ F:E (D U) (D X),Nonempty (F.functor.comp (inc X.top)≅(inc U.top).comp (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom i))) ∧ Nonempty F.functor.FullyFaithful ∧ Nonempty (I ((F.toDualityFunctor.comp (e X).toDualityFunctor).comp (M.restrict X U i hi).toDualityFunctor) (e U).toDualityFunctor)) Submission.Lib.HS304SheafWitt.testObjects_triangulated (fun _ L=>L.triangulated)) := by
  dsimp only
  intro j D L M e ce U X i hi
  exact Submission.Obl.hs304_open_core_image_duality.openCoreImage_exists M D e ce X U i hi
