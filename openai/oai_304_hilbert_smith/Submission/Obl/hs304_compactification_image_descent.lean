import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_compactification_image_descent.Data
import Submission.Obl.hs304_compactification_image_descent.FaithfulImage
import Submission.Obl.hs304_compactification_image_descent.DualityClass
import Submission.Obl.hs304_compactification_image_descent.Comparisons
import Submission.Obl.hs304_compactification_image_descent.OpenComposition
import Submission.Obl.hs304_compactification_image_descent.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.hs304_compactification_image_descent`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_compactification_image_descent`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_compactification_image_descent/`
belong to this obligation.
-/

theorem Submission.hs304_compactification_image_descent : match Submission.Lib.HS304SheafWitt.TestSpace with|T=>match Submission.Lib.HS304SheafWitt.TestCategory with|C=>match @Submission.Lib.HS304SheafWitt.ExactDualityFunctor with|E=>match @Submission.Lib.HS304SheafWitt.DualityFunctor.CompatibleIso with|I=>match Submission.Lib.HS304SheafWitt.testInclusion with|inc=>match ((∀(X Y:T) (f:C(X.top,Y.top)),∃(W:T) (a:C(X.top,W.top)) (p:C(W.top,Y.top)),Topology.IsOpenEmbedding a ∧ IsProperMap p ∧ p.comp a=f) ∧ (∀(X Y W₁ W₂:T) (a₁:C(X.top,W₁.top)) (p₁:C(W₁.top,Y.top)) (a₂:C(X.top,W₂.top)) (p₂:C(W₂.top,Y.top)),Topology.IsOpenEmbedding a₁→IsProperMap p₁→Topology.IsOpenEmbedding a₂→IsProperMap p₂→p₁.comp a₁=p₂.comp a₂→∃(W:T) (a:C(X.top,W.top)) (r:C(W.top,W₁.top)) (s:C(W.top,W₂.top)),Topology.IsOpenEmbedding a ∧ IsProperMap r ∧ IsProperMap s ∧ p₁.comp r=p₂.comp s ∧ CategoryTheory.IsPullback (TopCat.ofHom a) (TopCat.ofHom (ContinuousMap.id X.top)) (TopCat.ofHom r) (TopCat.ofHom a₁) ∧ CategoryTheory.IsPullback (TopCat.ofHom a) (TopCat.ofHom (ContinuousMap.id X.top)) (TopCat.ofHom s) (TopCat.ofHom a₂)) ∧ (∀(X Y Z:T) (p:C(X.top,Y.top)) (i:C(Y.top,Z.top)),IsProperMap p→Topology.IsOpenEmbedding i→∃(W:T) (a:C(X.top,W.top)) (q:C(W.top,Z.top)),Topology.IsOpenEmbedding a ∧ IsProperMap q ∧ CategoryTheory.IsPullback (TopCat.ofHom a) (TopCat.ofHom p) (TopCat.ofHom q) (TopCat.ofHom i))) with|G=>(@id (_→_→Prop) (fun [_T:∀ X:TopCat.{0},(Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] [_U:∀(X:T) (L:Submission.Lib.HS304SheafWitt.LocalCategoryData X),L.objects.IsTriangulated]=>∀(j:ℕ) (D:∀ X:T,Submission.Lib.HS304SheafWitt.Duality (C X.top)) (L:∀ X:T,Submission.Lib.HS304SheafWitt.LocalCategoryData X) (M:Submission.Lib.HS304SheafWitt.LocalTheory j L) (e:∀ X:T,E (D X) (M.duality X)) (_ce:∀ X:T,(e X).functor≅Submission.Lib.HS304SheafWitt.coreToLocal (L X)),G→(∀(X Y:T) (f:C(X.top,Y.top)) (hf:IsProperMap f),∃ F:E (D X) (D Y),Nonempty (F.functor.comp (inc Y.top)≅(inc X.top).comp (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom f))) ∧ Nonempty (I (F.toDualityFunctor.comp (e Y).toDualityFunctor) ((e X).toDualityFunctor.comp (M.proper X Y f hf).toDualityFunctor)))→(∀(U X:T) (i:C(U.top,X.top)) (hi:Topology.IsOpenEmbedding i),∃ F:E (D U) (D X),Nonempty (F.functor.comp (inc X.top)≅(inc U.top).comp (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom i))) ∧ Nonempty F.functor.FullyFaithful ∧ Nonempty (I ((F.toDualityFunctor.comp (e X).toDualityFunctor).comp (M.restrict X U i hi).toDualityFunctor) (e U).toDualityFunctor))→Nonempty (Σ' (F:∀(X Y:T) (_f:C(X.top,Y.top)),E (D X) (D Y)),(Σ' (_:∀(X Y:T) (f:C(X.top,Y.top)),(F X Y f).functor.comp (inc Y.top)≅(inc X.top).comp (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom f))),(Σ' (_:∀ X:T,Nonempty (Submission.Lib.HS304SheafWitt.DualityFunctor.IdentityComparison (F X X (ContinuousMap.id X.top)).toDualityFunctor)),(Σ' (_:∀(X Y Z:T) (f:C(X.top,Y.top)) (g:C(Y.top,Z.top)),Nonempty (Submission.Lib.HS304SheafWitt.DualityFunctor.CompositionComparison (F X Y f).toDualityFunctor (F Y Z g).toDualityFunctor (F X Z (g.comp f)).toDualityFunctor)),(Σ' (_:∀(X Y:T) (f:C(X.top,Y.top)) (hf:IsProperMap f),Nonempty (I ((F X Y f).toDualityFunctor.comp (e Y).toDualityFunctor) ((e X).toDualityFunctor.comp (M.proper X Y f hf).toDualityFunctor))),∀(U X:T) (i:C(U.top,X.top)) (hi:Topology.IsOpenEmbedding i),Nonempty (I (((F U X i).toDualityFunctor.comp (e X).toDualityFunctor).comp (M.restrict X U i hi).toDualityFunctor) (e U).toDualityFunctor))))))) Submission.Lib.HS304SheafWitt.testObjects_triangulated (fun _ L=>L.triangulated)) := by
  classical
  dsimp only [id]
  intro j D L M e ce G hP hO
  let S := Submission.Obl.hs304_compactification_image_descent.CoreImages.ofExists
    D L M e hP hO
  let A := S.allImages ce (S.openComposition ce) G
  exact ⟨⟨A.push, A.underlying, fun X => ⟨A.identity X⟩,
    fun X Y Z f g => ⟨A.composition X Y Z f g⟩,
    fun X Y f hf => ⟨A.properLocal X Y f hf⟩,
    fun U X i hi => ⟨A.openRetraction U X i hi⟩⟩⟩
