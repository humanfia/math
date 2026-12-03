import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_compact_form_lift.CompactImage
import Submission.Obl.hs304_compact_form_lift.FormLift
import Submission.Obl.hs304_compact_form_lift.SheafEmbedding
set_option linter.unusedVariables false

/-!
# `Submission.hs304_compact_form_lift`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_compact_form_lift`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_compact_form_lift/`
belong to this obligation.
-/

namespace Submission.Obl.hs304_compact_form_lift

open CategoryTheory

private theorem compact_forms : ∀ [_T:∀ X:TopCat.{0},(Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated],match Submission.Lib.HS304SheafWitt.TestSpace with|T=>match Submission.Lib.HS304SheafWitt.TestCategory with|C=>match Submission.Lib.HS304SheafWitt.testInclusion with|i=>∀ (d:∀ X:T,Submission.Lib.HS304SheafWitt.Duality (C X.top)) (F:∀(X Y:T) (_f:C(X.top,Y.top)),Submission.Lib.HS304SheafWitt.ExactDualityFunctor (d X) (d Y)),(∀(X Y:T) (f:C(X.top,Y.top)),(F X Y f).functor.comp (i Y.top)≅(i X.top).comp (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom f)))→∀ (X:T) (A:(d X).Form),∃ (K:T) (_hK:CompactSpace K.top) (c:C(K.top,X.top)),Topology.IsClosedEmbedding c ∧ ∃ B:(d K).Form,Nonempty (A.Isometry ((F K X c).toDualityFunctor.mapForm B)) := by
  intro _T
  dsimp only
  intro d F hunderlying X A
  let hclosed := Submission.Obl.hs304_compact_form_lift.compactInclusion_isClosedEmbedding
  obtain ⟨K, B, hB, ⟨e⟩⟩ :=
    Submission.Obl.hs304_compact_form_lift.testObject_compactImage X A.obj
      (fun K => Submission.Obl.hs304_compact_form_lift.derivedPushFullyFaithful
        (TopCat.ofHom (Submission.Obl.hs304_compact_form_lift.compactInclusion X K))
        (hclosed X K).isEmbedding.isInducing)
  let K' := Submission.Obl.hs304_compact_form_lift.compactSubspace X K
  let c := Submission.Obl.hs304_compact_form_lift.compactInclusion X K
  let B' : Submission.Lib.HS304SheafWitt.TestCategory K'.top := ⟨B, hB⟩
  let e' : (F K' X c).functor.obj B' ≅ A.obj :=
    CategoryTheory.ObjectProperty.isoMk
      (Submission.Lib.HS304SheafWitt.testObjects X.top)
      ((hunderlying K' X c).app B' ≪≫ e)
  let hF := Submission.Obl.hs304_compact_form_lift.corePushFullyFaithful
    (TopCat.ofHom c) (hclosed X K).isEmbedding.isInducing
    (F K' X c).functor (hunderlying K' X c)
  letI := hF.full
  letI := hF.faithful
  obtain ⟨Bform, hBform⟩ := Submission.Obl.hs304_compact_form_lift.exists_form_lift
    (F K' X c).toDualityFunctor A B' e'
  exact ⟨K', Submission.Obl.hs304_compact_form_lift.compactSubspace_compact X K,
    c, hclosed X K, Bform, hBform⟩

end Submission.Obl.hs304_compact_form_lift

theorem Submission.hs304_compact_form_lift : ∀ [_T:∀ X:TopCat.{0},(Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated],match Submission.Lib.HS304SheafWitt.TestSpace with|T=>match Submission.Lib.HS304SheafWitt.TestCategory with|C=>match Submission.Lib.HS304SheafWitt.testInclusion with|i=>∀ (d:∀ X:T,Submission.Lib.HS304SheafWitt.Duality (C X.top)) (F:∀(X Y:T) (_f:C(X.top,Y.top)),Submission.Lib.HS304SheafWitt.ExactDualityFunctor (d X) (d Y)),(∀(X Y:T) (f:C(X.top,Y.top)),(F X Y f).functor.comp (i Y.top)≅(i X.top).comp (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom f)))→∀ (X:T) (A:(d X).Form),∃ (K:T) (_hK:CompactSpace K.top) (c:C(K.top,X.top)),Topology.IsClosedEmbedding c ∧ ∃ B:(d K).Form,Nonempty (A.Isometry ((F K X c).toDualityFunctor.mapForm B)) :=
  Submission.Obl.hs304_compact_form_lift.compact_forms
