-- Adapted from this LOT tree, o168, session x0621, commit a853991;
-- source: Submission/Lib/HS304ExactDualityRestriction/LocalizedBiduality.lean.
-- Adapted from: here:o168
import Submission.Lib.HS304CategoricalForms.ReflexiveDuality
import Mathlib.CategoryTheory.Localization.Opposite

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section

variable {C B : Type*} [Category* C] [Category* B]
    (D : Biduality C) (L : C ⥤ B) (E : Bᵒᵖ ⥤ B)
    (e : D.functor ⋙ L ≅ L.op ⋙ E)

/-- Transport the actual evaluation across a specified dual comparison. -/
def comparisonBidualEvaluation : L ⋙ 𝟭 B ⟶ L ⋙ E.rightOp ⋙ E where
  app X := L.map (D.evaluation.app X) ≫ (e.app (op (D.obj X))).hom ≫
    E.map (e.app (op X)).inv.op
  naturality X Y f := by
    dsimp
    have hn := D.evaluation.naturality f
    dsimp at hn
    have he := e.hom.naturality (D.map f).op
    dsimp at he
    have hi := e.inv.naturality f.op
    dsimp at hi
    simp only [Category.assoc]
    rw [← L.map_comp_assoc, hn, L.map_comp, Category.assoc]
    rw [← Category.assoc _ (e.hom.app (op (D.obj Y))), he]
    simp only [Category.assoc]
    rw [← E.map_comp, ← op_comp, ← hi, op_comp, E.map_comp]

/-- The coherence composite of any natural bidual evaluation is itself natural. -/
def bidualCoherenceTransformation (η : 𝟭 B ⟶ E.rightOp ⋙ E) : E ⟶ E where
  app Y := η.app (E.obj Y) ≫ E.map (η.app Y.unop).op
  naturality X Y f := by
    dsimp
    have h₁ := η.naturality (E.map f)
    have h₂ := η.naturality f.unop
    dsimp at h₁ h₂
    rw [← Category.assoc, h₁, Category.assoc]
    rw [← E.map_comp, ← op_comp, ← h₂, op_comp, E.map_comp]
    simp only [Category.assoc, Quiver.Hom.op_unop]

/-- A dual comparison preserving evaluation transports the coherence triangle on its image. -/
theorem comparisonBidual_coherence_on_image (η : 𝟭 B ⟶ E.rightOp ⋙ E)
    (hη : ∀ X : C, L.map (D.evaluation.app X) ≫ (e.app (op (D.obj X))).hom =
      η.app (L.obj X) ≫ E.map (e.app (op X)).hom.op) (X : C) :
    (bidualCoherenceTransformation E η).app (op (L.obj X)) = 𝟙 _ := by
  apply (cancel_epi (e.app (op X)).hom).mp
  dsimp [bidualCoherenceTransformation]
  dsimp at hη
  have hn := η.naturality (e.app (op X)).hom
  dsimp at hn
  have hx := congrArg (fun f => E.map f.op) (hη X)
  simp only [op_comp, E.map_comp] at hx
  have he := e.hom.naturality (D.evaluation.app X).op
  dsimp at he
  rw [← Category.assoc, hn, Category.assoc, ← hx]
  rw [← Category.assoc, ← hη (D.obj X), Category.assoc, ← he]
  rw [← L.map_comp_assoc, D.coherence]
  simp

/-- Essential surjectivity suffices to transport the coherence triangle everywhere. -/
theorem comparisonBidual_coherence [L.EssSurj] (η : 𝟭 B ⟶ E.rightOp ⋙ E)
    (hη : ∀ X : C, L.map (D.evaluation.app X) ≫ (e.app (op (D.obj X))).hom =
      η.app (L.obj X) ≫ E.map (e.app (op X)).hom.op) (Y : B) :
    η.app (E.obj (op Y)) ≫ E.map (η.app Y).op = 𝟙 _ := by
  let q := L.objObjPreimageIso Y
  have h := comparisonBidual_coherence_on_image D L E e η hη (L.objPreimage Y)
  apply (cancel_mono (E.map q.hom.op)).mp
  change (bidualCoherenceTransformation E η).app (op Y) ≫ E.map q.hom.op =
    𝟙 _ ≫ E.map q.hom.op
  rw [← (bidualCoherenceTransformation E η).naturality, h]
  simp

variable (hL : ((Functor.whiskeringLeft C B B).obj L).FullyFaithful)

/-- Full precomposition descends the transported evaluation uniquely. -/
def descendedBidualEvaluation : 𝟭 B ⟶ E.rightOp ⋙ E :=
  hL.preimage (comparisonBidualEvaluation D L E e)

@[simp]
theorem descendedBidualEvaluation_app (X : C) :
    (descendedBidualEvaluation D L E e hL).app (L.obj X) =
      L.map (D.evaluation.app X) ≫ (e.app (op (D.obj X))).hom ≫
        E.map (e.app (op X)).inv.op :=
  congr_app (hL.map_preimage (comparisonBidualEvaluation D L E e)) X

/-- The descended evaluation retains the actual dual comparison equation. -/
theorem descendedBidualEvaluation_compatible (X : C) :
    L.map (D.evaluation.app X) ≫ (e.app (op (D.obj X))).hom =
      (descendedBidualEvaluation D L E e hL).app (L.obj X) ≫
        E.map (e.app (op X)).hom.op := by
  rw [descendedBidualEvaluation_app]
  simp only [Category.assoc, ← E.map_comp, ← op_comp, Iso.hom_inv_id, op_id]
  simp

/-- Reflexivity on an image is exactly invertibility of the original evaluation
there, because every factor introduced by the dual comparison is invertible. -/
theorem descendedBidualEvaluation_isIso_iff (X : C) :
    IsIso ((descendedBidualEvaluation D L E e hL).app (L.obj X)) ↔
      IsIso (L.map (D.evaluation.app X)) := by
  rw [descendedBidualEvaluation_app]
  exact isIso_comp_right_iff _ _

/-- Coherent biduality descends through an essentially surjective functor whose
precomposition on endofunctors is fully faithful. -/
def descendedBiduality [L.EssSurj] : Biduality B where
  functor := E
  evaluation := descendedBidualEvaluation D L E e hL
  coherence := comparisonBidual_coherence D L E e _
    (descendedBidualEvaluation_compatible D L E e hL)

/-- In particular, any compatible dual operation on a localization inherits
its source's specified coherent evaluation. -/
def localizedBidualityOfComparison (W : MorphismProperty C) [L.IsLocalization W] : Biduality B := by
  have := Localization.essSurj L W
  exact descendedBiduality D L E e (Localization.fullyFaithfulWhiskeringLeft L W B)

/-- The localized evaluation preserves the specified comparison equation. -/
theorem localizedBidualityOfComparison_compatible
    (W : MorphismProperty C) [L.IsLocalization W] (X : C) :
    L.map (D.evaluation.app X) ≫ (e.app (op (D.obj X))).hom =
      (localizedBidualityOfComparison D L E e W).evaluation.app (L.obj X) ≫
        E.map (e.app (op X)).hom.op :=
  descendedBidualEvaluation_compatible D L E e
    (Localization.fullyFaithfulWhiskeringLeft L W B) X

/-- Stability of denominators under the dual gives the required opposite inversion. -/
theorem localizationDualInverts (W : MorphismProperty C) [L.IsLocalization W]
    (hD : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W (D.map f)) :
    W.op.IsInvertedBy (D.functor ⋙ L) := by
  intro X Y f hf
  exact Localization.inverts L W _ (hD f.unop hf)

/-- The actual dual operation descended by the localization universal property. -/
def localizationDualFunctor (W : MorphismProperty C) [L.IsLocalization W]
    (hD : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W (D.map f)) : Bᵒᵖ ⥤ B :=
  Localization.lift (D.functor ⋙ L) (localizationDualInverts D L W hD) L.op

/-- The chosen localized operation comes with its canonical comparison. -/
def localizationDualComparison (W : MorphismProperty C) [L.IsLocalization W]
    (hD : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W (D.map f)) :
    D.functor ⋙ L ≅ L.op ⋙ localizationDualFunctor D L W hD :=
  (Localization.fac (D.functor ⋙ L) (localizationDualInverts D L W hD) L.op).symm

/-- Coherent, possibly noninvertible biduality localizes whenever its operation
preserves the given denominators. Reflexivity remains a separate property. -/
def localizedBiduality (W : MorphismProperty C) [L.IsLocalization W]
    (hD : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W (D.map f)) : Biduality B :=
  localizedBidualityOfComparison D L (localizationDualFunctor D L W hD)
    (localizationDualComparison D L W hD) W

end
end Submission.Obl.hs304_local_verdier_theory_exists
