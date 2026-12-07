import Submission.Obl.hs304_local_verdier_theory_exists.Descent

/-! Identity comparison between two presentations of the same weak duality. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
noncomputable section
variable {C : Type*} [Category* C]
  {D E : Submission.Lib.HS304CategoricalForms.Biduality C}

/-- The identity functor preserves duality when its given comparison preserves
the two specified, possibly noninvertible, evaluations. -/
def BidualityFunctor.identityOfComparison (c : D.functor ≅ E.functor)
    (h : ∀ X : C, D.evaluation.app X ≫ (c.app (op (D.obj X))).hom =
      E.evaluation.app X ≫ E.map (c.app (op X)).hom) : BidualityFunctor D E where
  functor := 𝟭 C
  comparison := Functor.rightUnitor D.functor ≪≫ c ≪≫ (Functor.leftUnitor E.functor).symm
  coherent X := by simpa using h X

/-- The inverse comparison preserves evaluation as well. This uses cancellation
through an identity model family and does not invert either evaluation. -/
def BidualityFunctor.identityOfComparisonSymm (c : D.functor ≅ E.functor)
    (h : ∀ X : C, D.evaluation.app X ≫ (c.app (op (D.obj X))).hom =
      E.evaluation.app X ≫ E.map (c.app (op X)).hom) : BidualityFunctor E D := by
  let Q := BidualityFunctor.identityOfComparison c h
  letI : Q.functor.EssSurj := inferInstanceAs ((𝟭 C).EssSurj)
  let r := Functor.rightUnitor E.functor ≪≫ c.symm ≪≫ (Functor.leftUnitor D.functor).symm
  refine { functor := 𝟭 C, comparison := r, coherent := ?_ }
  apply comparison_coherent_of_comp Q (𝟭 C) r
  intro X
  simp [Q, BidualityFunctor.identityOfComparison, r, BidualityFunctor.compare,
    Submission.Lib.HS304CategoricalForms.Biduality.map]

/-- Equivalent pullback form of evaluation compatibility, convenient for actual
compact-cutoff evaluations and their original proper/open comparisons. -/
def BidualityFunctor.ofEvaluationPullback
    {B : Type*} [Category* B]
    {E : Submission.Lib.HS304CategoricalForms.Biduality B}
    (H : C ⥤ B) (c : D.functor ⋙ H ≅ H.op ⋙ E.functor)
    (h : ∀ X : C, H.map (D.evaluation.app X) ≫
      (c.app (op (D.obj X))).hom ≫ E.map (c.app (op X)).inv =
        E.evaluation.app (H.obj X)) : BidualityFunctor D E where
  functor := H
  comparison := c
  coherent X := by
    apply (cancel_mono (E.map (c.app (op X)).inv)).mp
    simpa [Category.assoc, Submission.Lib.HS304CategoricalForms.Biduality.map,
      ← E.functor.map_comp, ← op_comp] using h X

end
end Submission.Obl.hs304_local_verdier_theory_exists
