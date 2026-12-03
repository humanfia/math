import Submission.Obl.hs304_local_verdier_theory_exists.Descent

/-! Structural shift compatibility of transported and descended comparisons. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor Opposite
open CategoryTheory.Pretriangulated.Opposite
noncomputable section
variable {C B A : Type*} [Category* C] [Category* B] [Category* A]
  [HasShift C ℤ] [HasShift B ℤ] [HasShift A ℤ]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}
  {T : Submission.Lib.HS304CategoricalForms.Biduality A}
  [D.functor.CommShift ℤ] [E.functor.CommShift ℤ] [T.functor.CommShift ℤ]

/-- Transport of the underlying functor retains shift compatibility of the
original comparison and of the specified transporting isomorphism. -/
theorem BidualityFunctor.transport_comparison_commShift
    (F : BidualityFunctor D E) [F.functor.CommShift ℤ]
    [NatTrans.CommShift F.comparison.hom ℤ]
    {G : C ⥤ B} [G.CommShift ℤ] (p : F.functor ≅ G) [NatTrans.CommShift p.hom ℤ] :
    letI : (F.transport p).functor.CommShift ℤ := inferInstanceAs (G.CommShift ℤ)
    NatTrans.CommShift (F.transport p).comparison.hom ℤ := by
  letI : (F.transport p).functor.CommShift ℤ := inferInstanceAs (G.CommShift ℤ)
  let c := isoWhiskerLeft D.functor p.symm ≪≫ F.comparison ≪≫
    isoWhiskerRight (NatIso.op p.symm) E.functor
  have heq : (F.transport p).comparison.hom = c.hom := by
    ext X
    simp [c, BidualityFunctor.transport, BidualityFunctor.compare,
      Submission.Lib.HS304CategoricalForms.Biduality.map]
  rw [heq]
  dsimp [c]
  infer_instance

/-- Composition retains the chosen shifts of both comparisons. -/
theorem BidualityFunctor.comp_comparison_commShift
    (F : BidualityFunctor D E) (G : BidualityFunctor E T)
    [F.functor.CommShift ℤ] [G.functor.CommShift ℤ]
    [NatTrans.CommShift F.comparison.hom ℤ] [NatTrans.CommShift G.comparison.hom ℤ]
    [NatTrans.CommShift (Functor.opComp F.functor G.functor).hom ℤ] :
    letI : (F.comp G).functor.CommShift ℤ :=
      inferInstanceAs ((F.functor ⋙ G.functor).CommShift ℤ)
    NatTrans.CommShift (F.comp G).comparison.hom ℤ := by
  letI : (F.comp G).functor.CommShift ℤ :=
    inferInstanceAs ((F.functor ⋙ G.functor).CommShift ℤ)
  let c := (Functor.associator D.functor F.functor G.functor).symm ≪≫
    isoWhiskerRight F.comparison G.functor ≪≫
    Functor.associator F.functor.op E.functor G.functor ≪≫
    isoWhiskerLeft F.functor.op G.comparison ≪≫
    (Functor.associator F.functor.op G.functor.op T.functor).symm ≪≫
    isoWhiskerRight (Functor.opComp F.functor G.functor).symm T.functor
  have heq : (F.comp G).comparison.hom = c.hom := by
    ext X
    simp [c, BidualityFunctor.comp, BidualityFunctor.compare]
  rw [heq]
  dsimp [c]
  infer_instance

/-- Every factor in the comparison on models respects the given shifts. -/
theorem comparisonDescentModel_commShift
    (Q : BidualityFunctor D E) (K : BidualityFunctor D T) (H : B ⥤ A)
    [Q.functor.CommShift ℤ] [K.functor.CommShift ℤ] [H.CommShift ℤ]
    [NatTrans.CommShift Q.comparison.hom ℤ] [NatTrans.CommShift K.comparison.hom ℤ]
    (p : K.functor ≅ Q.functor ⋙ H) [NatTrans.CommShift p.hom ℤ]
    [NatTrans.CommShift (Functor.opComp Q.functor H).hom ℤ] :
    NatTrans.CommShift (comparisonDescentModel Q K H p).hom ℤ := by
  letI : (K.transport p).functor.CommShift ℤ :=
    inferInstanceAs ((Q.functor ⋙ H).CommShift ℤ)
  letI htransport := BidualityFunctor.transport_comparison_commShift K p
  change NatTrans.CommShift
    ((Functor.associator Q.functor.op E.functor H).inv ≫
      whiskerRight Q.comparison.inv H ≫
      (Functor.associator D.functor Q.functor H).hom ≫
      (K.transport p).comparison.hom ≫
      whiskerRight (Functor.opComp Q.functor H).hom T.functor ≫
      (Functor.associator Q.functor.op H.op T.functor).hom) ℤ
  infer_instance

end
end Submission.Obl.hs304_local_verdier_theory_exists
