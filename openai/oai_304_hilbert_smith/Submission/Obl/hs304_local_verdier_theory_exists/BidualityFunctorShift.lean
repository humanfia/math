import Submission.Obl.hs304_local_verdier_theory_exists.ComparisonShift
import Submission.Obl.hs304_local_verdier_theory_exists.CoefficientHomotopyComparisonShift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C B A : Type*} [Category* C] [Category* B] [Category* A]
    [HasShift C ℤ] [HasShift B ℤ] [HasShift A ℤ]
    {D : Biduality C} {E : Biduality B} {T : Biduality A}
    [D.functor.CommShift ℤ] [E.functor.CommShift ℤ] [T.functor.CommShift ℤ]

/-- Use the actual composite's canonical underlying shift data. -/
abbrev bidualityFunctorCompCommShift (F : BidualityFunctor D E) (G : BidualityFunctor E T)
    [F.functor.CommShift ℤ] [G.functor.CommShift ℤ] : (F.comp G).functor.CommShift ℤ := by
  change (F.functor ⋙ G.functor).CommShift ℤ
  infer_instance

/-- Composition preserves shift compatibility of the specified pairings. -/
theorem bidualityFunctor_comp_comparison_commShift
    (F : BidualityFunctor D E) (G : BidualityFunctor E T)
    [F.functor.CommShift ℤ] [G.functor.CommShift ℤ]
    [NatTrans.CommShift F.comparison.hom ℤ] [NatTrans.CommShift G.comparison.hom ℤ] :
    letI := bidualityFunctorCompCommShift F G
    NatTrans.CommShift (F.comp G).comparison.hom ℤ := by
  letI := bidualityFunctorCompCommShift F G
  letI := opComp_commShift F.functor G.functor
  exact BidualityFunctor.comp_comparison_commShift F G

/-- Transport preserves the original comparison's shift equation. -/
theorem bidualityFunctor_transport_comparison_commShift
    (F : BidualityFunctor D E) {G : C ⥤ B} (p : F.functor ≅ G)
    [F.functor.CommShift ℤ] [G.CommShift ℤ]
    [NatTrans.CommShift F.comparison.hom ℤ] [NatTrans.CommShift p.hom ℤ] :
    letI : (F.transport p).functor.CommShift ℤ := inferInstanceAs (G.CommShift ℤ)
    NatTrans.CommShift (F.transport p).comparison.hom ℤ := by
  exact BidualityFunctor.transport_comparison_commShift F p

variable (Q : BidualityFunctor D E) (K : BidualityFunctor D T)
    (H : B ⥤ A) (p : K.functor ≅ Q.functor ⋙ H)
    [Q.functor.CommShift ℤ] [K.functor.CommShift ℤ] [H.CommShift ℤ]
    [NatTrans.CommShift Q.comparison.hom ℤ] [NatTrans.CommShift K.comparison.hom ℤ]
    [NatTrans.CommShift p.hom ℤ]

/-- Every comparison in the actual descent formula respects shifts. -/
theorem comparisonDescentModel_native_commShift :
    NatTrans.CommShift (comparisonDescentModel Q K H p).hom ℤ := by
  letI := opComp_commShift Q.functor H
  exact comparisonDescentModel_commShift Q K H p

/-- The original comparison descended through the full model precomposition
retains its native shift equation. -/
theorem descendedBidualityFunctor_comparison_commShift [Q.functor.EssSurj]
    (hQ : ((whiskeringLeft Cᵒᵖ Bᵒᵖ A).obj Q.functor.op).FullyFaithful) :
    letI : (descendedBidualityFunctor Q K H p hQ).functor.CommShift ℤ :=
      inferInstanceAs (H.CommShift ℤ)
    NatTrans.CommShift (descendedBidualityFunctor Q K H p hQ).comparison.hom ℤ := by
  letI : (descendedBidualityFunctor Q K H p hQ).functor.CommShift ℤ :=
    inferInstanceAs (H.CommShift ℤ)
  exact descendedComparison_commShift Q K H p hQ (comparisonDescentModel_native_commShift Q K H p)

/-- Localization preserves shift compatibility of the same specified duality comparison. -/
theorem localizedBidualityFunctor_comparison_commShift
    (W : MorphismProperty C) [Q.functor.IsLocalization W] :
    letI : (localizedBidualityFunctor Q W K H p).functor.CommShift ℤ :=
      inferInstanceAs (H.CommShift ℤ)
    NatTrans.CommShift (localizedBidualityFunctor Q W K H p).comparison.hom ℤ := by
  letI : (localizedBidualityFunctor Q W K H p).functor.CommShift ℤ :=
    inferInstanceAs (H.CommShift ℤ)
  letI := Localization.essSurj Q.functor W
  exact descendedBidualityFunctor_comparison_commShift Q K H p
    (Localization.fullyFaithfulWhiskeringLeft Q.functor.op W.op A)

end
end Submission.Obl.hs304_local_verdier_theory_exists
