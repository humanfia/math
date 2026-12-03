import Submission.Obl.hs304_local_verdier_theory_exists.RestrictedComparison
import Submission.Obl.hs304_local_verdier_theory_exists.RestrictedBidualShift
import Submission.Obl.hs304_local_verdier_theory_exists.CoefficientHomotopyComparisonShift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C B : Type*} [Category* C] [Category* B]
    [HasShift C ℤ] [HasShift B ℤ]
    {D : Biduality C} {E : Biduality B}
    [D.functor.CommShift ℤ] [E.functor.CommShift ℤ]
    (P : ObjectProperty C) (Q : ObjectProperty B)
    [P.IsStableUnderShift ℤ] [Q.IsStableUnderShift ℤ]
    (hP : ∀ X : P.FullSubcategory, P (D.obj X.obj))
    (hQ : ∀ X : Q.FullSubcategory, Q (E.obj X.obj))
    (F : BidualityFunctor D E) [F.functor.CommShift ℤ]
    (hF : ∀ X : P.FullSubcategory, Q (F.functor.obj X.obj))

/-- The actual restricted operation uses the native full-inclusion shifts. -/
abbrev restrictedComparisonFunctorCommShift :
    (F.restrict P Q hP hQ hF).functor.CommShift ℤ :=
  ObjectProperty.commShiftLift Q (P.ι ⋙ F.functor) hF

/-- Restricting a comparison preserves its specified shift equation. -/
theorem restrictedComparison_commShift [NatTrans.CommShift F.comparison.hom ℤ] :
    letI : (restrictedBiduality D P hP).functor.CommShift ℤ :=
      restrictedBidualFunctorCommShift D P hP
    letI : (restrictedBiduality E Q hQ).functor.CommShift ℤ :=
      restrictedBidualFunctorCommShift E Q hQ
    letI := restrictedComparisonFunctorCommShift P Q hP hQ F hF
    NatTrans.CommShift (F.restrict P Q hP hQ hF).comparison.hom ℤ := by
  letI : (restrictedBiduality D P hP).functor.CommShift ℤ :=
    restrictedBidualFunctorCommShift D P hP
  letI : (restrictedBiduality E Q hQ).functor.CommShift ℤ :=
    restrictedBidualFunctorCommShift E Q hQ
  letI := restrictedComparisonFunctorCommShift P Q hP hQ F hF
  let eD := P.liftCompιIso (P.ι.op ⋙ D.functor) (fun X => hP X.unop)
  let eE := Q.liftCompιIso (Q.ι.op ⋙ E.functor) (fun X => hQ X.unop)
  let eF := Q.liftCompιIso (P.ι ⋙ F.functor) hF
  letI : NatTrans.CommShift eD.hom ℤ :=
    ObjectProperty.commShift_liftCompιIso_hom P (P.ι.op ⋙ D.functor) (fun X => hP X.unop)
  letI : NatTrans.CommShift eE.hom ℤ :=
    ObjectProperty.commShift_liftCompιIso_hom Q (Q.ι.op ⋙ E.functor) (fun X => hQ X.unop)
  letI : NatTrans.CommShift eF.hom ℤ :=
    ObjectProperty.commShift_liftCompιIso_hom Q (P.ι ⋙ F.functor) hF
  letI := opComp_commShift P.ι F.functor
  letI := opComp_commShift (F.restrict P Q hP hQ hF).functor Q.ι
  let l := Functor.associator (restrictedBiduality D P hP).functor
      (F.restrict P Q hP hQ hF).functor Q.ι ≪≫
    isoWhiskerLeft (restrictedBiduality D P hP).functor eF ≪≫
    (Functor.associator (restrictedBiduality D P hP).functor P.ι F.functor).symm ≪≫
    isoWhiskerRight eD F.functor ≪≫ Functor.associator P.ι.op D.functor F.functor
  let k := isoWhiskerLeft P.ι.op F.comparison
  let r := (Functor.associator P.ι.op F.functor.op E.functor).symm ≪≫
    isoWhiskerRight (Functor.opComp P.ι F.functor).symm E.functor ≪≫
    isoWhiskerRight (NatIso.op eF) E.functor ≪≫
    isoWhiskerRight (Functor.opComp (F.restrict P Q hP hQ hF).functor Q.ι) E.functor
  let s := Functor.associator (F.restrict P Q hP hQ hF).functor.op Q.ι.op E.functor ≪≫
    isoWhiskerLeft (F.restrict P Q hP hQ hF).functor.op eE.symm ≪≫
    (Functor.associator (F.restrict P Q hP hQ hF).functor.op
      (restrictedBiduality E Q hQ).functor Q.ι).symm
  letI : NatTrans.CommShift l.hom ℤ := by dsimp [l]; infer_instance
  letI : NatTrans.CommShift k.hom ℤ := by dsimp [k]; infer_instance
  letI : NatTrans.CommShift r.hom ℤ := by dsimp [r]; infer_instance
  letI : NatTrans.CommShift s.hom ℤ := by dsimp [s]; infer_instance
  refine NatTrans.CommShift.of_comp_faithful (G := Q.ι) (h := ?_)
  have heq : whiskerRight (F.restrict P Q hP hQ hF).comparison.hom Q.ι =
      (l ≪≫ k ≪≫ r ≪≫ s).hom := by
    ext X
    simp [l, k, r, s, eD, eE, eF, BidualityFunctor.restrict,
      BidualityFunctor.compare, ObjectProperty.liftCompιIso]
    erw [Category.id_comp, Category.comp_id]
  rw [heq]
  exact NatTrans.CommShift.comp l.hom (k.hom ≫ r.hom ≫ s.hom) ℤ

end
end Submission.Obl.hs304_local_verdier_theory_exists
