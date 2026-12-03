import Submission.Obl.hs304_local_verdier_theory_exists.MirrorComparisonShift
import Submission.Obl.hs304_local_verdier_theory_exists.MirrorNativeHomotopyShift
import Submission.Obl.hs304_local_verdier_theory_exists.BidualityFunctorShift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
    {D : Biduality C} {E : Biduality B} [D.functor.Additive] [E.functor.Additive]
    (F : BidualityFunctor D E) [F.functor.Additive]

/-- Keep the literal native homotopy functor's shifts in the comparison packet. -/
abbrev mirrorHomotopyBidualityFunctorCommShift (m : ℤ) (hm : Odd m) :
    (mirrorHomotopyBidualityFunctor F m hm).functor.CommShift ℤ := by
  change (F.functor.mapHomotopyCategory (.up ℤ)).CommShift ℤ
  infer_instance

/-- An actual coefficient pairing comparison descends to the normalized native
homotopy operation with exactly the signed data used for duality exactness. -/
theorem mirrorHomotopyBidualityFunctor_comparison_native_commShift (m : ℤ) (hm : Odd m) :
    letI : (mirrorHomotopyBiduality D m hm).functor.CommShift ℤ :=
      mirrorSignedNativeHomotopyCommShift D m
    letI : (mirrorHomotopyBiduality E m hm).functor.CommShift ℤ :=
      mirrorSignedNativeHomotopyCommShift E m
    letI := mirrorHomotopyBidualityFunctorCommShift F m hm
    NatTrans.CommShift (mirrorHomotopyBidualityFunctor F m hm).comparison.hom ℤ := by
  letI : (mirrorBiduality D m).functor.CommShift ℤ := mirrorCochainCommShift D m (-1)
  letI : (mirrorBiduality E m).functor.CommShift ℤ := mirrorCochainCommShift E m (-1)
  letI : (mirrorHomotopyBiduality D m hm).functor.CommShift ℤ :=
    mirrorSignedNativeHomotopyCommShift D m
  letI : (mirrorHomotopyBiduality E m hm).functor.CommShift ℤ :=
    mirrorSignedNativeHomotopyCommShift E m
  letI : (mirrorToHomotopyBidualityFunctor D m hm).functor.CommShift ℤ :=
    inferInstanceAs ((HomotopyCategory.quotient C (.up ℤ)).CommShift ℤ)
  letI : (mirrorToHomotopyBidualityFunctor E m hm).functor.CommShift ℤ :=
    inferInstanceAs ((HomotopyCategory.quotient B (.up ℤ)).CommShift ℤ)
  letI : (mirrorCochainBidualityFunctor F m).functor.CommShift ℤ :=
    inferInstanceAs ((F.functor.mapHomologicalComplex (.up ℤ)).CommShift ℤ)
  letI : NatTrans.CommShift (mirrorToHomotopyBidualityFunctor D m hm).comparison.hom ℤ :=
    mirrorHomotopyComparison_native_signed_commShift D m hm
  letI : NatTrans.CommShift (mirrorToHomotopyBidualityFunctor E m hm).comparison.hom ℤ :=
    mirrorHomotopyComparison_native_signed_commShift E m hm
  letI : NatTrans.CommShift (mirrorCochainBidualityFunctor F m).comparison.hom ℤ :=
    mirrorCochainComparison_commShift F m (-1)
  letI := bidualityFunctorCompCommShift (mirrorCochainBidualityFunctor F m)
    (mirrorToHomotopyBidualityFunctor E m hm)
  letI := bidualityFunctor_comp_comparison_commShift (mirrorCochainBidualityFunctor F m)
    (mirrorToHomotopyBidualityFunctor E m hm)
  letI : (mirrorToHomotopyBidualityFunctor D m hm).functor.Full :=
    inferInstanceAs (HomotopyCategory.quotient C (.up ℤ)).Full
  letI : (mirrorToHomotopyBidualityFunctor D m hm).functor.EssSurj :=
    inferInstanceAs (HomotopyCategory.quotient C (.up ℤ)).EssSurj
  letI := mirrorHomotopyBidualityFunctorCommShift F m hm
  exact descendedBidualityFunctor_comparison_commShift
    (mirrorToHomotopyBidualityFunctor D m hm)
    ((mirrorCochainBidualityFunctor F m).comp (mirrorToHomotopyBidualityFunctor E m hm))
    (F.functor.mapHomotopyCategory (.up ℤ))
    (F.functor.mapHomotopyCategoryFactors (.up ℤ)).symm
    (fullyFaithfulPrecompositionOp (HomotopyCategory.quotient C (.up ℤ))
      (Functor.FullyFaithful.ofFullyFaithful _))

/-- The actual odd normalization uses the same exact comparison on every object. -/
theorem oddNormalizedHomotopyBidualityFunctor_comparison_native_commShift (j : ℕ) :
    letI : (oddNormalizedHomotopyBiduality D j).functor.CommShift ℤ :=
      oddNormalizedNativeHomotopyCommShift D j
    letI : (oddNormalizedHomotopyBiduality E j).functor.CommShift ℤ :=
      oddNormalizedNativeHomotopyCommShift E j
    letI : (oddNormalizedHomotopyBidualityFunctor F j).functor.CommShift ℤ :=
      mirrorHomotopyBidualityFunctorCommShift F (2 * j + 3 : ℤ) ⟨j + 1, by omega⟩
    NatTrans.CommShift (oddNormalizedHomotopyBidualityFunctor F j).comparison.hom ℤ :=
  mirrorHomotopyBidualityFunctor_comparison_native_commShift F
    (2 * j + 3 : ℤ) ⟨j + 1, by omega⟩

end
end Submission.Obl.hs304_local_verdier_theory_exists
