import Submission.Obl.hs304_local_verdier_theory_exists.MirrorShiftComparison
import Submission.Obl.hs304_local_verdier_theory_exists.NativeHomotopyShift
import Submission.Obl.hs304_local_verdier_theory_exists.Contravariant.Triangulated

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Contravariant
noncomputable section
variable {C : Type*} [Category* C] [Preadditive C]
    (D : Biduality C) [D.functor.Additive] (m : ℤ)

/-- The exact shift data on the literal normalized native homotopy operation. -/
abbrev mirrorSignedNativeHomotopyCommShift : (mirrorHomotopyFunctor D m).CommShift ℤ := by
  letI := nativeHomotopyDualCommShift D
  letI := signedShiftCommShift (C := HomotopyCategory C (.up ℤ)) (-m)
  dsimp only [mirrorHomotopyFunctor]
  infer_instance

theorem mirrorHomotopyComparison_native_signed_commShift (hm : Odd m) :
    letI : (mirrorBiduality D m).functor.CommShift ℤ := mirrorCochainCommShift D m (-1)
    letI := mirrorSignedNativeHomotopyCommShift D m
    NatTrans.CommShift (mirrorHomotopyComparison D m hm).hom ℤ := by
  letI : (cochainBiduality D).functor.CommShift ℤ := cochainDualCommShift D
  letI : (cochainDual D).CommShift ℤ := cochainDualCommShift D
  letI := nativeHomotopyDualCommShift D
  letI := signedShiftCommShift (C := CochainComplex C ℤ) (-m)
  letI := signedShiftCommShift (C := HomotopyCategory C (.up ℤ)) (-m)
  letI : (mirrorBiduality D m).functor.CommShift ℤ := mirrorCochainCommShift D m (-1)
  letI : (mirrorCochainFunctor D m).CommShift ℤ := mirrorCochainCommShift D m (-1)
  letI := mirrorSignedNativeHomotopyCommShift D m
  letI : NatTrans.CommShift (bidualHomotopyComparison D).hom ℤ :=
    bidualHomotopyComparison_native_commShift D
  letI := mirrorCochainShiftComparison_commShift D m hm
  letI := commShiftIso_signed_commShift (HomotopyCategory.quotient C (.up ℤ)) (-m)
  let a := Functor.isoWhiskerRight (mirrorCochainShiftComparison D m hm)
    (HomotopyCategory.quotient C (.up ℤ))
  let b := Functor.associator (cochainDual D) (shiftFunctor (CochainComplex C ℤ) (-m))
    (HomotopyCategory.quotient C (.up ℤ))
  let c := Functor.isoWhiskerLeft (cochainDual D)
    ((HomotopyCategory.quotient C (.up ℤ)).commShiftIso (-m))
  let d := (Functor.associator (cochainDual D) (HomotopyCategory.quotient C (.up ℤ))
    (shiftFunctor (HomotopyCategory C (.up ℤ)) (-m))).symm
  let e := Functor.isoWhiskerRight (bidualHomotopyComparison D)
    (shiftFunctor (HomotopyCategory C (.up ℤ)) (-m))
  let f := Functor.associator (HomotopyCategory.quotient C (.up ℤ)).op
    (bidualHomotopyFunctor D) (shiftFunctor (HomotopyCategory C (.up ℤ)) (-m))
  letI ha : NatTrans.CommShift a.hom ℤ := by dsimp [a]; infer_instance
  letI hb : NatTrans.CommShift b.hom ℤ := by dsimp [b]; infer_instance
  letI hc : NatTrans.CommShift c.hom ℤ := by dsimp [c]; infer_instance
  letI hd : NatTrans.CommShift d.hom ℤ := by dsimp [d]; infer_instance
  letI he : NatTrans.CommShift e.hom ℤ := by dsimp [e]; infer_instance
  letI hf : NatTrans.CommShift f.hom ℤ := by dsimp [f]; infer_instance
  have hcomp := NatTrans.CommShift.comp a.hom (b.hom ≫ c.hom ≫ d.hom ≫ e.hom ≫ f.hom) ℤ
  change NatTrans.CommShift (a ≪≫ b ≪≫ c ≪≫ d ≪≫ e ≪≫ f).hom ℤ
  simp only [mirrorHomotopyComparison, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Iso.symm_hom]
  exact hcomp

/-- The original mirror evaluation commutes with the signed shift data on the
actual normalized homotopy functor, rather than a replacement evaluation. -/
theorem mirrorHomotopyBiduality_evaluation_native_signed_commShift (hm : Odd m) :
    letI : (mirrorHomotopyBiduality D m hm).functor.CommShift ℤ :=
      mirrorSignedNativeHomotopyCommShift D m
    letI := rightOpShiftData (mirrorHomotopyBiduality D m hm).functor
    NatTrans.CommShift (mirrorHomotopyBiduality D m hm).evaluation ℤ := by
  letI : (mirrorBiduality D m).functor.CommShift ℤ := mirrorCochainCommShift D m (-1)
  letI := mirrorSignedNativeHomotopyCommShift D m
  letI := rightOpShiftData (mirrorHomotopyFunctor D m)
  letI := mirrorHomotopyComparison_native_signed_commShift D m hm
  exact descendedBidualEvaluation_commShift (mirrorBiduality D m)
    (HomotopyCategory.quotient C (.up ℤ)) (mirrorHomotopyFunctor D m)
    (mirrorHomotopyComparison D m hm) (Functor.FullyFaithful.ofFullyFaithful _)
    (mirrorBidualEvaluation_commShift D m (-1))

/-- The prescribed odd-dimensional native shift data. -/
abbrev oddNormalizedNativeHomotopyCommShift (j : ℕ) :
    (oddNormalizedHomotopyBiduality D j).functor.CommShift ℤ :=
  mirrorSignedNativeHomotopyCommShift D (2 * j + 3 : ℤ)

theorem oddNormalizedHomotopyBiduality_evaluation_native_signed_commShift (j : ℕ) :
    letI := oddNormalizedNativeHomotopyCommShift D j
    letI := rightOpShiftData (oddNormalizedHomotopyBiduality D j).functor
    NatTrans.CommShift (oddNormalizedHomotopyBiduality D j).evaluation ℤ := by
  exact mirrorHomotopyBiduality_evaluation_native_signed_commShift D (2 * j + 3 : ℤ)
    ⟨j + 1, by omega⟩

variable [HasZeroObject C] [HasBinaryBiproducts C]

/-- Exactness of the native raw homotopy dual passes to its actual normalized
operation with the signed shift comparison. -/
theorem mirrorHomotopyFunctor_native_signed_isTriangulated
    (hD : letI := nativeHomotopyDualCommShift D
      (bidualHomotopyFunctor D).IsTriangulated) :
    letI := mirrorSignedNativeHomotopyCommShift D m
    (mirrorHomotopyFunctor D m).IsTriangulated := by
  letI := nativeHomotopyDualCommShift D
  letI := hD
  letI := signedShiftCommShift (C := HomotopyCategory C (.up ℤ)) (-m)
  letI := signedShift_isTriangulated (C := HomotopyCategory C (.up ℤ)) (-m)
  change (bidualHomotopyFunctor D ⋙ shiftFunctor (HomotopyCategory C (.up ℤ)) (-m)).IsTriangulated
  infer_instance

/-- The actual unsigned homotopy dual is triangulated with its native data. -/
theorem nativeHomotopyDual_isTriangulated :
    letI := nativeHomotopyDualCommShift D
    (bidualHomotopyFunctor D).IsTriangulated := by
  letI := nativeHomotopyDualCommShift D
  change ((Contravariant.homotopyFunctorCov D.functor).op ⋙
    unopUnop (HomotopyCategory C (.up ℤ))).IsTriangulated
  infer_instance

/-- The actual normalized homotopy operation is exact under precisely the signed
native data for which its original evaluation commutes with shifts. -/
theorem mirrorHomotopyFunctor_native_isTriangulated :
    letI := mirrorSignedNativeHomotopyCommShift D m
    (mirrorHomotopyFunctor D m).IsTriangulated :=
  mirrorHomotopyFunctor_native_signed_isTriangulated D m (nativeHomotopyDual_isTriangulated D)

end
end Submission.Obl.hs304_local_verdier_theory_exists
