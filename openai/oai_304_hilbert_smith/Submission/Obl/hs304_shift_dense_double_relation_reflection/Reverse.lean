import Submission.Obl.hs304_shift_dense_double_relation_reflection.Stabilization
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Neutral

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_shift_dense_double_relation_reflection

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v₁ u₁ v₂ u₂

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasBinaryBiproducts A]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C] {DA : Duality A} {DC : Duality C}
  (G : ExactDualityFunctor DA DC) [G.functor.Full] [G.functor.Faithful]
  (hdense : ∀ Y : C, G.functor.essImage (Y ⊞ Y⟦(1 : ℤ)⟧))

/-- Lift the stabilized double of a target form and take its native source class. -/
def reverseClass (b : DC.Form) : WittGroup DA :=
  preimageClass G.toDualityFunctor (Form.stabilizedDouble b) (essImage_stabilizedDouble G hdense b)

/-- The lifted class is invariant under actual isometries. -/
theorem reverseClass_isometry {b c : DC.Form} (f : b.Isometry c) :
    reverseClass G hdense b = reverseClass G hdense c := by
  apply preimageClass_isometry
  exact Form.stabilizedDoubleIsometry f

/-- The lifted class preserves the chosen orthogonal sum. -/
theorem reverseClass_orthSum (b c : DC.Form) :
    reverseClass G hdense (Form.orthSum b c) = reverseClass G hdense b +
      reverseClass G hdense c := by
  letI := G.additive
  let e := Form.stabilizedDoubleSumIsometry b c
  have he := Functor.essImage.ofIso e.iso
    (essImage_stabilizedDouble G hdense (Form.orthSum b c))
  change preimageClass G.toDualityFunctor (Form.stabilizedDouble (Form.orthSum b c)) _ = _
  calc
    _ = preimageClass G.toDualityFunctor
        (Form.orthSum (Form.stabilizedDouble b) (Form.stabilizedDouble c)) he := by
      apply preimageClass_isometry
      exact e
    _ = _ := by
      apply preimageClass_orthSum

/-- The lifted class changes sign with the pairing. -/
theorem reverseClass_neg (b : DC.Form) :
    reverseClass G hdense (Form.neg b) = -reverseClass G hdense b := by
  letI := G.additive
  let e := Form.stabilizedDoubleNegIsometry b
  have he := Functor.essImage.ofIso e.iso
    (essImage_stabilizedDouble G hdense (Form.neg b))
  change preimageClass G.toDualityFunctor (Form.stabilizedDouble (Form.neg b)) _ = _
  calc
    _ = preimageClass G.toDualityFunctor (Form.neg (Form.stabilizedDouble b)) he := by
      apply preimageClass_isometry
      exact e
    _ = _ := by
      apply preimageClass_neg

/-- The lifted class respects every actual orthogonal-sum witness. -/
theorem reverseClass_isOrthogonalSum (b c e : DC.Form) (h : b.IsOrthogonalSum c e) :
    reverseClass G hdense e = reverseClass G hdense b + reverseClass G hdense c := by
  obtain ⟨f, hf⟩ := h
  exact (reverseClass_isometry G hdense
    (Form.isometryOfIsOrthogonalSum f hf)).trans (reverseClass_orthSum G hdense b c)

/-- The lifted class respects every actual opposite-pairing witness. -/
theorem reverseClass_isOpposite (b c : DC.Form) (h : b.IsOpposite c) :
    reverseClass G hdense b + reverseClass G hdense c = 0 := by
  obtain ⟨f, hf⟩ := h
  have he := reverseClass_isometry G hdense (Form.isometryNegOfIsOpposite f hf)
  rw [← he, reverseClass_neg, add_neg_cancel]

/-- On forms coming from the source, the reverse class is exactly doubling. -/
theorem reverseClass_mapForm (a : DA.Form) :
    reverseClass G hdense (G.toDualityFunctor.mapForm a) = 2 • wittClass DA a := by
  change preimageClass G.toDualityFunctor (Form.stabilizedDouble (G.toDualityFunctor.mapForm a)) _ = _
  calc
    _ = wittClass DA (Form.stabilizedDouble a) := by
      apply preimageClass_eq_of_isometry
      exact mapStabilizedDoubleIsometry G a
    _ = _ := Form.wittClass_stabilizedDouble a

/-- Stable reflection kills the neutral generator. -/
theorem reverseClass_neutral (b : DC.Form) (hb : b.IsNeutral) :
    reverseClass G hdense b = 0 :=
  preimageClass_stabilizedDouble_neutral G hdense b hb _

/-- Stabilized lifting gives an additive reverse map on the literal native Witt quotient. -/
def reverseWittMap : WittGroup DC →+ WittGroup DA :=
  liftWitt (reverseClass G hdense)
    (fun _ _ f => reverseClass_isometry G hdense f)
    (reverseClass_isOrthogonalSum G hdense)
    (reverseClass_isOpposite G hdense) (reverseClass_neutral G hdense)

@[simp] theorem reverseWittMap_wittClass (b : DC.Form) :
    reverseWittMap G hdense (wittClass DC b) = reverseClass G hdense b := by
  exact liftWitt_wittClass _ _ _ _ _ b

/-- This reverse homomorphism doubles classes of all source forms. -/
theorem reverseWittMap_mapForm (a : DA.Form) :
    reverseWittMap G hdense (wittClass DC (G.toDualityFunctor.mapForm a)) =
      2 • wittClass DA a := by
  rw [reverseWittMap_wittClass, reverseClass_mapForm]

end
end Submission.Obl.hs304_shift_dense_double_relation_reflection
