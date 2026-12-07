import Submission.Lib.HS304PoleRowInputs
import Submission.Obl.hs304_witt_zero_stably_neutral.Algebra

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_point_endpoint_recognition

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open Submission.Obl.hs304_witt_zero_stably_neutral

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C] {D : Duality C} {S : ObjectProperty C}

/-- Endpoint isometries retain the same supported neutral total and lagrangian. -/
theorem neutralDiffIn_transport {A A' B B' : D.Form}
    (a : A.Isometry A') (b : B.Isometry B') (h : NeutralDiffIn D S A B) :
    NeutralDiffIn D S A' B' := by
  obtain ⟨N, M, hn, ⟨e, he⟩, hm⟩ := h
  let k : M.Isometry (Form.orthSum A' N) :=
    Form.Isometry.trans (Form.isometryOfIsOrthogonalSum e he)
      (Form.Isometry.sum a (Form.Isometry.refl N))
  refine ⟨N, M, ?_, ⟨k.iso, k.preserves⟩, hm⟩
  exact Form.isOpposite_of_isometry_neg
    (Form.Isometry.trans (Form.Isometry.neg (Form.Isometry.symm b))
      (Form.isometryNegOfIsOpposite hn.choose hn.choose_spec))

/-- The zero form has a zero lagrangian, so both objects satisfy any property
containing the chosen zero object. -/
theorem zero_neutralIn (hzero : S (0 : C)) : NeutralIn D S (zeroForm D) := by
  let Z := zeroForm D
  let e : (Form.neg Z).Isometry Z :=
    ⟨Iso.refl _, (isZero_zero C).eq_of_src _ _⟩
  let k : (Form.orthSum Z (Form.neg Z)).Isometry Z :=
    Form.Isometry.trans (Form.Isometry.sum (Form.Isometry.refl Z) e) (sumZero Z)
  exact ⟨hzero, Form.Lagrangian.ofIsometry (diagonalLagrangian Z) k, hzero⟩

/-- A supported neutral form is supported stably neutral by adding the zero form. -/
theorem neutralIn_stablyNeutralIn {A : D.Form} (hzero : S (0 : C))
    (hA : NeutralIn D S A) : StablyNeutralIn D S A := by
  let k := Form.Isometry.symm (sumZero A)
  exact ⟨zeroForm D, A, zero_neutralIn hzero, ⟨k.iso, k.preserves⟩, hA⟩

/-- Actual supported neutral difference supplies the literal supported Witt relation. -/
theorem neutralDiffIn_wittEqIn {A B : D.Form} (hzero : S (0 : C))
    (h : NeutralDiffIn D S A B) : WittEqIn D S A B := by
  obtain ⟨N, M, hn, hsum, hm⟩ := h
  exact ⟨N, M, hn, hsum, neutralIn_stablyNeutralIn hzero hm⟩

end
end Submission.Obl.hs304_native_point_endpoint_recognition
