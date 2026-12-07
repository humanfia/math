-- Adapted from this LOT tree, obligation o236, session x0852,
-- commit 9940df623106cbc9cc576351fe9d920729322133, file Submission/Obl/hs304_witt_zero_stably_neutral/Stable.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_localization_witt_kernel_forms.StableNeutral.Algebra

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_localization_witt_kernel_forms.StableNeutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {D : Duality C}

/-- Interchange the last two terms of a threefold orthogonal sum. -/
def sumRightSwap (A B E : D.Form) :
    (Form.orthSum (Form.orthSum A B) E).Isometry
      (Form.orthSum (Form.orthSum A E) B) :=
  Form.Isometry.trans (sumAssoc A B E)
    (Form.Isometry.trans (Form.Isometry.sum (Form.Isometry.refl _) (sumComm B E))
      (Form.Isometry.symm (sumAssoc A E B)))

/-- Stable isometry allows an actual neutral summand on each side. -/
def Stable (A B : D.Form) : Prop :=
  ∃ N M : D.Form, N.IsNeutral ∧ M.IsNeutral ∧
    Nonempty ((Form.orthSum A N).Isometry (Form.orthSum B M))

namespace Stable

protected theorem refl (A : D.Form) : Stable A A :=
  ⟨zeroForm D, zeroForm D, zeroNeutral D, zeroNeutral D, ⟨Form.Isometry.refl _⟩⟩

protected theorem symm {A B : D.Form} (h : Stable A B) : Stable B A := by
  obtain ⟨N, M, hN, hM, ⟨f⟩⟩ := h
  exact ⟨M, N, hM, hN, ⟨Form.Isometry.symm f⟩⟩

protected theorem trans {A B E : D.Form} (h : Stable A B) (k : Stable B E) :
    Stable A E := by
  obtain ⟨N, M, hN, hM, ⟨f⟩⟩ := h
  obtain ⟨P, Q, hP, hQ, ⟨g⟩⟩ := k
  refine ⟨Form.orthSum N P, Form.orthSum Q M, Form.isNeutral_orthSum hN hP,
    Form.isNeutral_orthSum hQ hM, ⟨?_⟩⟩
  exact Form.Isometry.trans (Form.Isometry.symm (sumAssoc A N P))
    (Form.Isometry.trans (Form.Isometry.sum f (Form.Isometry.refl P))
      (Form.Isometry.trans (sumRightSwap B M P)
        (Form.Isometry.trans (Form.Isometry.sum g (Form.Isometry.refl M))
          (sumAssoc E Q M))))

theorem of_isometry {A B : D.Form} (f : A.Isometry B) : Stable A B :=
  ⟨zeroForm D, zeroForm D, zeroNeutral D, zeroNeutral D,
    ⟨Form.Isometry.sum f (Form.Isometry.refl _)⟩⟩

theorem sum {A B E F : D.Form} (h : Stable A B) (k : Stable E F) :
    Stable (Form.orthSum A E) (Form.orthSum B F) := by
  obtain ⟨N, M, hN, hM, ⟨f⟩⟩ := h
  obtain ⟨P, Q, hP, hQ, ⟨g⟩⟩ := k
  refine ⟨Form.orthSum N P, Form.orthSum M Q, Form.isNeutral_orthSum hN hP,
    Form.isNeutral_orthSum hM hQ, ⟨?_⟩⟩
  exact Form.Isometry.trans (Form.interchangeIsometry A E N P)
    (Form.Isometry.trans (Form.Isometry.sum f g) (Form.interchangeIsometry B M F Q))

theorem of_neutral {A : D.Form} (hA : A.IsNeutral) : Stable A (zeroForm D) :=
  ⟨zeroForm D, A, zeroNeutral D, hA, ⟨sumComm A (zeroForm D)⟩⟩

/-- Stable isometry to zero gives the required actual neutral sum. -/
theorem neutral_sum {A : D.Form} (h : Stable A (zeroForm D)) :
    ∃ N E : D.Form, N.IsNeutral ∧ E.IsNeutral ∧ A.IsOrthogonalSum N E := by
  obtain ⟨N, M, hN, hM, ⟨f⟩⟩ := h
  exact ⟨N, Form.orthSum A N, hN,
    Form.isNeutral_of_isometry (Form.Isometry.symm f)
      (Form.isNeutral_orthSum (zeroNeutral D) hM), Form.isOrthogonalSum_orthSum A N⟩

end Stable

/-- Isometry classes with neutral stabilizers already adjoined. -/
def stableSetoid (D : Duality C) : Setoid D.Form where
  r := Stable
  iseqv := ⟨Stable.refl, Stable.symm, Stable.trans⟩

abbrev StableClass (D : Duality C) := Quotient (stableSetoid D)

def stableClass (A : D.Form) : StableClass D := Quotient.mk _ A

scoped instance stableZero (D : Duality C) : Zero (StableClass D) :=
  ⟨stableClass (zeroForm D)⟩

scoped instance stableAdd (D : Duality C) : Add (StableClass D) :=
  ⟨Quotient.map₂ Form.orthSum (fun _ _ h _ _ k => Stable.sum h k)⟩

scoped instance stableAddCommMonoid (D : Duality C) : AddCommMonoid (StableClass D) where
  zero := 0
  add := (· + ·)
  add_assoc := by
    intro a b c
    induction a using Quotient.inductionOn with | _ A =>
    induction b using Quotient.inductionOn with | _ B =>
    induction c using Quotient.inductionOn with | _ E =>
    exact Quotient.sound (Stable.of_isometry (sumAssoc A B E))
  zero_add := by
    intro a
    induction a using Quotient.inductionOn with | _ A =>
    exact Quotient.sound (Stable.of_isometry
      (Form.Isometry.trans (sumComm _ A) (sumZero A)))
  add_zero := by
    intro a
    induction a using Quotient.inductionOn with | _ A =>
    exact Quotient.sound (Stable.of_isometry (sumZero A))
  add_comm := by
    intro a b
    induction a using Quotient.inductionOn with | _ A =>
    induction b using Quotient.inductionOn with | _ B =>
    exact Quotient.sound (Stable.of_isometry (sumComm A B))
  nsmul := nsmulRec

/-- Neutral forms represent zero in the stable quotient. -/
theorem stableClass_neutral {A : D.Form} (hA : A.IsNeutral) : stableClass A = 0 :=
  Quotient.sound (Stable.of_neutral hA)

/-- The diagonal lagrangian gives additive inverses without choosing negative
stabilizers or assuming cancellation of forms. -/
theorem stableClass_exists_inverse (a : StableClass D) : ∃ b, b + a = 0 := by
  induction a using Quotient.inductionOn with | _ A =>
  refine ⟨stableClass (Form.neg A), ?_⟩
  change stableClass (Form.orthSum (Form.neg A) A) = 0
  exact stableClass_neutral
    (Form.isNeutral_of_isometry (sumComm A (Form.neg A)) (diagonalNeutral A))

scoped instance stableNeg (D : Duality C) : Neg (StableClass D) :=
  ⟨fun a => (stableClass_exists_inverse a).choose⟩

scoped instance stableAddCommGroup (D : Duality C) : AddCommGroup (StableClass D) where
  __ := stableAddCommMonoid D
  neg := Neg.neg
  neg_add_cancel a := (stableClass_exists_inverse a).choose_spec
  zsmul := zsmulRec

end
end Submission.Obl.hs304_localization_witt_kernel_forms.StableNeutral
