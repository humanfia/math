-- `supportedForm` and its isometry/lagrangian/class lemmas are adapted from this LOT tree,
-- o242 session x1074 (branch x1074 at 9b45f530, as merged on x1196),
-- Submission/Obl/hs304_translated_pole_localization_data/SupportedForms.lean; the cylinder
-- isometry used there is replaced by the lib `lagrangianOfIsometry`.
import Submission.Lib.HS304PoleRowInputs
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Lib.HS304SignatureAlgebra.WittIsometry
import Submission.Obl.hs304_open_core_image_duality.SupportDuality
import Submission.Obl.hs304_open_core_image_duality.ExactFunctor
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/-!
# Forms with objects in a duality-stable triangulated subcategory

A form of `D` whose object lies in `P` lifts to the restricted duality on `P`.
Isometries, orthogonal sums, opposites and lagrangians in `P` give the Witt
relations of the restriction, so the predicates `NeutralIn`, `StablyNeutralIn`,
`WittEqIn` and `NeutralDiffIn` of `HS304PoleRowInputs` become equalities of
classes in the restricted Witt group.
-/

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304SignatureAlgebra Submission.Lib.HS304PoleRowInputs
open Submission.Obl.hs304_open_core_image_duality
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

section Restricted

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]
  (D : Duality C) (P : ObjectProperty C) [P.IsTriangulated] [P.IsStableUnderRetracts]
  (hP : ∀ X : C, P X → P (D.obj X))

local instance restrictedFormsFull :
    (SupportDuality.restrictedExactInclusion D P hP).functor.Full :=
  inferInstanceAs P.ι.Full

local instance restrictedFormsFaithful :
    (SupportDuality.restrictedExactInclusion D P hP).functor.Faithful :=
  inferInstanceAs P.ι.Faithful

/-- Restrict a form to the invariant full subcategory, retaining its literal
underlying object. -/
def supportedForm (E : D.Form) (hE : P E.obj) :
    (SupportDuality.restrictedDuality D P hP).Form :=
  liftForm (SupportDuality.restrictedExactInclusion D P hP).toDualityFunctor E ⟨E.obj, hE⟩
    (Iso.refl _)

theorem supportedForm_obj (E : D.Form) (hE : P E.obj) :
    (supportedForm D P hP E hE).obj.obj = E.obj := rfl

/-- The included lifted form is isometric to the original one. -/
def supportedFormIsometry (E : D.Form) (hE : P E.obj) :
    ((SupportDuality.restrictedExactInclusion D P hP).toDualityFunctor.mapForm
      (supportedForm D P hP E hE)).Isometry E :=
  liftFormIsometry (SupportDuality.restrictedExactInclusion D P hP).toDualityFunctor
    E ⟨E.obj, hE⟩ (Iso.refl _)

variable {D P hP}

/-- Isometric forms have the same restricted class. -/
theorem supportedForm_class_eq {E E' : D.Form} (hE : P E.obj) (hE' : P E'.obj)
    (e : E.Isometry E') :
    wittClass _ (supportedForm D P hP E hE) = wittClass _ (supportedForm D P hP E' hE') :=
  nativeWittClass_isometry _ (nativeReflectIsometry
    (SupportDuality.restrictedExactInclusion D P hP).toDualityFunctor
    (isometryTrans (supportedFormIsometry D P hP E hE)
      (isometryTrans e (isometrySymm (supportedFormIsometry D P hP E' hE')))))

/-- Restricting the inclusion of a restricted form gives back its class. -/
theorem supportedForm_mapForm (A : (SupportDuality.restrictedDuality D P hP).Form) :
    wittClass _ (supportedForm D P hP
      ((SupportDuality.restrictedExactInclusion D P hP).toDualityFunctor.mapForm A)
      A.obj.property) = wittClass _ A :=
  nativeWittClass_isometry _ (nativeReflectIsometry
    (SupportDuality.restrictedExactInclusion D P hP).toDualityFunctor
    (supportedFormIsometry D P hP _ A.obj.property))

/-- The included class of a lifted form is the original class. -/
theorem supportedForm_class (E : D.Form) (hE : P E.obj) :
    nativeMapWittGroup (SupportDuality.restrictedExactInclusion D P hP)
        (wittClass _ (supportedForm D P hP E hE)) = wittClass D E := by
  rw [nativeMapWittGroup_class]
  exact nativeWittClass_isometry _ (supportedFormIsometry D P hP E hE)

/-- Orthogonal sums inside `P` are orthogonal sums of the restricted forms. -/
theorem supportedForm_class_orthogonal {A B E : D.Form} (hA : P A.obj) (hB : P B.obj)
    (hE : P E.obj) (h : A.IsOrthogonalSum B E) :
    wittClass _ (supportedForm D P hP E hE) =
      wittClass _ (supportedForm D P hP A hA) + wittClass _ (supportedForm D P hP B hB) := by
  apply nativeWittClass_orthogonal
  apply nativeReflectOrthogonal (SupportDuality.restrictedExactInclusion D P hP).toDualityFunctor
    (SupportDuality.restrictedExactInclusion D P hP).additive
  let e := isometryTrans (supportedFormIsometry D P hP E hE)
    (isometryTrans (isometryOfIsOrthogonalSum h)
      (isometryOrthSum (isometrySymm (supportedFormIsometry D P hP A hA))
        (isometrySymm (supportedFormIsometry D P hP B hB))))
  exact ⟨e.iso, e.preserves⟩

/-- Opposite forms inside `P` have opposite restricted classes. -/
theorem supportedForm_class_opposite {A B : D.Form} (hA : P A.obj) (hB : P B.obj)
    (h : A.IsOpposite B) :
    wittClass _ (supportedForm D P hP A hA) + wittClass _ (supportedForm D P hP B hB) = 0 := by
  apply nativeWittClass_opposite
  apply nativeReflectOpposite (SupportDuality.restrictedExactInclusion D P hP).toDualityFunctor
    (SupportDuality.restrictedExactInclusion D P hP).additive
  let e := isometryTrans (isometryNeg (supportedFormIsometry D P hP A hA))
    (isometryTrans (isometryOfIsOpposite h) (isometrySymm (supportedFormIsometry D P hP B hB)))
  exact ⟨e.iso, e.preserves⟩

/-- A lagrangian inside `P` makes the restricted form neutral. -/
theorem supportedForm_isNeutral {E : D.Form} (hE : P E.obj) (L : E.Lagrangian)
    (hL : P L.obj) : (supportedForm D P hP E hE).IsNeutral :=
  ⟨reflectLagrangian (SupportDuality.restrictedExactInclusion D P hP)
    (lagrangianOfIsometry (isometrySymm (supportedFormIsometry D P hP E hE)) L) ⟨L.obj, hL⟩
    (Iso.refl _)⟩

/-- A lagrangian inside `P` kills the restricted class. -/
theorem supportedForm_class_neutral {E : D.Form} (hE : P E.obj) (L : E.Lagrangian)
    (hL : P L.obj) : wittClass _ (supportedForm D P hP E hE) = 0 :=
  nativeWittClass_neutral _ ⟨reflectLagrangian (SupportDuality.restrictedExactInclusion D P hP)
    (lagrangianOfIsometry (isometrySymm (supportedFormIsometry D P hP E hE)) L) ⟨L.obj, hL⟩
    (Iso.refl _)⟩

theorem prop_of_isOpposite {A B : D.Form} (h : A.IsOpposite B) (hA : P A.obj) : P B.obj :=
  P.prop_of_iso h.choose hA

theorem prop_of_isOrthogonalSum {A B E : D.Form} (h : A.IsOrthogonalSum B E)
    (hA : P A.obj) (hB : P B.obj) : P E.obj :=
  P.prop_of_iso h.choose.symm
    (P.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished A.obj B.obj) hA hB)

theorem prop_of_isOrthogonalSum_left {A B E : D.Form}
    (h : A.IsOrthogonalSum B E) (hE : P E.obj) : P A.obj :=
  P.prop_of_retract
    { i := biprod.inl ≫ h.choose.inv
      r := h.choose.hom ≫ biprod.fst
      retract := by simp } hE

theorem prop_of_isOrthogonalSum_right {A B E : D.Form}
    (h : A.IsOrthogonalSum B E) (hE : P E.obj) : P B.obj :=
  P.prop_of_retract
    { i := biprod.inr ≫ h.choose.inv
      r := h.choose.hom ≫ biprod.snd
      retract := by simp } hE

/-- A form neutral inside `P` has zero restricted class. -/
theorem neutralIn_class {E : D.Form} (h : NeutralIn D P E) :
    wittClass _ (supportedForm D P hP E h.1) = 0 := by
  obtain ⟨hE, L, hL⟩ := h
  exact supportedForm_class_neutral hE L hL

/-- A form stably neutral inside `P` has zero restricted class. -/
theorem stablyNeutralIn_class {E : D.Form} (h : StablyNeutralIn D P E) (hE : P E.obj) :
    wittClass _ (supportedForm D P hP E hE) = 0 := by
  obtain ⟨N, E', hN, hsum, hE'⟩ := h
  have hrel := supportedForm_class_orthogonal (hP := hP) hE hN.1 hE'.1 hsum
  rw [neutralIn_class hE', neutralIn_class hN, add_zero] at hrel
  exact hrel.symm

/-- If `A ⊥ B'` has zero class and `B'` is opposite to `B`, then `A` and `B` have
the same restricted class. -/
theorem supportedForm_class_eq_of_sum {A B B' E : D.Form} (hA : P A.obj) (hB : P B.obj)
    (hopp : B.IsOpposite B') (hsum : A.IsOrthogonalSum B' E)
    (hzero : ∀ hE : P E.obj, wittClass _ (supportedForm D P hP E hE) = 0) :
    wittClass _ (supportedForm D P hP A hA) = wittClass _ (supportedForm D P hP B hB) := by
  have hB' : P B'.obj := prop_of_isOpposite hopp hB
  have hE : P E.obj := prop_of_isOrthogonalSum hsum hA hB'
  have h1 := supportedForm_class_orthogonal (hP := hP) hA hB' hE hsum
  have h2 := supportedForm_class_opposite (hP := hP) hB hB' hopp
  rw [hzero hE] at h1
  have h3 : wittClass _ (supportedForm D P hP B hB) =
      -wittClass _ (supportedForm D P hP B' hB') := eq_neg_of_add_eq_zero_left h2
  rw [h3, eq_neg_iff_add_eq_zero]
  exact h1.symm

/-- Witt equality inside `P` is equality of the restricted classes. -/
theorem wittEqIn_class {A B : D.Form} (h : WittEqIn D P A B) (hA : P A.obj)
    (hB : P B.obj) :
    wittClass _ (supportedForm D P hP A hA) = wittClass _ (supportedForm D P hP B hB) := by
  obtain ⟨B', E, hopp, hsum, hst⟩ := h
  exact supportedForm_class_eq_of_sum hA hB hopp hsum (fun hE => stablyNeutralIn_class hst hE)

/-- A neutral difference inside `P` also gives equal restricted classes. -/
theorem neutralDiffIn_class {A B : D.Form} (h : NeutralDiffIn D P A B) (hA : P A.obj)
    (hB : P B.obj) :
    wittClass _ (supportedForm D P hP A hA) = wittClass _ (supportedForm D P hP B hB) := by
  obtain ⟨B', E, hopp, hsum, hN⟩ := h
  exact supportedForm_class_eq_of_sum hA hB hopp hsum (fun _ => neutralIn_class hN)

end Restricted

end
end Submission.Obl.hs304_reduced_stage_chain
