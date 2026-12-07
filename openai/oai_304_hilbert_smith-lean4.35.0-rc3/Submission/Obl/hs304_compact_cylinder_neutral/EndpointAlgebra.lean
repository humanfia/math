import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304WittBridge
import Submission.Lib.HS304CategoricalForms.SymmetricTriangle
import Submission.Lib.HS304CategoricalForms.ScalarForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

open Submission.Lib
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- Retain the specified functor and biduality when using the categorical API. -/
abbrev categoricalDuality (D : HS304SheafWitt.Duality C) : HS304CategoricalForms.Duality C :=
  parentDuality D

/-- Both records keep the same object and the same pairing. -/
def categoricalForm (D : HS304SheafWitt.Duality C) : D.Form ≃ (categoricalDuality D).Form where
  toFun := parentForm D
  invFun := sharedForm D
  left_inv A := by cases A; rfl
  right_inv A := by cases A; rfl

@[simp] theorem categoricalForm_obj (D : HS304SheafWitt.Duality C) (A : D.Form) :
    (categoricalForm D A).obj = A.obj := rfl

@[simp] theorem categoricalForm_pairing (D : HS304SheafWitt.Duality C) (A : D.Form) :
    (categoricalForm D A).pairing = A.pairing := rfl

/-- The two isometry records express the same equality of morphisms. -/
def categoricalIsometry (D : HS304SheafWitt.Duality C) (A B : D.Form) :
    A.Isometry B ≃ (categoricalForm D A).Isometry (categoricalForm D B) where
  toFun := parentIsometry D
  invFun := sharedIsometry D
  left_inv f := by cases f; rfl
  right_inv f := by cases f; rfl

/-- Reversing a pairing uses the existing categorical construction. -/
def negativeForm (D : HS304SheafWitt.Duality C) (A : D.Form) : D.Form :=
  sharedForm D ((parentForm D A).neg)

@[simp] theorem negativeForm_obj (D : HS304SheafWitt.Duality C) (A : D.Form) :
    (negativeForm D A).obj = A.obj := rfl

@[simp] theorem negativeForm_pairing_hom (D : HS304SheafWitt.Duality C) (A : D.Form) :
    (negativeForm D A).pairing.hom = -A.pairing.hom := rfl

theorem opposite_negativeForm (D : HS304SheafWitt.Duality C) (A : D.Form) :
    A.IsOpposite (negativeForm D A) := by
  simpa only [negativeForm, sharedForm_parentForm] using sharedForm_isOpposite D (parentForm D A)

/-- The actual block form on the specified binary biproduct. -/
noncomputable def orthogonalForm [HasBinaryBiproducts C]
    (D : HS304SheafWitt.Duality C) (A B : D.Form) : D.Form :=
  sharedForm D ((parentForm D A).orthogonalSum (parentForm D B))

theorem orthogonalForm_isSum [HasBinaryBiproducts C]
    (D : HS304SheafWitt.Duality C) (A B : D.Form) :
    A.IsOrthogonalSum B (orthogonalForm D A B) := by
  simpa only [orthogonalForm, sharedForm_parentForm] using sharedForm_isOrthogonal D (parentForm D A) (parentForm D B)

/-- Isometries of the summands give an isometry of their actual block forms. -/
noncomputable def orthogonalIsometry [HasBinaryBiproducts C]
    (D : HS304SheafWitt.Duality C) {A A' B B' : D.Form}
    (f : A.Isometry A') (g : B.Isometry B') :
    (orthogonalForm D A B).Isometry (orthogonalForm D A' B') where
  iso := biprod.mapIso f.iso g.iso
  preserves := by
    let := D.additive
    change biprod.map f.iso.hom g.iso.hom ≫
      (((biprod.fst : A'.obj ⊞ B'.obj ⟶ A'.obj) ≫ A'.pairing.hom ≫ D.map (biprod.fst : A'.obj ⊞ B'.obj ⟶ A'.obj)) +
        ((biprod.snd : A'.obj ⊞ B'.obj ⟶ B'.obj) ≫ B'.pairing.hom ≫ D.map (biprod.snd : A'.obj ⊞ B'.obj ⟶ B'.obj))) ≫
          D.map (biprod.map f.iso.hom g.iso.hom) =
      ((biprod.fst : A.obj ⊞ B.obj ⟶ A.obj) ≫ A.pairing.hom ≫ D.map (biprod.fst : A.obj ⊞ B.obj ⟶ A.obj)) +
        ((biprod.snd : A.obj ⊞ B.obj ⟶ B.obj) ≫ B.pairing.hom ≫ D.map (biprod.snd : A.obj ⊞ B.obj ⟶ B.obj))
    simp only [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc,
      biprod.map_fst, biprod.map_snd]
    congr 1
    · simp only [Category.assoc, ← HS304SheafWitt.Duality.map_comp]
      rw [biprod.map_fst, HS304SheafWitt.Duality.map_comp]
      simpa only [Category.assoc] using
        congrArg (fun z => (biprod.fst : A.obj ⊞ B.obj ⟶ A.obj) ≫ z ≫
          D.map (biprod.fst : A.obj ⊞ B.obj ⟶ A.obj)) f.preserves
    · simp only [Category.assoc, ← HS304SheafWitt.Duality.map_comp]
      rw [biprod.map_snd, HS304SheafWitt.Duality.map_comp]
      simpa only [Category.assoc] using
        congrArg (fun z => (biprod.snd : A.obj ⊞ B.obj ⟶ B.obj) ≫ z ≫
          D.map (biprod.snd : A.obj ⊞ B.obj ⟶ B.obj)) g.preserves

/-- A double sign reversal is isometric to the original form. -/
def doubleNegativeIsometry (D : HS304SheafWitt.Duality C) (A : D.Form) :
    (negativeForm D (negativeForm D A)).Isometry A where
  iso := Iso.refl _
  preserves := by
    change (𝟙 A.obj) ≫ A.pairing.hom ≫ D.map (𝟙 A.obj) = -(-A.pairing.hom)
    simp

/-- Sign reversal commutes with the block pairing. -/
noncomputable def negativeOrthogonalIsometry [HasBinaryBiproducts C]
    (D : HS304SheafWitt.Duality C) (A B : D.Form) :
    (negativeForm D (orthogonalForm D A B)).Isometry
      (orthogonalForm D (negativeForm D A) (negativeForm D B)) where
  iso := Iso.refl _
  preserves := by
    change (𝟙 (A.obj ⊞ B.obj)) ≫
      (((biprod.fst : A.obj ⊞ B.obj ⟶ A.obj) ≫ (-A.pairing.hom) ≫ D.map (biprod.fst : A.obj ⊞ B.obj ⟶ A.obj)) +
        ((biprod.snd : A.obj ⊞ B.obj ⟶ B.obj) ≫ (-B.pairing.hom) ≫ D.map (biprod.snd : A.obj ⊞ B.obj ⟶ B.obj))) ≫
          D.map (𝟙 (A.obj ⊞ B.obj)) =
      -(((biprod.fst : A.obj ⊞ B.obj ⟶ A.obj) ≫ A.pairing.hom ≫ D.map (biprod.fst : A.obj ⊞ B.obj ⟶ A.obj)) +
        ((biprod.snd : A.obj ⊞ B.obj ⟶ B.obj) ≫ B.pairing.hom ≫ D.map (biprod.snd : A.obj ⊞ B.obj ⟶ B.obj)))
    simp [add_comm]

section Scalars

variable [CategoryTheory.Linear ℝ C] (D : HS304SheafWitt.Duality C)
  [(categoricalDuality D).IsLinear ℝ]

/-- Scalar multiplication of the actual pairing. -/
noncomputable def scaleForm (A : D.Form) (r : ℝ) (hr : r ≠ 0) : D.Form :=
  sharedForm D ((parentForm D A).scale r hr)

@[simp] theorem scaleForm_pairing_hom (A : D.Form) (r : ℝ) (hr : r ≠ 0) :
    (scaleForm D A r hr).pairing.hom = r • A.pairing.hom := by
  exact HS304CategoricalForms.Duality.Form.scale_pairing_hom _ _ _

/-- Positive real factors are removed by the square-root isometry in lib. -/
noncomputable def positiveScaleIsometry (A : D.Form) (r : ℝ) (hr : 0 < r) :
    (scaleForm D A r hr.ne').Isometry A :=
  (categoricalIsometry D _ _).symm ((categoricalForm D A).scale_positive_isometry r hr)

/-- Negative real factors are removed after reversing the sign. -/
noncomputable def negativeScaleIsometry (A : D.Form) (r : ℝ) (hr : r < 0) :
    (scaleForm D A r hr.ne).Isometry (negativeForm D A) :=
  (categoricalIsometry D _ _).symm ((categoricalForm D A).scale_negative_isometry r hr)

end Scalars

section Triangulated

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Exactness is transported with the specified shift comparison. -/
theorem categoricalExact (D : HS304SheafWitt.Duality C) (hD : D.IsExact) :
    (categoricalDuality D).Exact := parentDuality_exact D hD

/-- In particular the bridge retains the chosen third morphism and its square. -/
def categoricalLagrangian (D : HS304SheafWitt.Duality C) (A : D.Form) :
    A.Lagrangian ≃ (categoricalForm D A).Lagrangian where
  toFun := parentLagrangian D
  invFun := sharedLagrangian D
  left_inv L := by cases L; rfl
  right_inv L := by cases L; rfl

@[simp] theorem categoricalNeutral_iff (D : HS304SheafWitt.Duality C) (A : D.Form) :
    (categoricalForm D A).IsNeutral ↔ A.IsNeutral := by
  exact parent_neutral_iff D A

/-- Reuse symmetric completion without forgetting the actual self-dual triangle. -/
theorem exists_neutral_form_of_boundary (D : HS304SheafWitt.Duality C)
    (hD : D.IsExact) [CategoryTheory.Linear ℚ C]
    {L X : C} (i : L ⟶ X) (v : X ⟶ D.obj L)
    (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk i v δ ∈ distTriang C)
    (hδ : δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
      (D.dualTriangle (Triangle.mk i v δ)).mor₃) :
    ∃ A : D.Form, ∃ e : A.obj ≅ X, A.IsNeutral ∧
      e.hom ≫ v = A.pairing.hom ≫ D.map (i ≫ e.inv) := by
  let := categoricalExact D hD
  obtain ⟨A, e, hA, he⟩ :=
    (categoricalDuality D).exists_neutral_form_of_selfdual_triangle i v δ hT hδ
  exact ⟨(categoricalForm D).symm A, e,
    Nonempty.map (categoricalLagrangian D ((categoricalForm D).symm A)).symm hA, he⟩

/-- A supplied self-dual distinguished triangle is already a lagrangian
once its second arrow is the adjoint of the first for the given pairing. -/
theorem neutral_of_boundary_triangle (D : HS304SheafWitt.Duality C) (A : D.Form)
    (L : C) (i : L ⟶ A.obj) (v : A.obj ⟶ D.obj L)
    (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hv : A.pairing.hom ≫ D.map i = v)
    (hT : Triangle.mk i v δ ∈ distTriang C)
    (hδ : δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
      (D.dualTriangle (Triangle.mk i v δ)).mor₃) : A.IsNeutral := by
  refine ⟨⟨L, i, δ, ?_, ?_⟩⟩
  · change Triangle.mk i (A.pairing.hom ≫ D.map i) δ ∈ distTriang C
    simpa only [hv] using hT
  · change δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
      (D.dualTriangle (Triangle.mk i (A.pairing.hom ≫ D.map i) δ)).mor₃
    exact hδ

/-- Isometry transport is the accepted categorical lagrangian transport. -/
theorem neutral_of_isometry (D : HS304SheafWitt.Duality C) {A B : D.Form}
    (f : A.Isometry B) (hA : A.IsNeutral) : B.IsNeutral := by
  apply (categoricalNeutral_iff D B).mp
  exact (categoricalForm D A).isNeutral_of_isometry (categoricalIsometry D A B f)
    ((categoricalNeutral_iff D A).mpr hA)

omit [HasZeroObject C] [Pretriangulated C] in
/-- Negating a connecting morphism negates the third dual-triangle arrow. -/
theorem dualTriangle_mor3_neg (D : HS304SheafWitt.Duality C)
    {L X Y : C} (i : L ⟶ X) (v : X ⟶ Y) (δ : Y ⟶ L⟦(1 : ℤ)⟧) :
    (D.dualTriangle (Triangle.mk i (-v) (-δ))).mor₃ =
      -(D.dualTriangle (Triangle.mk i v δ)).mor₃ := by
  let := D.additive
  let := D.commShift
  simp only [HS304SheafWitt.Duality.dualTriangle, Functor.mapTriangle_obj,
    triangleOpEquivalence_functor, TriangleOpEquivalence.functor_obj,
    unop_op, Triangle.mk_mor₃, op_neg, Functor.map_neg,
    Preadditive.comp_neg, Preadditive.neg_comp]
  rfl

/-- Negating the form preserves its actual triangular lagrangian. -/
theorem negativeForm_neutral (D : HS304SheafWitt.Duality C) (A : D.Form)
    (hA : A.IsNeutral) : (negativeForm D A).IsNeutral := by
  obtain ⟨L⟩ := hA
  let i := L.inclusion
  let v := A.pairing.hom ≫ D.map i
  let δ := L.connecting
  have hT : Triangle.mk i v δ ∈ distTriang C := L.distinguished
  have hTneg : Triangle.mk i (-v) (-δ) ∈ distTriang C := by
    let n : D.obj L.obj ≅ D.obj L.obj :=
      ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩
    let e : Triangle.mk i (-v) (-δ) ≅ Triangle.mk i v δ :=
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) n
        (by simp) (by simp [n]) (by simp [n])
    exact Pretriangulated.isomorphic_distinguished _ hT _ e
  apply neutral_of_boundary_triangle D (negativeForm D A) L.obj i (-v) (-δ)
  · change (-A.pairing.hom) ≫ D.map i = -(A.pairing.hom ≫ D.map i)
    exact Preadditive.neg_comp _ _
  · exact hTneg
  · change (-δ) ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L.obj).hom =
      (D.dualTriangle (Triangle.mk i (-v) (-δ))).mor₃
    rw [Preadditive.neg_comp, dualTriangle_mor3_neg]
    exact congrArg Neg.neg L.selfdual

section EndpointScalars

variable [HasBinaryBiproducts C] [CategoryTheory.Linear ℝ C]
    (D : HS304SheafWitt.Duality C) [(categoricalDuality D).IsLinear ℝ]

/-- A common nonzero real boundary factor can be removed at the level of
actual neutral forms, including when its sign is negative. -/
theorem neutral_difference_of_scaled (A B : D.Form) (r : ℝ) (hr : r ≠ 0)
    (hN : (orthogonalForm D (scaleForm D A r hr)
      (scaleForm D B (-r) (neg_ne_zero.mpr hr))).IsNeutral) :
    (orthogonalForm D A (negativeForm D B)).IsNeutral := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have hN' := negativeForm_neutral D _ hN
    have hN'' := neutral_of_isometry D (negativeOrthogonalIsometry D _ _) hN'
    let fA : (negativeForm D (scaleForm D A r hr)).Isometry A :=
      (categoricalIsometry D _ _).symm
        (HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
          (HS304CategoricalForms.Duality.Form.Isometry.neg _ _
            (categoricalIsometry D _ _ (negativeScaleIsometry D A r hneg)))
          (categoricalIsometry D _ _ (doubleNegativeIsometry D A)))
    let fB : (negativeForm D (scaleForm D B (-r) (neg_ne_zero.mpr hr))).Isometry
        (negativeForm D B) :=
      (categoricalIsometry D _ _).symm
        (HS304CategoricalForms.Duality.Form.Isometry.neg _ _
          (categoricalIsometry D _ _ (positiveScaleIsometry D B (-r) (neg_pos.mpr hneg))))
    exact neutral_of_isometry D (orthogonalIsometry D fA fB) hN''
  · exact neutral_of_isometry D
      (orthogonalIsometry D (positiveScaleIsometry D A r hpos)
        (negativeScaleIsometry D B (-r) (neg_neg_of_pos hpos))) hN

/-- The scalar endpoint boundary calculation gives precisely the three
relations required by the frozen cylinder statement. -/
theorem endpoint_relations_of_scaled (A₀ A₁ : D.Form) (r : ℝ) (hr : r ≠ 0)
    (hN : (orthogonalForm D (scaleForm D A₀ r hr)
      (scaleForm D A₁ (-r) (neg_ne_zero.mpr hr))).IsNeutral) :
    ∃ B E : D.Form, A₁.IsOpposite B ∧ A₀.IsOrthogonalSum B E ∧ E.IsNeutral := by
  exact ⟨negativeForm D A₁, orthogonalForm D A₀ (negativeForm D A₁),
    opposite_negativeForm D A₁, orthogonalForm_isSum D A₀ (negativeForm D A₁),
    neutral_difference_of_scaled D A₀ A₁ r hr hN⟩

end EndpointScalars

end Triangulated

end Submission.Obl.hs304_compact_cylinder_neutral
