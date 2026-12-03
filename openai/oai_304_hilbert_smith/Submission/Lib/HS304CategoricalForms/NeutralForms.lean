-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.TriangularForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! The diagonal is a genuine triangular lagrangian in a form plus its negative. -/

namespace Submission.Lib.HS304CategoricalForms

open scoped Submission.Lib.HS304CategoricalForms.Duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

universe v u

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasBinaryBiproducts C]
  {D : Duality C} [D.functor.Additive] [D.functor.CommShift ℤ]

/-- The change of coordinates (x,y) ↦ (x+y,x). -/
noncomputable def diagonalCoordinates (X : C) : X ⊞ X ≅ X ⊞ X where
  hom := biprod.lift (biprod.fst + biprod.snd) biprod.fst
  inv := biprod.lift biprod.snd (biprod.fst - biprod.snd)
  hom_inv_id := by
    ext <;> simp [Preadditive.comp_sub]
  inv_hom_id := by
    ext <;> simp [Preadditive.comp_add]

namespace Duality

omit [HasZeroObject C] [Pretriangulated C] [HasBinaryBiproducts C] in
theorem dualTriangle_mor₃_zero (T : Triangle C) (h : T.mor₃ = 0) :
    (D.dualTriangle T).mor₃ = 0 := by
  simp [dualTriangle, TriangleOpEquivalence.functor, Functor.mapTriangle, h]
  rfl

end Duality

namespace Duality.Form

variable (A : D.Form)

omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [D.functor.Additive] [D.functor.CommShift ℤ] in
/-- The second map in the diagonal lagrangian is the difference of the two pairings. -/
theorem diagonal_pairing :
    D.binaryPairing A.pairing.hom (-A.pairing.hom) ≫
      D.map (biprod.lift (𝟙 A.obj) (𝟙 A.obj)) =
        (biprod.fst : A.obj ⊞ A.obj ⟶ A.obj) ≫ A.pairing.hom -
          biprod.snd ≫ A.pairing.hom := by
  simp only [Duality.binaryPairing, Preadditive.add_comp, Category.assoc,
    ← D.map_comp, biprod.lift_fst, biprod.lift_snd, D.map_id, Category.comp_id,
    Preadditive.comp_neg, sub_eq_add_neg]

/-- The diagonal triangle is isomorphic to a standard split distinguished triangle. -/
noncomputable def diagonalTriangleIso :
    binaryBiproductTriangle A.obj A.obj ≅
      (A.orthogonalSum A.neg).lagrangianTriangle A.obj
        (biprod.lift (𝟙 A.obj) (𝟙 A.obj)) 0 :=
  Triangle.isoMk _ _ (Iso.refl _) (diagonalCoordinates A.obj) A.pairing (by
    change biprod.inl ≫ (diagonalCoordinates A.obj).hom = 𝟙 _ ≫ biprod.lift (𝟙 _) (𝟙 _)
    ext <;> simp [diagonalCoordinates, Preadditive.comp_add]) (by
    change biprod.snd ≫ A.pairing.hom = (diagonalCoordinates A.obj).hom ≫
      (D.binaryPairing A.pairing.hom (-A.pairing.hom) ≫ D.map (biprod.lift (𝟙 _) (𝟙 _)))
    rw [A.diagonal_pairing]
    simp only [diagonalCoordinates, Preadditive.comp_sub,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc, Preadditive.add_comp]
    abel) (by
      change (0 : A.obj ⟶ A.obj⟦(1 : ℤ)⟧) ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 A.obj) =
        A.pairing.hom ≫ (0 : D.obj A.obj ⟶ A.obj⟦(1 : ℤ)⟧)
      simp)

/-- A form plus its negative is neutral, witnessed by its diagonal. -/
noncomputable def diagonalLagrangian : (A.orthogonalSum A.neg).Lagrangian where
  obj := A.obj
  inclusion := biprod.lift (𝟙 A.obj) (𝟙 A.obj)
  connecting := 0
  distinguished := Pretriangulated.isomorphic_distinguished _
    (binaryBiproductTriangle_distinguished A.obj A.obj) _ A.diagonalTriangleIso.symm
  selfdual := by
    have hz := D.dualTriangle_mor₃_zero
      ((A.orthogonalSum A.neg).lagrangianTriangle A.obj (biprod.lift (𝟙 _) (𝟙 _)) 0) rfl
    exact (zero_comp).trans hz.symm

theorem orthogonal_negative_neutral : (A.orthogonalSum A.neg).IsNeutral :=
  ⟨A.diagonalLagrangian⟩

end Duality.Form

variable (D) [D.Exact]

/-- The universal property only requires isometry, orthogonal sum and
actual neutral-triangle relations. Sign reversal follows from the diagonal lagrangian. -/
noncomputable def liftWittClasses {G : Type*} [AddCommGroup G] (w : D.Form → G)
    (hiso : ∀ {A B : D.Form}, A.Isometry B → w A = w B)
    (hsum : ∀ A B : D.Form, w (A.orthogonalSum B) = w A + w B)
    (hneutral : ∀ A : D.Form, A.IsNeutral → w A = 0) : WittGroup D →+ G := by
  have hneg (A : D.Form) : w A.neg = -w A := by
    have h := hneutral (A.orthogonalSum A.neg) A.orthogonal_negative_neutral
    rw [hsum] at h
    exact eq_neg_of_add_eq_zero_right h
  exact liftWittGroup D (liftFormGroup D w hiso hsum hneg) (by
    intro A hA
    simpa only [liftFormGroup_formClass] using hneutral A hA)

@[simp] theorem liftWittClasses_wittClass {G : Type*} [AddCommGroup G]
    (w : D.Form → G) (hiso : ∀ {A B : D.Form}, A.Isometry B → w A = w B)
    (hsum : ∀ A B : D.Form, w (A.orthogonalSum B) = w A + w B)
    (hneutral : ∀ A : D.Form, A.IsNeutral → w A = 0) (A : D.Form) :
    liftWittClasses D w hiso hsum hneutral (wittClass D A) = w A := by
  unfold liftWittClasses
  rw [liftWittGroup_wittClass, liftFormGroup_formClass]

end Submission.Lib.HS304CategoricalForms
