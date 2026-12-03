-- Adapted from: here:o004 (same-obligation session x0605, commit 92dcec4).
-- Adapted from same-obligation session x0605, commit 92dcec4.
import Submission.Lib.HS304CategoricalForms.TriangularForms
import Mathlib.CategoryTheory.Linear.LinearFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Symmetric completions of self-dual distinguished triangles

A completion of the two endpoint isomorphisms need not be symmetric.
Averaging it with its transpose preserves the two squares and makes it
symmetric. The two-out-of-three theorem then makes the average invertible.
The connecting square is retained, so the resulting form has a genuine
triangular lagrangian.
-/

namespace Submission.Lib.HS304CategoricalForms

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe v u

variable {C : Type u} [Category.{v} C]

namespace Duality

variable (D : Duality C)

/-- The transpose of a possibly singular pairing. -/
def transpose {X : C} (b : X ⟶ D.obj X) : X ⟶ D.obj X :=
  (D.eta X).hom ≫ D.map b

@[simp] theorem transpose_transpose {X : C} (b : X ⟶ D.obj X) :
    D.transpose (D.transpose b) = b := by
  unfold transpose
  rw [D.map_comp, ← Category.assoc, ← D.bidual_naturality b, Category.assoc,
    D.coherence]
  exact Category.comp_id b

section Additive

variable [Preadditive C] [D.functor.Additive]

theorem transpose_add {X : C} (b c : X ⟶ D.obj X) :
    D.transpose (b + c) = D.transpose b + D.transpose c := by
  simp only [transpose, Duality.Form.map_add, Preadditive.comp_add]

variable [CategoryTheory.Linear ℚ C]

theorem transpose_smul {X : C} (r : ℚ) (b : X ⟶ D.obj X) :
    D.transpose (r • b) = r • D.transpose b := by
  let τ : (X ⟶ D.obj X) →+ (X ⟶ D.obj X) :=
    { toFun := D.transpose
      map_zero' := by simp [transpose, map]
      map_add' := D.transpose_add }
  exact τ.toRatLinearMap.map_smul r b

/-- Symmetrization uses only rational linearity. -/
def symmetrize {X : C} (b : X ⟶ D.obj X) : X ⟶ D.obj X :=
  (1 / 2 : ℚ) • (b + D.transpose b)

theorem symmetrize_symmetric {X : C} (b : X ⟶ D.obj X) :
    D.symmetrize b = D.transpose (D.symmetrize b) := by
  simp only [symmetrize, D.transpose_smul, D.transpose_add, D.transpose_transpose]
  rw [add_comm]

omit [Preadditive C] [D.functor.Additive] [CategoryTheory.Linear ℚ C] in
/-- The transpose preserves the left square of a self-dual triangle. -/
theorem transpose_left_square {L X : C} (i : L ⟶ X) (v : X ⟶ D.obj L)
    (b : X ⟶ D.obj X) (hv : b ≫ D.map i = v) :
    i ≫ D.transpose b = (D.eta L).hom ≫ D.map v := by
  rw [transpose, ← Category.assoc, D.bidual_naturality i, Category.assoc,
    ← D.map_comp, hv]

omit [Preadditive C] [D.functor.Additive] [CategoryTheory.Linear ℚ C] in
/-- The transpose preserves the right square by the biduality coherence. -/
theorem transpose_right_square {L X : C} (i : L ⟶ X) (v : X ⟶ D.obj L)
    (b : X ⟶ D.obj X) (hi : i ≫ b = (D.eta L).hom ≫ D.map v) :
    D.transpose b ≫ D.map i = v := by
  rw [transpose, Category.assoc, ← D.map_comp, hi, D.map_comp,
    ← Category.assoc, ← D.bidual_naturality v, Category.assoc,
    D.coherence]
  exact Category.comp_id v

omit [D.functor.Additive] in
theorem symmetrize_left_square {L X : C} (i : L ⟶ X) (v : X ⟶ D.obj L)
    (b : X ⟶ D.obj X) (hi : i ≫ b = (D.eta L).hom ≫ D.map v)
    (hv : b ≫ D.map i = v) :
    i ≫ D.symmetrize b = (D.eta L).hom ≫ D.map v := by
  rw [symmetrize, Linear.comp_smul, Preadditive.comp_add, hi,
    D.transpose_left_square i v b hv, ← two_smul ℚ, smul_smul]
  norm_num

omit [D.functor.Additive] in
theorem symmetrize_right_square {L X : C} (i : L ⟶ X) (v : X ⟶ D.obj L)
    (b : X ⟶ D.obj X) (hi : i ≫ b = (D.eta L).hom ≫ D.map v)
    (hv : b ≫ D.map i = v) :
    D.symmetrize b ≫ D.map i = v := by
  rw [symmetrize, Linear.smul_comp, Preadditive.add_comp, hv,
    D.transpose_right_square i v b hi, ← two_smul ℚ, smul_smul]
  norm_num

end Additive

section Distinguished

variable [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [D.functor.Additive] [D.functor.CommShift ℤ] [D.Exact]
  [CategoryTheory.Linear ℚ C]

/-- A self-dual connecting square can be completed by a nonsingular
symmetric middle pairing. No pairing is assumed on the middle object. -/
theorem exists_symmetric_completion {L X : C} (i : L ⟶ X) (v : X ⟶ D.obj L)
    (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk i v δ ∈ distTriang C)
    (hδ : δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
      (D.dualTriangle (Triangle.mk i v δ)).mor₃) :
    ∃ b : X ≅ D.obj X, b.hom = D.transpose b.hom ∧ b.hom ≫ D.map i = v := by
  let T := Triangle.mk i v δ
  have hDT : D.dualTriangle T ∈ distTriang C := D.dualTriangle_distinguished T hT
  obtain ⟨b, hi, hv⟩ := complete_distinguished_triangle_morphism₂ T (D.dualTriangle T)
    hT hDT (D.eta L).hom (𝟙 (D.obj L)) (by
      change δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
        𝟙 (D.obj L) ≫ (D.dualTriangle T).mor₃
      simpa only [Category.id_comp] using hδ)
  change i ≫ b = (D.eta L).hom ≫ D.map v at hi
  change v ≫ 𝟙 _ = b ≫ D.map i at hv
  rw [Category.comp_id] at hv
  let φ : T ⟶ D.dualTriangle T :=
    { hom₁ := (D.eta L).hom
      hom₂ := D.symmetrize b
      hom₃ := 𝟙 (D.obj L)
      comm₁ := D.symmetrize_left_square i v b hi hv.symm
      comm₂ := by
        change v ≫ 𝟙 _ = D.symmetrize b ≫ D.map i
        rw [Category.comp_id]
        exact (D.symmetrize_right_square i v b hi hv.symm).symm
      comm₃ := by
        change δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
          𝟙 (D.obj L) ≫ (D.dualTriangle (Triangle.mk i v δ)).mor₃
        rw [Category.id_comp]
        exact hδ }
  have hb : IsIso φ.hom₂ := isIso₂_of_isIso₁₃ φ hT hDT
    (by change IsIso (D.eta L).hom; infer_instance)
    (by change IsIso (𝟙 (D.obj L)); infer_instance)
  have : IsIso (D.symmetrize b) := hb
  exact ⟨asIso (D.symmetrize b), D.symmetrize_symmetric b,
    D.symmetrize_right_square i v b hi hv.symm⟩

/-- A distinguished triangle with compatible endpoint biduality is the
lagrangian triangle of an actual nonsingular symmetric neutral form. -/
theorem exists_neutral_form_of_selfdual_triangle {L X : C}
    (i : L ⟶ X) (v : X ⟶ D.obj L) (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk i v δ ∈ distTriang C)
    (hδ : δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
      (D.dualTriangle (Triangle.mk i v δ)).mor₃) :
    ∃ A : D.Form, ∃ e : A.obj ≅ X, A.IsNeutral ∧
      e.hom ≫ v = A.pairing.hom ≫ D.map (i ≫ e.inv) := by
  obtain ⟨b, hb, hv⟩ := D.exists_symmetric_completion i v δ hT hδ
  let A : D.Form := ⟨X, b, hb⟩
  have hneutral : A.IsNeutral := by
    refine ⟨{
      obj := L
      inclusion := i
      connecting := δ
      distinguished := ?_
      selfdual := ?_ }⟩
    · change Triangle.mk i (b.hom ≫ D.map i) δ ∈ distTriang C
      simpa only [hv] using hT
    · change δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
        (D.dualTriangle (Triangle.mk i (b.hom ≫ D.map i) δ)).mor₃
      exact hδ
  refine ⟨A, Iso.refl X, hneutral, ?_⟩
  change 𝟙 X ≫ v = b.hom ≫ D.map (i ≫ 𝟙 X)
  rw [Category.id_comp, Category.comp_id]
  exact hv.symm

end Distinguished
end Duality

end Submission.Lib.HS304CategoricalForms
