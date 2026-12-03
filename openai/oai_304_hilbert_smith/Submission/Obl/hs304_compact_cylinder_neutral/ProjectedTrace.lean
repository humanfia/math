import Submission.Obl.hs304_compact_cylinder_neutral.DiagonalTrace
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasZeroObject B]
  [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [HasBinaryBiproducts B]

/-- Pushing a boundary triangle with a common invertible endpoint retraction
produces a unique oriented, invertible trace on its third object. -/
theorem exists_unique_projected_trace (P : C ⥤ B) [P.CommShift ℤ] [P.IsTriangulated]
    (A : B) (L M₀ M₁ R : C) (u : A ≅ P.obj L)
    (e₀ : P.obj M₀ ≅ A) (e₁ : P.obj M₁ ≅ A)
    (i : L ⟶ M₀ ⊞ M₁) (b : M₀ ⊞ M₁ ⟶ R) (δ : R ⟶ L⟦(1 : ℤ)⟧)
    (h₀ : u.hom ≫ P.map (i ≫ biprod.fst) = e₀.inv)
    (h₁ : u.hom ≫ P.map (i ≫ biprod.snd) = e₁.inv)
    (hT : Triangle.mk i b δ ∈ distTriang C) :
    ∃ τ : P.obj R ⟶ A, IsIso τ ∧ Epi (P.map b) ∧
      P.map b ≫ τ = biprod.lift (P.map biprod.fst ≫ e₀.hom)
        (P.map biprod.snd ≫ e₁.hom) ≫ biprod.desc (𝟙 A) (-𝟙 A) ∧
      ∀ τ' : P.obj R ⟶ A,
        P.map b ≫ τ' = biprod.lift (P.map biprod.fst ≫ e₀.hom)
          (P.map biprod.snd ≫ e₁.hom) ≫ biprod.desc (𝟙 A) (-𝟙 A) → τ' = τ := by
  let : PreservesBinaryBiproducts P := preservesBinaryBiproducts_of_preservesBinaryProducts P
  let m : P.obj (M₀ ⊞ M₁) ≅ A ⊞ A := P.mapBiprod M₀ M₁ ≪≫ biprod.mapIso e₀ e₁
  have hm₀ : m.hom ≫ biprod.fst = P.map biprod.fst ≫ e₀.hom := by
    change ((P.mapBiprod M₀ M₁).hom ≫ biprod.map e₀.hom e₁.hom) ≫ biprod.fst = _
    simp only [Category.assoc, biprod.map_fst, Functor.mapBiprod_hom, biprod.lift_fst_assoc]
  have hm₁ : m.hom ≫ biprod.snd = P.map biprod.snd ≫ e₁.hom := by
    change ((P.mapBiprod M₀ M₁).hom ≫ biprod.map e₀.hom e₁.hom) ≫ biprod.snd = _
    simp only [Category.assoc, biprod.map_snd, Functor.mapBiprod_hom, biprod.lift_snd_assoc]
  have hm : m.hom = biprod.lift (P.map biprod.fst ≫ e₀.hom)
      (P.map biprod.snd ≫ e₁.hom) := by
    apply biprod.hom_ext
    · simpa only [biprod.lift_fst] using hm₀
    · simpa only [biprod.lift_snd] using hm₁
  let j : A ⟶ A ⊞ A := u.hom ≫ P.map i ≫ m.hom
  have hj : j = biprod.lift (𝟙 A) (𝟙 A) := by
    apply biprod.hom_ext
    · change (u.hom ≫ P.map i ≫ m.hom) ≫ biprod.fst = _
      simp only [Category.assoc, hm₀, ← P.map_comp_assoc, biprod.lift_fst]
      rw [← Category.assoc, h₀, Iso.inv_hom_id]
    · change (u.hom ≫ P.map i ≫ m.hom) ≫ biprod.snd = _
      simp only [Category.assoc, hm₁, ← P.map_comp_assoc, biprod.lift_snd]
      rw [← Category.assoc, h₁, Iso.inv_hom_id]
  let T := P.mapTriangle.obj (Triangle.mk i b δ)
  let b' := m.inv ≫ P.map b
  let δ' := T.mor₃ ≫ (shiftFunctor B (1 : ℤ)).map u.inv
  let T' := Triangle.mk j b' δ'
  have hT' : T' ∈ distTriang B := by
    refine isomorphic_distinguished T (P.map_distinguished _ hT) T' ?_
    refine (Triangle.isoMk T T' u.symm m (Iso.refl _) ?_ ?_ ?_).symm
    · change P.map i ≫ m.hom = u.inv ≫ j
      simp only [j, Iso.inv_hom_id_assoc]
    · change P.map b ≫ (𝟙 _) = m.hom ≫ b'
      simp [b']
    · change T.mor₃ ≫ (shiftFunctor B (1 : ℤ)).map u.inv = (𝟙 _) ≫ δ'
      simp [δ']
  have hd : Triangle.mk (biprod.lift (𝟙 A) (𝟙 A)) b' δ' ∈ distTriang B := by
    simpa only [T', hj] using hT'
  obtain ⟨τ, hτ, hEq, hUnique⟩ := exists_unique_diagonal_trace A (P.obj R) b' δ' hd
  have hEq' : P.map b ≫ τ = m.hom ≫ biprod.desc (𝟙 A) (-𝟙 A) := by
    have hh := congrArg (fun f => m.hom ≫ f) hEq
    simpa only [b', Category.assoc, Iso.hom_inv_id_assoc] using hh
  have : IsSplitEpi (biprod.desc (𝟙 A) (-𝟙 A)) := IsSplitEpi.mk' ⟨biprod.inl, by simp⟩
  have hepi : Epi (P.map b) := by
    have hh : Epi (P.map b ≫ τ) := by rw [hEq']; infer_instance
    exact (epi_comp_iff_of_isIso (P.map b) τ).mp hh
  refine ⟨τ, hτ, hepi, ?_, ?_⟩
  · simpa only [hm] using hEq'
  · intro τ' hτ'
    apply hUnique τ'
    change (m.inv ≫ P.map b) ≫ τ' = _
    rw [Category.assoc, hτ', ← hm, Iso.inv_hom_id_assoc]

end Submission.Obl.hs304_compact_cylinder_neutral
