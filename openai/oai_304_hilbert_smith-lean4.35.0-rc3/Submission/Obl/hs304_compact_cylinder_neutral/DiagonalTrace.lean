import Submission.Lib.HS304CategoricalForms.NeutralForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]

/-- The diagonal/difference split triangle, without a form or duality. -/
theorem diagonal_difference_distinguished (A : C) :
    Triangle.mk (biprod.lift (𝟙 A) (𝟙 A)) (biprod.desc (𝟙 A) (-𝟙 A))
      (0 : A ⟶ A⟦(1 : ℤ)⟧) ∈ distTriang C := by
  let m := Submission.Lib.HS304CategoricalForms.diagonalCoordinates A
  refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished A A) _ ?_
  refine (Triangle.isoMk _ _ (Iso.refl A) m (Iso.refl A) ?_ ?_ ?_).symm
  · change biprod.inl ≫ m.hom = (𝟙 A) ≫ biprod.lift (𝟙 A) (𝟙 A)
    apply biprod.hom_ext <;> simp [m, Submission.Lib.HS304CategoricalForms.diagonalCoordinates]
  · change biprod.snd ≫ (𝟙 A) = m.hom ≫ biprod.desc (𝟙 A) (-𝟙 A)
    apply biprod.hom_ext' <;> simp [m,
      Submission.Lib.HS304CategoricalForms.diagonalCoordinates, biprod.desc_eq]
  · simp

/-- The third object of a distinguished diagonal triangle has a unique
oriented trace to the coefficient object, and that trace is invertible. -/
theorem exists_unique_diagonal_trace (A R : C) (b : A ⊞ A ⟶ R)
    (δ : R ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (biprod.lift (𝟙 A) (𝟙 A)) b δ ∈ distTriang C) :
    ∃ τ : R ⟶ A, IsIso τ ∧ b ≫ τ = biprod.desc (𝟙 A) (-𝟙 A) ∧
      ∀ τ' : R ⟶ A, b ≫ τ' = biprod.desc (𝟙 A) (-𝟙 A) → τ' = τ := by
  let T := Triangle.mk (biprod.lift (𝟙 A) (𝟙 A)) b δ
  let T' := Triangle.mk (biprod.lift (𝟙 A) (𝟙 A))
    (biprod.desc (𝟙 A) (-𝟙 A)) (0 : A ⟶ A⟦(1 : ℤ)⟧)
  have hT' : T' ∈ distTriang C := diagonal_difference_distinguished A
  obtain ⟨τ, hτ₂, hτ₃⟩ := complete_distinguished_triangle_morphism T T' hT hT'
    (𝟙 A) (𝟙 (A ⊞ A)) (by simp [T, T'])
  let φ : T ⟶ T' :=
    { hom₁ := 𝟙 A
      hom₂ := 𝟙 (A ⊞ A)
      hom₃ := τ
      comm₁ := by simp [T, T']
      comm₂ := hτ₂
      comm₃ := hτ₃ }
  have hτ : IsIso τ := isIso₃_of_isIso₁₂ φ hT hT'
    (by change IsIso (𝟙 A); exact IsIso.id A)
    (by change IsIso (𝟙 (A ⊞ A)); exact IsIso.id (A ⊞ A))
  have hEq : b ≫ τ = biprod.desc (𝟙 A) (-𝟙 A) := by
    change b ≫ τ = (𝟙 (A ⊞ A)) ≫ biprod.desc (𝟙 A) (-𝟙 A) at hτ₂
    exact hτ₂.trans (Category.id_comp _)
  have hi : Mono (biprod.lift (𝟙 A) (𝟙 A)) :=
    mono_of_mono_fac (biprod.lift_fst (𝟙 A) (𝟙 A))
  have hz : δ = 0 := Triangle.mor₃_eq_zero_of_mono₁ _ hT hi
  have hb : Epi b := Triangle.epi₂ _ hT hz
  refine ⟨τ, hτ, hEq, fun τ' h => ?_⟩
  exact (cancel_epi b).mp (h.trans hEq.symm)

end Submission.Obl.hs304_compact_cylinder_neutral
