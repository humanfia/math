import Submission.Lib.HS304SheafWitt
import Mathlib.CategoryTheory.Adjunction.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_cylinder_neutral.BoundaryCorrection

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasBinaryBiproducts C]
  {B : Type u₂} [Category.{v₂} B] {H : B ⥤ C} {P : C ⥤ B} {R : B ⥤ C}

/-- The source automorphism represented by one chosen endpoint component. -/
def sourceMap (a : H ⊣ P) {A : B} {M : C} (e : P.obj M ≅ A)
    (u : H.obj A ⟶ M) : A ⟶ A := a.homEquiv A M u ≫ e.hom

/-- Opposite right-adjoint traces force the two source corrections to agree. -/
theorem sourceMap_eq_of_trace (a : H ⊣ P) (b : P ⊣ R) (A : B) (M₀ M₁ : C)
    (e₀ : P.obj M₀ ≅ A) (e₁ : P.obj M₁ ≅ A) (i : H.obj A ⟶ M₀ ⊞ M₁)
    (hz : i ≫ biprod.desc (b.homEquiv M₀ A e₀.hom) (-(b.homEquiv M₁ A e₁.hom)) = 0) :
    sourceMap a e₀ (i ≫ biprod.fst) = sourceMap a e₁ (i ≫ biprod.snd) := by
  have hh : (i ≫ biprod.fst) ≫ b.homEquiv M₀ A e₀.hom =
      (i ≫ biprod.snd) ≫ b.homEquiv M₁ A e₁.hom := by
    apply sub_eq_zero.mp
    simpa only [biprod.desc_eq, Preadditive.comp_add, Preadditive.comp_neg, sub_eq_add_neg, Category.assoc] using hz
  have hp : P.map (i ≫ biprod.fst) ≫ e₀.hom = P.map (i ≫ biprod.snd) ≫ e₁.hom := by
    apply (b.homEquiv (H.obj A) A).injective
    simpa only [b.homEquiv_naturality_left] using hh
  simp only [sourceMap, Adjunction.homEquiv_apply, Category.assoc]
  rw [hp]

/-- A common source correction factors the given inclusion through the pair
of left mates of the specified endpoint isomorphisms. -/
theorem inclusion_eq_sourceMap (a : H ⊣ P) (A : B) (M₀ M₁ : C)
    (e₀ : P.obj M₀ ≅ A) (e₁ : P.obj M₁ ≅ A) (i : H.obj A ⟶ M₀ ⊞ M₁)
    (heq : sourceMap a e₀ (i ≫ biprod.fst) = sourceMap a e₁ (i ≫ biprod.snd)) :
    i = H.map (sourceMap a e₀ (i ≫ biprod.fst)) ≫
      biprod.lift ((a.homEquiv A M₀).symm e₀.inv) ((a.homEquiv A M₁).symm e₁.inv) := by
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.lift_fst]
    apply (a.homEquiv A M₀).injective
    rw [a.homEquiv_naturality_left, Equiv.apply_symm_apply]
    simp only [sourceMap, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp only [Category.assoc, biprod.lift_snd]
    apply (a.homEquiv A M₁).injective
    rw [a.homEquiv_naturality_left, Equiv.apply_symm_apply, heq]
    simp only [sourceMap, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [Preadditive C] [HasBinaryBiproducts C] in
/-- The endpoint evaluation has an invertible left mate whenever restricting
the cylinder operation to that endpoint is an equivalence. -/
theorem endpoint_left_mate_isIso (a : H ⊣ P) {Q : C ⥤ B} {F : B ⥤ C}
    (s : Q ⊣ F) [(H ⋙ Q).IsEquivalence] (A : B) (e : Q.obj (H.obj A) ≅ A) :
    IsIso (a.homEquiv A (F.obj A) (s.homEquiv (H.obj A) A e.hom)) := by
  have hc : IsIso ((a.comp s).homEquiv A A e.hom) := by
    rw [Adjunction.homEquiv_apply]
    infer_instance
  simpa only [Adjunction.comp_homEquiv, Equiv.trans_apply] using hc

omit [Preadditive C] [HasBinaryBiproducts C] in
/-- The conclusion survives the arbitrary endpoint comparison isomorphism
allowed by the actual boundary-inclusion certificate. -/
theorem endpoint_left_mate_isIso_of_compare (a : H ⊣ P) {Q : C ⥤ B} {F : B ⥤ C}
    (s : Q ⊣ F) [(H ⋙ Q).IsEquivalence] (A : B) (e : Q.obj (H.obj A) ≅ A)
    {M : C} (u : H.obj A ⟶ M) (c : M ≅ F.obj A)
    (hu : u ≫ c.hom = s.homEquiv (H.obj A) A e.hom) :
    IsIso (a.homEquiv A M u) := by
  have hc : IsIso (a.homEquiv A (F.obj A) (u ≫ c.hom)) := by
    rw [hu]
    exact endpoint_left_mate_isIso a s A e
  have hc' : IsIso (a.homEquiv A M u ≫ P.map c.hom) := by
    simpa only [a.homEquiv_naturality_right] using hc
  exact (isIso_comp_right_iff _ _).mp hc'

section Distinguished

variable [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C]

/-- Exactness of a diagonal/difference triangle forces its source coefficient
to be invertible. This uses no sheaf or duality data. -/
theorem diagonal_source_isIso (A L : C) (g : L ⟶ A)
    (δ : A ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (biprod.lift g g)
      (biprod.desc (𝟙 A) (-𝟙 A)) δ ∈ distTriang C) : IsIso g := by
  have : IsSplitEpi (biprod.desc (𝟙 A) (-𝟙 A)) :=
    IsSplitEpi.mk' ⟨biprod.inl, by simp⟩
  have hδ : δ = 0 := Triangle.mor₃_eq_zero_of_epi₂ _ hT (by
    change Epi (biprod.desc (𝟙 A) (-𝟙 A)); infer_instance)
  have : Mono (biprod.lift g g) := Triangle.mono₁ _ hT hδ
  have hg : g ≫ biprod.lift (𝟙 A) (𝟙 A) = biprod.lift g g := by ext <;> simp
  have : Mono g := mono_of_mono_fac hg
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ hT
    (biprod.lift (𝟙 A) (𝟙 A)) (by simp [biprod.desc_eq])
  have hk' : k ≫ g = 𝟙 A := by
    change biprod.lift (𝟙 A) (𝟙 A) = k ≫ biprod.lift g g at hk
    have hf := congrArg (fun f => f ≫ (biprod.fst : A ⊞ A ⟶ A)) hk
    simpa only [biprod.lift_fst, Category.assoc, Category.id_comp] using hf.symm
  have : IsSplitEpi g := IsSplitEpi.mk' ⟨k, hk'⟩
  exact isIso_of_mono_of_isSplitEpi g

omit [HasBinaryBiproducts C] in
/-- An invertible source correction changes only the indicated connecting
morphism in the distinguished boundary triangle. -/
theorem distinguished_change_source (L E R : C) (i u : L ⟶ E) (v : E ⟶ R)
    (δ : R ⟶ L⟦(1 : ℤ)⟧) (g : L ≅ L) (hi : i = g.hom ≫ u)
    (hT : Triangle.mk i v δ ∈ distTriang C) :
    Triangle.mk u v (δ ≫ (shiftFunctor C (1 : ℤ)).map g.hom) ∈ distTriang C := by
  apply Pretriangulated.isomorphic_distinguished _ hT _
  refine (Triangle.isoMk _ _ g (Iso.refl E) (Iso.refl R) ?_ ?_ ?_).symm
  · change i ≫ (𝟙 E) = g.hom ≫ u
    simpa only [Category.comp_id] using hi
  · simp
  · simp

end Distinguished

end Submission.Obl.hs304_compact_cylinder_neutral.BoundaryCorrection
