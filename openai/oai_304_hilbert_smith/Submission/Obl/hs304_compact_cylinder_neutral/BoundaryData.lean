import Submission.Obl.hs304_compact_cylinder_neutral.AbstractCylinder
import Submission.Obl.hs304_compact_cylinder_neutral.BoundaryCorrection
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_cylinder_neutral.BoundaryCorrection

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasBinaryBiproducts C]
  [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasBinaryBiproducts B]
  [HasShift B ℤ] [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B]
  {H : B ⥤ C} {P : C ⥤ B} {R : B ⥤ C}
  [P.CommShift ℤ] [P.IsTriangulated]

/-- A distinguished interval boundary with opposite right traces has an
invertible source correction. The assertion is formal once the projection
unit is an isomorphism. -/
theorem sourceMap_isIso_of_triangle (a : H ⊣ P)
    (hu : ∀ A : B, IsIso (a.unit.app A)) (b : P ⊣ R)
    (A : B) (M₀ M₁ : C) (e₀ : P.obj M₀ ≅ A) (e₁ : P.obj M₁ ≅ A)
    (i : H.obj A ⟶ M₀ ⊞ M₁) (δ : R.obj A ⟶ (H.obj A)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk i
      (biprod.desc (b.homEquiv M₀ A e₀.hom) (-(b.homEquiv M₁ A e₁.hom))) δ ∈ distTriang C) :
    IsIso (sourceMap a e₀ (i ≫ biprod.fst)) := by
  let : PreservesBinaryBiproducts P :=
    preservesBinaryBiproducts_of_preservesBinaryProducts P
  have : IsIso a.unit := (NatTrans.isIso_iff_isIso_app a.unit).mpr hu
  have : IsIso b.counit :=
    (Adjunction.Triple.isIso_unit_iff_isIso_counit (⟨a, b⟩ : Adjunction.Triple H P R)).mp
      inferInstance
  let v : M₀ ⊞ M₁ ⟶ R.obj A :=
    biprod.desc (b.homEquiv M₀ A e₀.hom) (-(b.homEquiv M₁ A e₁.hom))
  let g : P.obj (H.obj A) ⟶ A := P.map (i ≫ biprod.fst) ≫ e₀.hom
  let m : P.obj (M₀ ⊞ M₁) ≅ A ⊞ A :=
    P.mapBiprod M₀ M₁ ≪≫ biprod.mapIso e₀ e₁
  let q : P.obj (R.obj A) ≅ A := asIso (b.counit.app A)
  have heq : P.map (i ≫ biprod.fst) ≫ e₀.hom =
      P.map (i ≫ biprod.snd) ≫ e₁.hom := by
    have h := sourceMap_eq_of_trace a b A M₀ M₁ e₀ e₁ i
      (comp_distTriang_mor_zero₁₂ _ hT)
    simpa only [sourceMap, Adjunction.homEquiv_apply, Category.assoc,
      cancel_epi (a.unit.app A)] using h
  have h₁ : P.map i ≫ m.hom = biprod.lift g g := by
    apply biprod.hom_ext
    · change (P.map i ≫ ((P.mapBiprod M₀ M₁).hom ≫ biprod.map e₀.hom e₁.hom)) ≫
        biprod.fst = biprod.lift g g ≫ biprod.fst
      simp only [Category.assoc, biprod.map_fst, Functor.mapBiprod_hom,
        biprod.lift_fst, biprod.lift_fst_assoc, ← P.map_comp_assoc, g]
    · change (P.map i ≫ ((P.mapBiprod M₀ M₁).hom ≫ biprod.map e₀.hom e₁.hom)) ≫
        biprod.snd = biprod.lift g g ≫ biprod.snd
      simpa only [Category.assoc, biprod.map_snd, Functor.mapBiprod_hom,
        biprod.lift_snd, biprod.lift_snd_assoc, ← P.map_comp_assoc, g] using heq.symm
  have h₀ : P.map (b.homEquiv M₀ A e₀.hom) ≫ b.counit.app A = e₀.hom := by
    exact (b.homEquiv_counit M₀ A (b.homEquiv M₀ A e₀.hom)).symm.trans
      (Equiv.symm_apply_apply _ _)
  have h₁' : P.map (b.homEquiv M₁ A e₁.hom) ≫ b.counit.app A = e₁.hom := by
    exact (b.homEquiv_counit M₁ A (b.homEquiv M₁ A e₁.hom)).symm.trans
      (Equiv.symm_apply_apply _ _)
  have h₂ : P.map v ≫ q.hom = m.hom ≫ biprod.desc (𝟙 A) (-𝟙 A) := by
    apply (cancel_epi (P.mapBiprod M₀ M₁).inv).mp
    change (P.mapBiprod M₀ M₁).inv ≫ P.map v ≫ q.hom =
      (P.mapBiprod M₀ M₁).inv ≫ ((P.mapBiprod M₀ M₁).hom ≫
        biprod.map e₀.hom e₁.hom) ≫ biprod.desc (𝟙 A) (-𝟙 A)
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc]
    apply biprod.hom_ext'
    · simp only [← Category.assoc, Functor.mapBiprod_inv, biprod.inl_desc]
      simp only [Category.assoc]
      change P.map biprod.inl ≫ P.map v ≫ b.counit.app A = _
      rw [← P.map_comp_assoc]
      simp only [v, biprod.inl_desc, h₀, biprod.inl_map_assoc, biprod.inl_desc,
        Category.comp_id]
    · simp only [← Category.assoc, Functor.mapBiprod_inv, biprod.inr_desc]
      simp only [Category.assoc]
      change P.map biprod.inr ≫ P.map v ≫ b.counit.app A = _
      rw [← P.map_comp_assoc]
      simp only [v, biprod.inr_desc, Functor.map_neg, Preadditive.neg_comp,
        h₁', biprod.inr_map_assoc, biprod.inr_desc, Preadditive.comp_neg,
        Category.comp_id]
  let T := P.mapTriangle.obj (Triangle.mk i v δ)
  let δ' : A ⟶ (P.obj (H.obj A))⟦(1 : ℤ)⟧ := q.inv ≫ T.mor₃
  let T' := Triangle.mk (biprod.lift g g) (biprod.desc (𝟙 A) (-𝟙 A)) δ'
  have hd : Triangle.mk (biprod.lift g g) (biprod.desc (𝟙 A) (-𝟙 A)) δ' ∈ distTriang B := by
    refine isomorphic_distinguished _ (P.map_distinguished _ hT) _
      (Triangle.isoMk T T' (Iso.refl _) m q ?_ ?_ ?_).symm
    · change P.map i ≫ m.hom = (𝟙 _) ≫ biprod.lift g g
      simpa only [Category.id_comp] using h₁
    · exact h₂
    · change T.mor₃ ≫ (shiftFunctor B (1 : ℤ)).map (𝟙 _) = q.hom ≫ δ'
      simp [δ']
  have : IsIso g := diagonal_source_isIso A _ g δ' hd
  simpa only [sourceMap, Adjunction.homEquiv_apply, Category.assoc, g] using
    (inferInstance : IsIso (a.unit.app A ≫ g))

end Submission.Obl.hs304_compact_cylinder_neutral.BoundaryCorrection

namespace Submission.Obl.hs304_compact_cylinder_neutral.AbstractCylinder

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasBinaryBiproducts C]
  [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasBinaryBiproducts B]
  [HasShift B ℤ] [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B]

/-- An arbitrary distinguished boundary inclusion with opposite adjoint traces
can be corrected to the canonical endpoint left mates. No separate geometric
condition on the first arrow is required. -/
noncomputable def CylinderData.ofBoundary (F₀ F₁ : B ⥤ C) (P : C ⥤ B)
    [P.CommShift ℤ] [P.IsTriangulated]
    (H : B ⥤ C) (a : H ⊣ P) (hu : ∀ A : B, IsIso (a.unit.app A))
    (R : B ⥤ C) (b : P ⊣ R)
    (κ₀ : F₀ ⋙ P ≅ 𝟭 B) (κ₁ : F₁ ⋙ P ≅ 𝟭 B)
    (i : ∀ A : B, H.obj A ⟶ F₀.obj A ⊞ F₁.obj A)
    (v : ∀ A : B, F₀.obj A ⊞ F₁.obj A ⟶ R.obj A)
    (δ : ∀ A : B, R.obj A ⟶ (H.obj A)⟦(1 : ℤ)⟧)
    (hv₀ : ∀ A : B, biprod.inl ≫ v A = b.homEquiv (F₀.obj A) A (κ₀.app A).hom)
    (hv₁ : ∀ A : B, biprod.inr ≫ v A = -(b.homEquiv (F₁.obj A) A (κ₁.app A).hom))
    (hT : ∀ A : B, Triangle.mk (i A) (v A) (δ A) ∈ distTriang C) :
    CylinderData F₀ F₁ P := by
  let α (A : B) : A ⟶ A :=
    BoundaryCorrection.sourceMap a (κ₀.app A) (i A ≫ biprod.fst)
  have hv (A : B) : v A = biprod.desc (b.homEquiv (F₀.obj A) A (κ₀.app A).hom)
      (-(b.homEquiv (F₁.obj A) A (κ₁.app A).hom)) := by
    apply biprod.hom_ext'
    · simpa only [biprod.inl_desc] using hv₀ A
    · simpa only [biprod.inr_desc] using hv₁ A
  have ht (A : B) : Triangle.mk (i A)
      (biprod.desc (b.homEquiv (F₀.obj A) A (κ₀.app A).hom)
        (-(b.homEquiv (F₁.obj A) A (κ₁.app A).hom))) (δ A) ∈ distTriang C := by
    rw [← hv]
    exact hT A
  have hα (A : B) : IsIso (α A) :=
    BoundaryCorrection.sourceMap_isIso_of_triangle a hu b A (F₀.obj A) (F₁.obj A)
      (κ₀.app A) (κ₁.app A) (i A) (δ A) (ht A)
  let g (A : B) : H.obj A ≅ H.obj A := H.mapIso (asIso (α A))
  refine
    { P := H
      adjP := a
      unit_isIso := hu
      R := R
      adjR := b
      κ₀ := κ₀
      κ₁ := κ₁
      r₀ := fun A => (a.homEquiv A (F₀.obj A)).symm (κ₀.app A).inv
      r₁ := fun A => (a.homEquiv A (F₁.obj A)).symm (κ₁.app A).inv
      unit_r₀ := ?_
      unit_r₁ := ?_
      b₀ := fun A => b.homEquiv (F₀.obj A) A (κ₀.app A).hom
      b₁ := fun A => -(b.homEquiv (F₁.obj A) A (κ₁.app A).hom)
      b₀_counit := ?_
      b₁_counit := ?_
      w := fun A => δ A ≫ (shiftFunctor C (1 : ℤ)).map (g A).hom
      distinguished := ?_ }
  · intro A
    exact (a.homEquiv_unit (f := (a.homEquiv A (F₀.obj A)).symm (κ₀.app A).inv)).symm.trans
      (Equiv.apply_symm_apply _ _)
  · intro A
    exact (a.homEquiv_unit (f := (a.homEquiv A (F₁.obj A)).symm (κ₁.app A).inv)).symm.trans
      (Equiv.apply_symm_apply _ _)
  · intro A
    exact (b.homEquiv_counit (g := b.homEquiv (F₀.obj A) A (κ₀.app A).hom)).symm.trans
      (Equiv.symm_apply_apply _ _)
  · intro A
    simp only [Functor.map_neg, Preadditive.neg_comp]
    exact congrArg Neg.neg ((b.homEquiv_counit
      (g := b.homEquiv (F₁.obj A) A (κ₁.app A).hom)).symm.trans
      (Equiv.symm_apply_apply _ _))
  · intro A
    have heq := BoundaryCorrection.sourceMap_eq_of_trace a b A (F₀.obj A) (F₁.obj A)
      (κ₀.app A) (κ₁.app A) (i A) (comp_distTriang_mor_zero₁₂ _ (ht A))
    have hi := BoundaryCorrection.inclusion_eq_sourceMap a A (F₀.obj A) (F₁.obj A)
      (κ₀.app A) (κ₁.app A) (i A) heq
    exact BoundaryCorrection.distinguished_change_source _ _ _ _ _ _ _ (g A) hi (ht A)

end Submission.Obl.hs304_compact_cylinder_neutral.AbstractCylinder

namespace Submission.Obl.hs304_compact_cylinder_neutral.AbstractCylinder

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasBinaryBiproducts C]
  [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Linear ℝ C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasBinaryBiproducts B]
  [HasShift B ℤ] [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] {D : Duality B} {E : Duality C}

/-- The endpoint conclusion follows from a resolution with the prescribed
opposite traces, with no separate pairing or connecting-square hypothesis. -/
theorem endpoint_neutral_data_ofBoundary (hE : E.IsExact)
    (F₀ F₁ : ExactDualityFunctor D E) (Fp : ExactDualityFunctor E D)
    (H : B ⥤ C) (a : H ⊣ Fp.functor) (hu : ∀ A : B, IsIso (a.unit.app A))
    (R : B ⥤ C) (b : Fp.functor ⊣ R)
    (ψ₀ : (F₀.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (ψ₁ : (F₁.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (i : ∀ A : B, H.obj A ⟶ F₀.functor.obj A ⊞ F₁.functor.obj A)
    (v : ∀ A : B, F₀.functor.obj A ⊞ F₁.functor.obj A ⟶ R.obj A)
    (δ : ∀ A : B, R.obj A ⟶ (H.obj A)⟦(1 : ℤ)⟧)
    (hv₀ : ∀ A : B, biprod.inl ≫ v A =
      b.homEquiv (F₀.functor.obj A) A (ψ₀.iso.app A).hom)
    (hv₁ : ∀ A : B, biprod.inr ≫ v A =
      -(b.homEquiv (F₁.functor.obj A) A (ψ₁.iso.app A).hom))
    (hT : ∀ A : B, Triangle.mk (i A) (v A) (δ A) ∈ distTriang C)
    (A : D.Form) :
    ∃ B' E' : E.Form, (F₁.toDualityFunctor.mapForm A).IsOpposite B' ∧
      (F₀.toDualityFunctor.mapForm A).IsOrthogonalSum B' E' ∧ E'.IsNeutral := by
  letI := Fp.commShift
  letI : Fp.functor.IsTriangulated := ⟨Fp.distinguished⟩
  exact endpoint_neutral_data hE F₀ F₁ Fp
    (CylinderData.ofBoundary F₀.functor F₁.functor Fp.functor H a hu R b
      ψ₀.iso ψ₁.iso i v δ hv₀ hv₁ hT) ψ₀ ψ₁ A

end Submission.Obl.hs304_compact_cylinder_neutral.AbstractCylinder
