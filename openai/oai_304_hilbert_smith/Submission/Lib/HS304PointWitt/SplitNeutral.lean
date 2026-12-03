-- Adapted from: here:o165
-- Point-category development by x0613 and x0723 in this LOT tree.
import Mathlib
import Submission.Lib.HS304SheafWitt.Forms

/-!
# Split forms are neutral

If the object of a nonsingular symmetric form splits as `L ⊞ M` and there are no
nonzero morphisms `L ⟶ D L` and `M ⟶ D M`, then `L` is a lagrangian: the split
triangle `L ⟶ A ⟶ D L ⟶ L⟦1⟧` with zero connecting morphism is distinguished and
self-dual. If every object splits in this way, the Witt group is trivial.
-/

set_option autoImplicit false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

theorem duality_map_add (D : Duality C) {X Y : C} (f g : X ⟶ Y) :
    D.map (f + g) = D.map f + D.map g := by
  have := D.additive
  simp [Duality.map]

theorem duality_map_sub (D : Duality C) {X Y : C} (f g : X ⟶ Y) :
    D.map (f - g) = D.map f - D.map g := by
  have := D.additive
  simp [Duality.map]

theorem duality_map_zero (D : Duality C) {X Y : C} : D.map (0 : X ⟶ Y) = 0 := by
  have := D.additive
  simp [Duality.map]

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The middle map of a split lagrangian triangle is an isomorphism on the
complementary summand. -/
theorem isIso_split_middle (D : Duality C) (A : D.Form) {L M : C} (e : A.obj ≅ L ⊞ M)
    (hL : ∀ f : L ⟶ D.obj L, f = 0) (hM : ∀ f : M ⟶ D.obj M, f = 0) :
    IsIso ((biprod.inr ≫ e.inv) ≫ A.pairing.hom ≫ D.map (biprod.inl ≫ e.inv)) := by
  set i : L ⟶ A.obj := biprod.inl ≫ e.inv
  set j : M ⟶ A.obj := biprod.inr ≫ e.inv
  set πL : A.obj ⟶ L := e.hom ≫ biprod.fst
  set πM : A.obj ⟶ M := e.hom ≫ biprod.snd
  set p := A.pairing.hom
  have hiL : i ≫ πL = 𝟙 L := by simp [i, πL]
  have hjM : j ≫ πM = 𝟙 M := by simp [j, πM]
  have hsum : πL ≫ i + πM ≫ j = 𝟙 A.obj := by
    calc πL ≫ i + πM ≫ j
        = e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
          simp only [πL, i, πM, j, Category.assoc, Preadditive.add_comp, Preadditive.comp_add]
      _ = 𝟙 A.obj := by rw [biprod.total, Category.id_comp, Iso.hom_inv_id]
  have hDsum : D.map i ≫ D.map πL + D.map j ≫ D.map πM = 𝟙 _ := by
    rw [← D.map_comp, ← D.map_comp, ← duality_map_add D, hsum, D.map_id]
  have hDiL : D.map πL ≫ D.map i = 𝟙 _ := by rw [← D.map_comp, hiL, D.map_id]
  have h0L : i ≫ p ≫ D.map i = 0 := hL _
  have h0M : j ≫ p ≫ D.map j = 0 := hM _
  refine ⟨⟨D.map πL ≫ inv p ≫ πM, ?_, ?_⟩⟩
  · -- `β ≫ γ = 𝟙`
    have h1 : D.map i ≫ D.map πL = 𝟙 _ - D.map j ≫ D.map πM := by
      rw [← hDsum]; abel
    calc (j ≫ p ≫ D.map i) ≫ D.map πL ≫ inv p ≫ πM
        = j ≫ p ≫ (D.map i ≫ D.map πL) ≫ inv p ≫ πM := by simp only [Category.assoc]
      _ = j ≫ p ≫ (𝟙 _ - D.map j ≫ D.map πM) ≫ inv p ≫ πM := by rw [h1]
      _ = j ≫ πM - (j ≫ p ≫ D.map j) ≫ D.map πM ≫ inv p ≫ πM := by
          simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
            Category.assoc, IsIso.hom_inv_id_assoc]
      _ = 𝟙 M := by rw [h0M, hjM]; simp
  · -- `γ ≫ β = 𝟙`
    have h2 : πM ≫ j = 𝟙 _ - πL ≫ i := by rw [← hsum]; abel
    calc (D.map πL ≫ inv p ≫ πM) ≫ j ≫ p ≫ D.map i
        = D.map πL ≫ inv p ≫ (πM ≫ j) ≫ p ≫ D.map i := by simp only [Category.assoc]
      _ = D.map πL ≫ inv p ≫ (𝟙 _ - πL ≫ i) ≫ p ≫ D.map i := by rw [h2]
      _ = D.map πL ≫ D.map i - (D.map πL ≫ inv p ≫ πL) ≫ (i ≫ p ≫ D.map i) := by
          simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
            Category.assoc, IsIso.inv_hom_id_assoc]
      _ = 𝟙 _ := by rw [h0L, hDiL]; simp

/-- A split form with no self-pairings on either summand is neutral. -/
theorem isNeutral_of_split (D : Duality C) (A : D.Form) {L M : C} (e : A.obj ≅ L ⊞ M)
    (hL : ∀ f : L ⟶ D.obj L, f = 0) (hM : ∀ f : M ⟶ D.obj M, f = 0) : A.IsNeutral := by
  have := D.additive
  have hβ := isIso_split_middle D A e hL hM
  set i : L ⟶ A.obj := biprod.inl ≫ e.inv
  set β : M ⟶ D.obj L := (biprod.inr ≫ e.inv) ≫ A.pairing.hom ≫ D.map i
  have key : e.inv ≫ A.pairing.hom ≫ D.map i = biprod.snd ≫ β := by
    apply biprod.hom_ext'
    · have h := hL (i ≫ A.pairing.hom ≫ D.map i)
      simp only [i, Category.assoc] at h
      simp only [biprod.inl_snd_assoc, zero_comp]
      simpa only [Category.assoc] using h
    · simp only [biprod.inr_snd_assoc, β, Category.assoc]
  refine ⟨⟨L, i, 0, ?_, ?_⟩⟩
  · refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished L M) _ ?_
    refine Triangle.isoMk _ _ (Iso.refl L) e (asIso β).symm ?_ ?_ ?_
    · dsimp [i, binaryBiproductTriangle]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · dsimp [binaryBiproductTriangle]
      rw [IsIso.comp_inv_eq, ← cancel_epi e.inv]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact key
    · dsimp [binaryBiproductTriangle]
      simp only [zero_comp, comp_zero]
  · simp only [zero_comp]
    have h0 : ((triangleOpEquivalence C).functor.obj (op (A.lagrangianTriangle L i 0))).mor₃ = 0 := by
      simp [triangleOpEquivalence, TriangleOpEquivalence.functor]
      rfl
    simp [Duality.dualTriangle, Functor.mapTriangle_obj, h0]
    rfl

/-- If every object splits with no self-pairings, the Witt group is trivial. -/
theorem wittGroup_eq_zero_of_forall_neutral [HasBinaryBiproducts C] (D : Duality C)
    (h : ∀ A : D.Form, A.IsNeutral) (x : WittGroup D) : x = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (wittRelations D) x
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  induction y using FreeAbelianGroup.induction_on with
  | zero => exact zero_mem _
  | of A => exact AddSubgroup.subset_closure (WittRelation.neutral A (h A))
  | neg A hA => exact neg_mem hA
  | add a b ha hb => exact add_mem ha hb

end Submission.Lib.HS304PointWitt
