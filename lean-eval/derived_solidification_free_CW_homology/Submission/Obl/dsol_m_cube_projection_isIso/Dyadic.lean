import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_m_cube_projection_isIso.DerivedAdj

/-!
# The dyadic argument in the derived category

An action `a : P ⊗ X ⟶ X` whose zeroth finite slice is `e` and which is invariant under the
dyadic split map forces `e ≫ α = 0` for every map `α` from `X` (in degree `0`) into the derived
inclusion of a complex of solid objects (this is the dyadic trick of the seed's
`RealVanishing`, run in the derived category, using `DerivedAdj` for the derived solidity).

As a consequence, a split epimorphism `f : A ⟶ B` (with section `s`) such that `𝟙 - f ≫ s`
carries such an action is sent to an isomorphism by any left adjoint of the derived inclusion.
-/

open CategoryTheory Limits MonoidalCategory LightCondensed LightCondensed.Solid
  LightCondensed.Solid.ProjectiveGeneratorProof

namespace Submission.Obl.dsol_m_cube_projection_isIso

section Abstract

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]

/-- The abstract dyadic argument in a preadditive category. -/
lemma dyadic_kill {X PX Z : 𝒞} (σ F G : PX ⟶ PX) (ι0 ι1 : X ⟶ PX) (a : PX ⟶ X) (e : X ⟶ X)
    (hFG : F ≫ σ = σ ≫ G) (h0 : ι0 ≫ σ = ι0 - ι1) (h1 : ι0 ≫ G = ι1)
    (ha0 : ι0 ≫ a = e) (haF : F ≫ a = a)
    (hσ : Function.Bijective (fun g : PX ⟶ Z => σ ≫ g)) (α : X ⟶ Z) : e ≫ α = 0 := by
  obtain ⟨β, hβ⟩ := hσ.2 (a ≫ α)
  simp only at hβ
  have hGβ : G ≫ β = β := hσ.1 (by
    simp only
    rw [← Category.assoc, ← hFG, Category.assoc, hβ, ← Category.assoc, haF])
  rw [← ha0, Category.assoc, ← hβ, ← Category.assoc, h0, Preadditive.sub_comp, ← h1,
    Category.assoc, hGβ, sub_self]

end Abstract

/-- A dyadic action on `X` with zeroth slice `e`. -/
structure DyadicAction (X : LightCondAb) (e : X ⟶ X) where
  /-- the action map -/
  action : P ⊗ X ⟶ X
  firstSlice : pBasisTensorSlice X 0 ≫ action = e
  split_action : (pSplitMap ▷ X) ≫ action = action

theorem DyadicAction.kill {X : LightCondAb} {e : X ⟶ X} (A : DyadicAction X e) (E : DSolid)
    (α : (DerivedCategory.singleFunctor LightCondAb 0).obj X ⟶ derivedInclusion.obj E) :
    (DerivedCategory.singleFunctor LightCondAb 0).map e ≫ α = 0 := by
  let S := DerivedCategory.singleFunctor LightCondAb 0
  refine dyadic_kill (S.map (oneMinusShift ▷ X)) (S.map (pSplitMap ▷ X)) (S.map (pOddMap ▷ X))
    (S.map (pBasisTensorSlice X 0)) (S.map (pBasisTensorSlice X 1)) (S.map A.action) (S.map e)
    ?_ ?_ ?_ ?_ ?_ (single_oneMinusShift_precomp_bijective X E) α
  · rw [← S.map_comp, ← S.map_comp, pSplitMap_tensor_comp_oneMinusShift_tensor]
  · rw [← S.map_comp, pBasisTensorSlice_comp_oneMinusShift, S.map_sub]
  · rw [← S.map_comp, pBasisTensorSlice_comp_pOddMap]
  · rw [← S.map_comp, A.firstSlice]
  · rw [← S.map_comp, A.split_action]

/-- A split epimorphism whose complementary idempotent carries a dyadic action is inverted by
every left adjoint of the derived inclusion. -/
theorem isIso_of_dyadicAction {A B : LightCondAb} (f : A ⟶ B) (s : B ⟶ A) (hsf : s ≫ f = 𝟙 B)
    (act : DyadicAction A (𝟙 A - f ≫ s))
    (D : DLightCondAb ⥤ DSolid) (adjD : D ⊣ derivedInclusion) :
    IsIso (D.map ((DerivedCategory.singleFunctor LightCondAb 0).map f)) := by
  let S := DerivedCategory.singleFunctor LightCondAb 0
  have hkill := act.kill (D.obj (S.obj A)) (adjD.unit.app (S.obj A))
  rw [S.map_sub, S.map_id, Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hkill
  refine ⟨D.map (S.map s), ?_, ?_⟩
  · rw [← D.map_comp, ← S.map_comp]
    apply (adjD.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    simp only [CategoryTheory.Functor.map_id]
    have := adjD.unit.naturality (S.map (f ≫ s))
    simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at this
    rw [← this]
    erw [Category.comp_id]
    exact hkill.symm
  · rw [← D.map_comp, ← S.map_comp, hsf, S.map_id, D.map_id]

end Submission.Obl.dsol_m_cube_projection_isIso
