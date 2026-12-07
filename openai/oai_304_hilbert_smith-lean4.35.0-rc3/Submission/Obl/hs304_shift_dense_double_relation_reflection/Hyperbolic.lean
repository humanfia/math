-- Adapted from this LOT tree o173, session x0640, commit aaf24aa40f16,
-- Submission/Obl/hs304_semialgebraic_sphere_comparison/DenseDoubling/Hyperbolic.lean.
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Lagrangian

/-!
# Hyperbolic forms and rearrangements of orthogonal sums

The hyperbolic form `H(Z)` on `Z ⊞ D Z`, with pairing `(z, φ) ↦ (φ, η z)`,
its two lagrangians, its functoriality in isomorphisms of `Z` and its
isometry with its own negative; and the interchange isometry
`(A ⊥ B) ⊥ (E ⊥ G) ≅ (A ⊥ E) ⊥ (B ⊥ G)`.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_shift_dense_double_relation_reflection

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C] {D : Duality C}

/-! ### The hyperbolic form -/

/-- The hyperbolic pairing on `Z ⊞ D Z`. -/
def hypPairing (Z : C) : Z ⊞ D.obj Z ⟶ D.obj (Z ⊞ D.obj Z) :=
  biprod.snd ≫ D.map biprod.fst + biprod.fst ≫ (D.eta Z).hom ≫ D.map biprod.snd

@[reassoc]
theorem inl_hypPairing (Z : C) :
    biprod.inl ≫ hypPairing (D := D) Z = (D.eta Z).hom ≫ D.map biprod.snd := by
  simp [hypPairing, Preadditive.comp_add]

@[reassoc]
theorem inr_hypPairing (Z : C) :
    biprod.inr ≫ hypPairing (D := D) Z = D.map biprod.fst := by
  simp [hypPairing, Preadditive.comp_add]

@[reassoc]
theorem hypPairing_map_inl (Z : C) :
    hypPairing (D := D) Z ≫ D.map biprod.inl = biprod.snd := by
  simp only [hypPairing, Preadditive.add_comp, Category.assoc, ← Duality.map_comp,
    biprod.inl_fst, biprod.inl_snd, Duality.map_id, Dual.map_zero', Limits.comp_zero,
    Category.comp_id, add_zero]

@[reassoc]
theorem hypPairing_map_inr (Z : C) :
    hypPairing (D := D) Z ≫ D.map biprod.inr = biprod.fst ≫ (D.eta Z).hom := by
  simp only [hypPairing, Preadditive.add_comp, Category.assoc, ← Duality.map_comp,
    biprod.inr_fst, biprod.inr_snd, Duality.map_id, Dual.map_zero', Limits.comp_zero,
    Category.comp_id, zero_add]

/-- The inverse of the hyperbolic pairing. -/
def hypInverse (Z : C) : D.obj (Z ⊞ D.obj Z) ⟶ Z ⊞ D.obj Z :=
  D.map biprod.inr ≫ (D.eta Z).inv ≫ biprod.inl + D.map biprod.inl ≫ biprod.inr

/-- The hyperbolic pairing is an isomorphism. -/
def hypIso (Z : C) : Z ⊞ D.obj Z ≅ D.obj (Z ⊞ D.obj Z) where
  hom := hypPairing Z
  inv := hypInverse Z
  hom_inv_id := by
    rw [hypInverse, Preadditive.comp_add, reassoc_of% (hypPairing_map_inr (D := D) Z),
      reassoc_of% (hypPairing_map_inl (D := D) Z), Iso.hom_inv_id_assoc, biprod.total]
  inv_hom_id := by
    simp only [hypInverse, Preadditive.add_comp, Category.assoc, inl_hypPairing,
      inr_hypPairing, Iso.inv_hom_id_assoc]
    rw [← Duality.map_comp, ← Duality.map_comp, ← Dual.map_add', add_comm, biprod.total,
      Duality.map_id]

theorem hypPairing_symmetric (Z : C) :
    hypPairing (D := D) Z = (D.eta (Z ⊞ D.obj Z)).hom ≫ D.map (hypPairing Z) := by
  apply dual_biprod_hom_ext
  · rw [hypPairing_map_inl, Category.assoc, ← Duality.map_comp, inl_hypPairing,
      Duality.map_comp, ← Category.assoc, ← Dual.bidual_naturality, Category.assoc,
      Dual.eta_dual, Category.comp_id]
  · rw [hypPairing_map_inr, Category.assoc, ← Duality.map_comp, inr_hypPairing,
      ← Dual.bidual_naturality]

namespace Form

/-- The hyperbolic form on `Z ⊞ D Z`. -/
def hyperbolic (D : Duality C) (Z : C) : D.Form where
  obj := Z ⊞ D.obj Z
  pairing := hypIso Z
  symmetric := hypPairing_symmetric Z

theorem hyperbolic_pairing (Z : C) : (hyperbolic D Z).pairing.hom = hypPairing Z := rfl

/-- Hyperbolic forms are functorial in isomorphisms. -/
def hypIsometry {Z Z' : C} (φ : Z ≅ Z') : (hyperbolic D Z).Isometry (hyperbolic D Z') where
  iso := biprod.mapIso φ (Dual.mapIso D φ.symm)
  preserves := by
    change biprod.map φ.hom (D.map φ.inv) ≫ hypPairing Z' ≫
      D.map (biprod.map φ.hom (D.map φ.inv)) = hypPairing Z
    apply dual_biprod_hom_ext
    · rw [Category.assoc, Category.assoc, ← Duality.map_comp, biprod.inl_map, Duality.map_comp,
        reassoc_of% (hypPairing_map_inl (D := D) Z'), biprod.map_snd_assoc, ← Duality.map_comp,
        φ.hom_inv_id, Duality.map_id, Category.comp_id, hypPairing_map_inl]
    · rw [Category.assoc, Category.assoc, ← Duality.map_comp, biprod.inr_map, Duality.map_comp,
        reassoc_of% (hypPairing_map_inr (D := D) Z'), biprod.map_fst_assoc,
        ← Dual.bidual_naturality, φ.hom_inv_id_assoc, hypPairing_map_inr]

/-- The automorphism `-1` of an object. -/
def negIso (X : C) : X ≅ X where
  hom := -𝟙 X
  inv := -𝟙 X
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- A hyperbolic form is isometric to its negative. -/
def hypNegIsometry (Z : C) : (neg (hyperbolic D Z)).Isometry (hyperbolic D Z) where
  iso := biprod.mapIso (Iso.refl Z) (negIso (D.obj Z))
  preserves := by
    change biprod.map (𝟙 Z) (-𝟙 (D.obj Z)) ≫ hypPairing Z ≫
      D.map (biprod.map (𝟙 Z) (-𝟙 (D.obj Z))) = -hypPairing Z
    apply dual_biprod_hom_ext
    · simp only [Category.assoc, ← Duality.map_comp, biprod.inl_map, Category.id_comp,
        hypPairing_map_inl, biprod.map_snd, Preadditive.neg_comp, Preadditive.comp_neg,
        Category.comp_id]
    · simp only [Category.assoc, ← Duality.map_comp, biprod.inr_map, Preadditive.neg_comp,
        Category.id_comp, Dual.map_neg', Preadditive.comp_neg, hypPairing_map_inr,
        biprod.map_fst_assoc]


/-- Negation distributes over orthogonal sums. -/
def negOrthSumIsometry (A B : D.Form) :
    (neg (orthSum A B)).Isometry (orthSum (neg A) (neg B)) where
  iso := Iso.refl _
  preserves := by
    change 𝟙 _ ≫ blockPairing (-A.pairing.hom) (-B.pairing.hom) ≫ D.map (𝟙 _) =
      -blockPairing A.pairing.hom B.pairing.hom
    rw [Duality.map_id, Category.id_comp, Category.comp_id, blockPairing, blockPairing,
      Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_neg,
      neg_add]

/-- The interchange of the middle summands of a fourfold biproduct. -/
def interchangeIso (X₁ X₂ X₃ X₄ : C) : (X₁ ⊞ X₂) ⊞ (X₃ ⊞ X₄) ≅ (X₁ ⊞ X₃) ⊞ (X₂ ⊞ X₄) where
  hom := biprod.desc (biprod.desc (biprod.inl ≫ biprod.inl) (biprod.inl ≫ biprod.inr))
    (biprod.desc (biprod.inr ≫ biprod.inl) (biprod.inr ≫ biprod.inr))
  inv := biprod.desc (biprod.desc (biprod.inl ≫ biprod.inl) (biprod.inl ≫ biprod.inr))
    (biprod.desc (biprod.inr ≫ biprod.inl) (biprod.inr ≫ biprod.inr))
  hom_inv_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp

/-- The interchange of the middle summands is an isometry of orthogonal sums. -/
def interchangeIsometry (A B E G : D.Form) :
    (orthSum (orthSum A B) (orthSum E G)).Isometry (orthSum (orthSum A E) (orthSum B G)) where
  iso := interchangeIso A.obj B.obj E.obj G.obj
  preserves := by
    change (interchangeIso A.obj B.obj E.obj G.obj).hom ≫
      blockPairing (blockPairing A.pairing.hom E.pairing.hom)
        (blockPairing B.pairing.hom G.pairing.hom) ≫
      D.map (interchangeIso A.obj B.obj E.obj G.obj).hom =
      blockPairing (blockPairing A.pairing.hom B.pairing.hom)
        (blockPairing E.pairing.hom G.pairing.hom)
    apply biprod.hom_ext' <;> apply biprod.hom_ext' <;>
      apply dual_biprod_hom_ext <;> apply dual_biprod_hom_ext <;>
      simp only [interchangeIso, Category.assoc, ← Duality.map_comp, ← Duality.map_comp_assoc,
        biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
        biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
        biprod.inl_desc, biprod.inr_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
        Limits.zero_comp, Limits.comp_zero, Category.comp_id, Category.id_comp,
        inl_blockPairing_assoc, inr_blockPairing_assoc, inl_blockPairing, inr_blockPairing,
        blockPairing_map_inl, blockPairing_map_inr, blockPairing_map_inl_assoc,
        blockPairing_map_inr_assoc, Duality.map_id, Dual.map_zero']


/-! ### The two lagrangians of a hyperbolic form -/

section HypLagrangians

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The first lagrangian `Z` of the hyperbolic form on `Z ⊞ D Z`. -/
def hypLagrangianFst (Z : C) : (hyperbolic D Z).Lagrangian where
  obj := Z
  inclusion := biprod.inl
  connecting := 0
  distinguished := by
    refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished Z (D.obj Z)) _ ?_
    refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
    · change biprod.inl ≫ 𝟙 _ = 𝟙 _ ≫ biprod.inl
      simp
    · change (hypPairing Z ≫ D.map biprod.inl) ≫ 𝟙 _ = 𝟙 _ ≫ biprod.snd
      rw [hypPairing_map_inl, Category.comp_id, Category.id_comp]
    · change (0 : D.obj Z ⟶ Z⟦(1 : ℤ)⟧) ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 Z) = 𝟙 _ ≫ 0
      simp
  selfdual := by
    have h := dualTriangle_mor₃_eq_zero D
      ((hyperbolic D Z).lagrangianTriangle Z biprod.inl 0) rfl
    rw [Limits.zero_comp]
    exact h.symm

/-- The swap of the two summands of a biproduct. -/
def swapIso (X Y : C) : X ⊞ Y ≅ Y ⊞ X where
  hom := biprod.desc biprod.inr biprod.inl
  inv := biprod.desc biprod.inr biprod.inl
  hom_inv_id := by apply biprod.hom_ext' <;> simp
  inv_hom_id := by apply biprod.hom_ext' <;> simp

/-- The second lagrangian `D Z` of the hyperbolic form on `Z ⊞ D Z`. -/
def hypLagrangianSnd (Z : C) : (hyperbolic D Z).Lagrangian where
  obj := D.obj Z
  inclusion := biprod.inr
  connecting := 0
  distinguished := by
    refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished (D.obj Z) Z) _ ?_
    refine Triangle.isoMk _ _ (Iso.refl _) (swapIso Z (D.obj Z)) (D.eta Z).symm ?_ ?_ ?_
    · change biprod.inr ≫ biprod.desc biprod.inr biprod.inl = 𝟙 _ ≫ biprod.inl
      simp
    · change (hypPairing Z ≫ D.map biprod.inr) ≫ (D.eta Z).inv =
        biprod.desc biprod.inr biprod.inl ≫ biprod.snd
      rw [hypPairing_map_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      apply biprod.hom_ext' <;> simp
    · change (0 : D.obj (D.obj Z) ⟶ (D.obj Z)⟦(1 : ℤ)⟧) ≫
        (shiftFunctor C (1 : ℤ)).map (𝟙 (D.obj Z)) = (D.eta Z).inv ≫ 0
      simp
  selfdual := by
    have h := dualTriangle_mor₃_eq_zero D
      ((hyperbolic D Z).lagrangianTriangle (D.obj Z) biprod.inr 0) rfl
    rw [Limits.zero_comp]
    exact h.symm

end HypLagrangians

end Form

end
end Submission.Obl.hs304_shift_dense_double_relation_reflection
