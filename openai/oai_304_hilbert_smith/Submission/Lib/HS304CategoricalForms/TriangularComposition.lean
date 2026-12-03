-- Adapted from: here:o004 (same-obligation session x0605, commit 492b9a0).
-- Adapted from same-obligation session x0605, commit 492b9a0.
import Submission.Lib.HS304CategoricalForms.TriangularFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Exact duality functors compose with all connecting-square data intact. -/

namespace Submission.Lib.HS304CategoricalForms

open scoped Submission.Lib.HS304CategoricalForms.Duality
  Submission.Lib.HS304CategoricalForms.DualityFunctor

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]
  {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ]
  {A : Type u₃} [Category.{v₃} A] [HasShift A ℤ]
  [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject B] [Preadditive B]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [HasZeroObject A] [Preadditive A] [∀ n : ℤ, (shiftFunctor A n).Additive]
  [Pretriangulated A]

namespace DualityFunctor

variable {D : Duality C} {E : Duality B} {H : Duality A}
  [D.functor.CommShift ℤ] [E.functor.CommShift ℤ] [H.functor.CommShift ℤ]
  (F : DualityFunctor D E) (G : DualityFunctor E H)
  [F.functor.CommShift ℤ] [G.functor.CommShift ℤ]

scoped instance comp_commShift : (F.comp G).functor.CommShift ℤ :=
  Functor.CommShift.comp F.functor G.functor

section Exact

variable [F.Exact] [G.Exact]

/-- Compose the actual isomorphisms of dual triangles, including the
canonical comparison between a composite functor and successive images. -/
noncomputable def compositionDualTriangleIso (T : Triangle C) :
    (F.comp G).functor.mapTriangle.obj (D.dualTriangle T) ≅
      H.dualTriangle ((F.comp G).functor.mapTriangle.obj T) :=
  (Functor.mapTriangleCompIso F.functor G.functor).app (D.dualTriangle T) ≪≫
    G.functor.mapTriangle.mapIso (F.dualTriangleComparison T) ≪≫
    G.dualTriangleComparison (F.functor.mapTriangle.obj T) ≪≫
    H.dualTriangleFunctor.mapIso
      ((Functor.mapTriangleCompIso F.functor G.functor).app T).op

@[simp] theorem compositionDualTriangleIso_hom₁ (T : Triangle C) :
    (F.compositionDualTriangleIso G T).hom.hom₁ = ((F.comp G).compare T.obj₃).hom := by
  change 𝟙 _ ≫ G.functor.map (F.compare T.obj₃).hom ≫
      (G.compare (F.functor.obj T.obj₃)).hom ≫ H.map (𝟙 _) =
    G.functor.map (F.compare T.obj₃).hom ≫ (G.compare (F.functor.obj T.obj₃)).hom
  rw [H.map_id, Category.comp_id, Category.id_comp]

@[simp] theorem compositionDualTriangleIso_hom₃ (T : Triangle C) :
    (F.compositionDualTriangleIso G T).hom.hom₃ = ((F.comp G).compare T.obj₁).hom := by
  change 𝟙 _ ≫ G.functor.map (F.compare T.obj₁).hom ≫
      (G.compare (F.functor.obj T.obj₁)).hom ≫ H.map (𝟙 _) =
    G.functor.map (F.compare T.obj₁).hom ≫ (G.compare (F.functor.obj T.obj₁)).hom
  rw [H.map_id, Category.comp_id, Category.id_comp]

/-- Composition of exact duality functors respects the connecting map. -/
scoped instance comp_exact : (F.comp G).Exact where
  triangulated := by
    change (F.functor ⋙ G.functor).IsTriangulated
    infer_instance
  connecting T := by
    have h := (F.compositionDualTriangleIso G T).hom.comm₃
    rw [F.compositionDualTriangleIso_hom₁ G T,
      F.compositionDualTriangleIso_hom₃ G T] at h
    exact h

end Exact

section Groups

variable [HasBinaryBiproducts C] [HasBinaryBiproducts B] [HasBinaryBiproducts A]
  [D.functor.Additive] [E.functor.Additive] [H.functor.Additive]
  [F.functor.Additive] [G.functor.Additive] [D.Exact] [E.Exact] [H.Exact]
  [F.Exact] [G.Exact]

scoped instance comp_additive : (F.comp G).functor.Additive :=
  by change (F.functor ⋙ G.functor).Additive; infer_instance

/-- The induced integral Witt homomorphism of a composite is the composite
of the two induced homomorphisms. -/
theorem mapWittGroup_composition :
    (F.comp G).mapWittGroup = G.mapWittGroup.comp F.mapWittGroup := by
  apply wittGroup_hom_ext D
  intro M
  simp only [mapWittGroup_wittClass, AddMonoidHom.comp_apply]
  exact wittClass_isometry H (F.compositionFormIsometry G M)

end Groups

section Identity

variable (D : Duality C) [D.functor.CommShift ℤ]

scoped instance identity_commShift : (identity D).functor.CommShift ℤ :=
  Functor.CommShift.id C

/-- The identity triangle comparison and its dual supply the exact
comparison without any strictness convention for shifts. -/
noncomputable def identityDualTriangleIso (T : Triangle C) :
    (identity D).functor.mapTriangle.obj (D.dualTriangle T) ≅
      D.dualTriangle ((identity D).functor.mapTriangle.obj T) :=
  (Functor.mapTriangleIdIso C).app (D.dualTriangle T) ≪≫
    D.dualTriangleFunctor.mapIso ((Functor.mapTriangleIdIso C).app T).op

omit [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
@[simp] theorem identityDualTriangleIso_hom₁ (T : Triangle C) :
    (identityDualTriangleIso D T).hom.hom₁ = 𝟙 (D.obj T.obj₃) := by
  change 𝟙 _ ≫ D.map (𝟙 _) = _
  simp

omit [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
@[simp] theorem identityDualTriangleIso_hom₃ (T : Triangle C) :
    (identityDualTriangleIso D T).hom.hom₃ = 𝟙 (D.obj T.obj₁) := by
  change 𝟙 _ ≫ D.map (𝟙 _) = _
  simp

/-- The identity comparison is compatible with the whole dual triangle. -/
scoped instance identity_exact : (identity D).Exact where
  triangulated := by change (𝟭 C).IsTriangulated; infer_instance
  connecting T := by
    have h := (identityDualTriangleIso D T).hom.comm₃
    rw [identityDualTriangleIso_hom₁, identityDualTriangleIso_hom₃] at h
    exact h

variable [HasBinaryBiproducts C] [D.functor.Additive] [D.Exact]

scoped instance identity_additive : (identity D).functor.Additive :=
  by change (𝟭 C).Additive; infer_instance

theorem mapWittGroup_identity :
    (identity D).mapWittGroup = AddMonoidHom.id (WittGroup D) := by
  apply wittGroup_hom_ext D
  intro M
  rw [mapWittGroup_wittClass, AddMonoidHom.id_apply]
  exact wittClass_isometry D (identityFormIsometry D M)

end Identity
end DualityFunctor

end Submission.Lib.HS304CategoricalForms
