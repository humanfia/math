-- Adapted from this LOT tree, o168, session x0894, commit
-- b2767e626a636d1880cfb8ed13755bc429b80aaf,
-- Submission/Obl/hs304_normalized_reflexive_verdier/Contravariant/Triangulated.lean.
-- Original source credits are retained below.
-- Continued from session x0625, o168, commit 9e1aa16 (native contravariant derived functors).
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.Contravariant.Triangle

/-!
# The contravariant functor on homotopy categories is triangulated

In covariant form, `homotopyFunctorCov F : HomotopyCategory C (up ℤ) ⥤ (HomotopyCategory D (up ℤ))ᵒᵖ`
sends distinguished triangles to distinguished triangles, for the opposite
pretriangulated structure on the target: the image of a mapping cone triangle
is the opposite of a mapping cocone triangle.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_verdier_theory_exists.Contravariant

open CategoryTheory Category Limits Opposite CochainComplex HomComplex
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite

noncomputable section

section OpTriangle

variable {A B : Type*} [Category* A] [Category* B] [HasShift A ℤ] [HasShift B ℤ]
  (G : A ⥤ B) [G.CommShift ℤ]

-- Adapted from Mathlib `Functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp`
-- (Mathlib/CategoryTheory/Triangulated/Opposite/Functor.lean), which is stated there
-- for pretriangulated categories; only the shifts are used.
/-- `G.op.mapTriangle` and `G.mapTriangle` correspond under `triangleOpEquivalence`. -/
def mapTriangleOpIso (T : Triangle A) :
    (triangleOpEquivalence B).functor.obj (op (G.mapTriangle.obj T)) ≅
      G.op.mapTriangle.obj ((triangleOpEquivalence A).functor.obj (op T)) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
    (by simp [Functor.shift_map_op, Functor.map_opShiftFunctorEquivalence_counitIso_inv_app_unop])

end OpTriangle

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
  (F : Cᵒᵖ ⥤ D) [F.Additive]

lemma mappingCocone_triangleh_distinguished {K L : CochainComplex D ℤ} (ψ : K ⟶ L) :
    (HomotopyCategory.quotient D (.up ℤ)).mapTriangle.obj (mappingCocone.triangle ψ) ∈
      distTriang (HomotopyCategory D (.up ℤ)) := by
  rw [Pretriangulated.rotate_distinguished_triangle]
  refine Pretriangulated.isomorphic_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished ψ) _ ?_
  exact (HomotopyCategory.quotient D (.up ℤ)).mapTriangleRotateIso.app _ ≪≫
    (HomotopyCategory.quotient D (.up ℤ)).mapTriangle.mapIso (mappingCocone.rotateTriangleIso ψ)

omit [HasZeroObject C] in
lemma homotopyFunctorCov_map_triangleh {X Y : CochainComplex C ℤ} (φ : X ⟶ Y) :
    (homotopyFunctorCov F).mapTriangle.obj (mappingCone.triangleh φ) ∈
      distTriang (HomotopyCategory D (.up ℤ))ᵒᵖ := by
  let Q := HomotopyCategory.quotient D (.up ℤ)
  let e₁ : (homotopyFunctorCov F).mapTriangle.obj (mappingCone.triangleh φ) ≅
      (complexToHomotopyOp F).mapTriangle.obj (mappingCone.triangle φ) :=
    ((Functor.mapTriangleCompIso (HomotopyCategory.quotient C (.up ℤ))
      (homotopyFunctorCov F)).app _).symm ≪≫
      (Functor.mapTriangleIso (CategoryTheory.Quotient.lift.isLift _ _ _)).app _
  let e₂ : (complexToHomotopyOp F).mapTriangle.obj (mappingCone.triangle φ) ≅
      Q.op.mapTriangle.obj ((triangleOpEquivalence (CochainComplex D ℤ)).functor.obj
        (op (mappingCocone.triangle (map F φ)))) :=
    (Functor.mapTriangleCompIso (complexFunctorCov F) Q.op).app _ ≪≫
      Q.op.mapTriangle.mapIso (coneTriangleIso F φ)
  refine Pretriangulated.isomorphic_distinguished _ (op_distinguished _
    (mappingCocone_triangleh_distinguished (map F φ))) _
    (e₁ ≪≫ e₂ ≪≫ (mapTriangleOpIso Q _).symm)

scoped instance homotopyFunctorCov_isTriangulated : (homotopyFunctorCov F).IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨X, Y, φ, ⟨e⟩⟩ := hT
    exact Pretriangulated.isomorphic_distinguished _ (homotopyFunctorCov_map_triangleh F φ) _
      ((homotopyFunctorCov F).mapTriangle.mapIso e)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Contravariant
