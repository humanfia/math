-- Adapted from: here:o028
import Submission.Lib.HS304SignatureAlgebra.WittTranslate
import Submission.Lib.HS304SignatureAlgebra.ShiftData
import Mathlib.CategoryTheory.Triangulated.Opposite.OpOp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Submission.Lib.HS304SignatureAlgebra
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- The explicit isomorphism used in Mathlib's proof that opOp is triangulated,
Mathlib/CategoryTheory/Triangulated/Opposite/OpOp.lean, exposed as data. -/
noncomputable def doubleOppositeTriangleIso (T : Triangle C) :
    (opOp C).mapTriangle.obj T ≅ (triangleOpEquivalence Cᵒᵖ).functor.obj
      (op ((triangleOpEquivalence C).functor.obj (op T))) := by
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
    (Quiver.Hom.unop_inj ?_)
  have hh := (shiftFunctorCompIsoId C (-1) 1 (neg_add_cancel 1)).inv.naturality T.mor₃
  dsimp at hh ⊢
  simp only [shiftFunctor_op_map _ 1 (-1), Functor.op_obj,
    unop_id, shiftFunctor_op_map _ (-1) 1,
    commShiftIso_opOp_hom_app _ 1 (-1),
    opShiftFunctorEquivalence_counitIso_inv_app _ 1 (-1) (add_neg_cancel 1),
    unop_comp, Quiver.Hom.unop_op, Category.assoc, ← op_comp, Iso.inv_hom_id_app_assoc,
    shiftFunctorCompIsoId_op_hom_app, Iso.unop_hom_inv_id_app_assoc, ← Functor.map_comp]
  simp [Functor.map_comp, shift_shiftFunctorCompIsoId_hom_app, ← reassoc_of% hh]

/-- Canonical ordinary double duality and double dual triangles have the same shift data. -/
noncomputable def doubleDualTriangleIso (D : Duality C) (T : Triangle C) :
    letI := D.commShift
    letI := rightOpShiftData D.functor
    (D.functor.rightOp ⋙ D.functor).mapTriangle.obj T ≅ D.dualTriangle (D.dualTriangle T) := by
  letI := D.commShift
  letI := D.additive
  letI := oppositeCommShift D.functor
  letI := rightOpShiftData D.functor
  let R := D.functor
  let S := (triangleOpEquivalence C).functor.obj (op T)
  exact (Functor.mapTriangleCompIso R.rightOp R).app T ≪≫
    R.mapTriangle.mapIso ((Functor.mapTriangleCompIso (opOp C) R.op).app T) ≪≫
    R.mapTriangle.mapIso (R.op.mapTriangle.mapIso (doubleOppositeTriangleIso T)) ≪≫
    R.mapTriangle.mapIso (R.mapTriangleOpCompTriangleOpEquivalenceFunctorApp S).symm

/-- Shift compatibility of the actual bidual is exactly the required third square. -/
theorem duality_exact_square_of_commShift (D : Duality C)
    (hη : letI := D.commShift
      letI := rightOpShiftData D.functor
      NatTrans.CommShift D.bidual.hom ℤ) (T : Triangle C) :
    T.mor₃ ≫ (CategoryTheory.shiftFunctor C (1 : ℤ)).map (D.eta T.obj₁).hom =
      (D.eta T.obj₃).hom ≫ (D.dualTriangle (D.dualTriangle T)).mor₃ := by
  letI := D.commShift
  letI := D.additive
  letI := rightOpShiftData D.functor
  letI := hη
  let e : T ≅ D.dualTriangle (D.dualTriangle T) :=
    (Functor.mapTriangleIdIso C).symm.app T ≪≫
      (Functor.mapTriangleIso D.bidual).app T ≪≫ doubleDualTriangleIso D T
  have h₁ : e.hom.hom₁ = (D.eta T.obj₁).hom := by
    simp [e, doubleDualTriangleIso, doubleOppositeTriangleIso,
      Functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp]
  have h₃ : e.hom.hom₃ = (D.eta T.obj₃).hom := by
    simp [e, doubleDualTriangleIso, doubleOppositeTriangleIso,
      Functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp]
  simpa only [h₁, h₃] using e.hom.comm₃

end Submission.Lib.HS304SignatureAlgebra
