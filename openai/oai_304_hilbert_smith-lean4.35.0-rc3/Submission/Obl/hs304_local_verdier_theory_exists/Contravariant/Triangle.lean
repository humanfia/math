-- Adapted from this LOT tree, o168, session x0894, commit
-- b2767e626a636d1880cfb8ed13755bc429b80aaf,
-- Submission/Obl/hs304_normalized_reflexive_verdier/Contravariant/Triangle.lean.
-- Original source credits are retained below.
-- Continued from session x0625, o168, commit 9e1aa16 (native contravariant derived functors).
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.Contravariant.Homotopy

/-!
# The contravariant image of a mapping cone triangle

At the level of cochain complexes, the covariant form of the contravariant
functor sends the mapping cone triangle of `φ` to the opposite of the mapping
cocone triangle of the image of `φ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_verdier_theory_exists.Contravariant

open CategoryTheory Category Limits Opposite CochainComplex HomComplex
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D]
  (F : Cᵒᵖ ⥤ D) [F.Additive]

lemma mappingCocone_ext_to {K L M : CochainComplex D ℤ} {ψ : K ⟶ L}
    (g₁ g₂ : M ⟶ mappingCocone ψ)
    (h₁ : ∀ p, g₁.f p ≫ (mappingCocone.fst ψ).f p = g₂.f p ≫ (mappingCocone.fst ψ).f p)
    (h₂ : ∀ p, g₁.f p ≫ (mappingCocone.snd ψ).v p (p + -1) rfl =
      g₂.f p ≫ (mappingCocone.snd ψ).v p (p + -1) rfl) : g₁ = g₂ := by
  ext p
  rw [← comp_id (g₁.f p), ← comp_id (g₂.f p), ← mappingCocone.id_X ψ p (p + -1) rfl]
  simp only [Preadditive.comp_add, ← assoc, h₁, h₂]

lemma mappingCone_triangle_mor₃_f {X Y : CochainComplex C ℤ} (φ : X ⟶ Y) (p q : ℤ)
    (hpq : p + 1 = q) :
    (mappingCone.triangle φ).mor₃.f p =
      -(mappingCone.fst φ).1.v p q hpq ≫ (X.shiftFunctorObjXIso 1 p q hpq.symm).inv := by
  subst hpq
  dsimp [mappingCone.triangle]
  simp [Cochain.rightShift_v _ 1 0 (zero_add 1) p p (add_zero p) (p + 1) rfl]

lemma mappingCone_inr_f_eq {K L : CochainComplex D ℤ} (ψ : K ⟶ L) (q p : ℤ) (hqp : q + 1 = p) :
    (mappingCone.inr ψ).f q = (mappingCocone.inr ψ).1.v q p hqp ≫
      ((mappingCone ψ).shiftFunctorObjXIso (-1) p q (by omega)).hom := by
  simp [mappingCocone.inr, mappingCocone,
    Cochain.rightShift_v (Cochain.ofHom (mappingCone.inr ψ)) (-1) 1 (by omega) q p hqp q
      (by omega)]

@[simp]
lemma mappingCone_triangle_mor₂ {K L : CochainComplex D ℤ} (ψ : K ⟶ L) :
    (mappingCone.triangle ψ).mor₂ = mappingCone.inr ψ := rfl

/-- The image of the mapping cone triangle is the opposite of the mapping cocone triangle. -/
def coneTriangleIso {X Y : CochainComplex C ℤ} (φ : X ⟶ Y) :
    (complexFunctorCov F).mapTriangle.obj (mappingCone.triangle φ) ≅
      (triangleOpEquivalence (CochainComplex D ℤ)).functor.obj
        (op (mappingCocone.triangle (map F φ))) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (coneIso F φ).symm.op (by
      dsimp only [triangleOpEquivalence_functor, TriangleOpEquivalence.functor_obj]
      simp [complexFunctorCov])
      (by
      apply Quiver.Hom.unop_inj
      dsimp only [triangleOpEquivalence_functor, TriangleOpEquivalence.functor_obj]
      simp [complexFunctorCov, coneIso]) (by
      apply Quiver.Hom.unop_inj
      dsimp only [triangleOpEquivalence_functor, TriangleOpEquivalence.functor_obj]
      simp only [complexFunctorCov, Functor.mapTriangle_obj, Triangle.mk_mor₃,
        Functor.commShiftIso_comp_hom_app, triangleOpEquivalence_functor,
        TriangleOpEquivalence.functor_obj, Triangle.isoMk, Triangle.mk_obj₃, Triangle.mk_obj₁,
        Functor.op_map, Functor.comp_map, Iso.refl_hom, Functor.map_id, unop_comp, unop_id,
        id_comp, comp_id, Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op,
        Functor.op_commShiftIso_hom_app _ _ 1 (-1) (by omega),
        commShiftIso_opOp_hom_app _ 1 (-1) (by omega),
        opShiftFunctorEquivalence_counitIso_inv_app _ 1 (-1) (by omega)]
      rw [Iso.eq_comp_inv]
      apply mappingCocone_ext_to
      · intro p
        simp only [HomologicalComplex.comp_f, assoc, commShiftIso_eq, shiftNatIso_inv_app_f,
          complexFunctor_map, map_f, Quiver.Hom.unop_op, shiftFunctorOpIso, eqToIso.hom,
          eqToIso.inv, eqToHom_app, eqToHom_unop, HomologicalComplex.eqToHom_f, coneIso,
          coneHom_f_fst_f, Functor.map_id, unop_id, HomologicalComplex.id_f, id_comp,
          shiftFunctor_op_map _ 1 (-1)]
        simp only [unop_comp, Quiver.Hom.unop_op, HomologicalComplex.comp_f, eqToHom_unop,
          HomologicalComplex.eqToHom_f, CochainComplex.shiftFunctor_map_f', eqToHom_op,
          eqToHom_map, assoc, eqToHom_trans_assoc, opOp_map, Functor.map_id,
          HomologicalComplex.id_f, id_comp, mappingCocone.triangle, Triangle.mk_mor₃,
          shiftFunctorCompIsoId, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Iso.trans_inv,
          Iso.symm_inv, CochainComplex.shiftFunctorAdd'_inv_app_f',
          CochainComplex.shiftFunctorAdd'_hom_app_f', CochainComplex.shiftFunctorZero_hom_app_f,
          CochainComplex.shiftFunctorZero_inv_app_f, HomologicalComplex.XIsoOfEq]
        simp only [← F.map_comp, ← op_comp, mappingCone.inr_f_triangle_mor₃_f, op_zero,
          F.map_zero, comp_zero, mappingCone_triangle_mor₂,
          mappingCone_inr_f_eq (map F φ) (p + -1) p (by omega)]
        simp [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq]
        erw [id_comp, mappingCocone.inr_v_fst_f]
      · intro p
        simp only [HomologicalComplex.comp_f, assoc, commShiftIso_eq, shiftNatIso_inv_app_f,
          complexFunctor_map, map_f, Quiver.Hom.unop_op, shiftFunctorOpIso, eqToIso.hom,
          eqToIso.inv, eqToHom_app, eqToHom_unop, HomologicalComplex.eqToHom_f, coneIso,
          coneHom_f_snd_v, Functor.map_id, unop_id, HomologicalComplex.id_f, id_comp,
          shiftFunctor_op_map _ 1 (-1)]
        simp only [unop_comp, Quiver.Hom.unop_op, HomologicalComplex.comp_f, eqToHom_unop,
          HomologicalComplex.eqToHom_f, CochainComplex.shiftFunctor_map_f', eqToHom_op,
          eqToHom_map, assoc, eqToHom_trans_assoc, opOp_map, Functor.map_id,
          HomologicalComplex.id_f, id_comp, mappingCocone.triangle, Triangle.mk_mor₃,
          shiftFunctorCompIsoId, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Iso.trans_inv,
          Iso.symm_inv, CochainComplex.shiftFunctorAdd'_inv_app_f',
          CochainComplex.shiftFunctorAdd'_hom_app_f', CochainComplex.shiftFunctorZero_hom_app_f,
          CochainComplex.shiftFunctorZero_inv_app_f, HomologicalComplex.XIsoOfEq]
        simp only [Preadditive.comp_neg, ← F.map_comp, ← op_comp, mappingCone_triangle_mor₂,
          mappingCone_inr_f_eq (map F φ) (p + -1) p (by omega),
          mappingCone_triangle_mor₃_f φ (-p) (-(p + -1)) (by omega)]
        simp [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq,
          mappingCone.inl_v_fst_v_assoc]
        erw [id_comp, mappingCocone.inr_v_snd_v]
        rfl)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Contravariant
