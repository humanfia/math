-- Adapted from this LOT tree, o168, session x0894, commit
-- 53c63a566d0223a1d46dc30d44fe7edb6d4e2282,
-- Submission/Obl/hs304_normalized_reflexive_verdier/Contravariant/Cone.lean.
-- Original source credits are retained below.
-- Continued from session x0625, o168, commit 9e1aa16 (native contravariant derived functors).
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.Contravariant.Transpose

/-!
# The contravariant image of a mapping cone is a mapping cocone

For `f : X ⟶ Y` and an additive `F : Cᵒᵖ ⥤ D`, the image of `mappingCone f`
is isomorphic to `mappingCocone (map F f)`, compatibly with the maps to the
image of `Y` and from the image of `X`.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Contravariant

open CategoryTheory Category Limits Opposite CochainComplex HomComplex

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D]
  (F : Cᵒᵖ ⥤ D) [F.Additive] {X Y : CochainComplex C ℤ} (f : X ⟶ Y)

/-- The transpose of the first projection of the cone, with a sign. -/
def coneFstT : Cocycle (obj F X) (obj F (mappingCone f)) 1 :=
  Cocycle.mk (-transpose (mappingCone.fst f).1) 2 (by omega) (by
    rw [δ_neg, δ_transpose, Cocycle.δ_eq_zero, transpose_zero, smul_zero, neg_zero])

/-- The comparison from the image of the cone to the cocone of the image. -/
def coneHom : obj F (mappingCone f) ⟶ mappingCocone (map F f) :=
  mappingCocone.lift (map F f) (map F (mappingCone.inr f))
    (-transpose (mappingCone.inl f)) (by
      rw [δ_neg, δ_transpose, mappingCone.δ_inl, transpose_ofHom, ← map_comp]
      simp)

/-- The comparison from the cocone of the image to the image of the cone. -/
def coneInv : mappingCocone (map F f) ⟶ obj F (mappingCone f) :=
  mappingCocone.desc (map F f) (transpose (mappingCone.snd f)) (coneFstT F f) (by
    rw [δ_transpose, mappingCone.δ_snd, transpose_neg, transpose_comp, transpose_ofHom]
    simp [coneFstT, Cochain.comp_neg])

@[reassoc (attr := simp)]
lemma coneHom_f_fst_f (p : ℤ) :
    (coneHom F f).f p ≫ (mappingCocone.fst (map F f)).f p =
      F.map ((mappingCone.inr f).f (-p)).op := by
  simp [coneHom]

@[reassoc (attr := simp)]
lemma coneHom_f_snd_v (p q : ℤ) (hpq : p + -1 = q) :
    (coneHom F f).f p ≫ (mappingCocone.snd (map F f)).v p q hpq =
      -F.map ((mappingCone.inl f).v (-q) (-p) (by omega)).op := by
  simp [coneHom]

@[reassoc (attr := simp)]
lemma inl_v_coneInv_f (p : ℤ) :
    (mappingCocone.inl (map F f)).v p p (add_zero p) ≫ (coneInv F f).f p =
      F.map ((mappingCone.snd f).v (-p) (-p) (add_zero _)).op := by
  simp [coneInv]

@[reassoc (attr := simp)]
lemma inr_v_coneInv_f (p q : ℤ) (hpq : p + 1 = q) :
    (mappingCocone.inr (map F f)).1.v p q hpq ≫ (coneInv F f).f q =
      -F.map ((mappingCone.fst f).1.v (-q) (-p) (by omega)).op := by
  simp [coneInv, coneFstT]

@[reassoc (attr := simp)]
lemma coneHom_fst :
    coneHom F f ≫ mappingCocone.fst (map F f) = map F (mappingCone.inr f) := by
  simp [coneHom]

lemma coneHom_coneInv : coneHom F f ≫ coneInv F f = 𝟙 _ := by
  ext p
  have h := mappingCocone.id_X (map F f) p (p + -1) rfl
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  rw [← comp_id ((coneHom F f).f p), ← h]
  simp only [Preadditive.add_comp, Preadditive.comp_add, assoc, coneHom_f_fst_f_assoc,
    inl_v_coneInv_f, coneHom_f_snd_v_assoc, inr_v_coneInv_f, Preadditive.neg_comp,
    Preadditive.comp_neg, neg_neg]
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, ← F.map_add, ← op_add, add_comm,
    mappingCone.id_X f (-p) (-(p + -1)) (by omega), op_id, F.map_id]

lemma coneInv_coneHom : coneInv F f ≫ coneHom F f = 𝟙 _ := by
  ext p
  have h := mappingCocone.id_X (map F f) p (p + -1) rfl
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  rw [← id_comp ((coneInv F f).f p), ← h]
  rw [← comp_id ((coneHom F f).f p), ← h]
  simp only [Preadditive.add_comp, Preadditive.comp_add, assoc, coneHom_f_fst_f_assoc,
    inl_v_coneInv_f_assoc, coneHom_f_snd_v_assoc, inr_v_coneInv_f_assoc,
    Preadditive.neg_comp, Preadditive.comp_neg]
  simp only [← F.map_comp_assoc, ← op_comp, mappingCone.inr_f_snd_v, mappingCone.inr_f_fst_v,
    mappingCone.inl_v_snd_v, mappingCone.inl_v_fst_v, op_id, op_zero, F.map_id, F.map_zero,
    id_comp, zero_comp, comp_zero, neg_zero, add_zero, zero_add, neg_neg, comp_id]

@[reassoc (attr := simp)]
lemma coneInv_map_inr : coneInv F f ≫ map F (mappingCone.inr f) = mappingCocone.fst (map F f) := by
  rw [← coneHom_fst, ← assoc, coneInv_coneHom, id_comp]

/-- The image of a mapping cone is the mapping cocone of the image. -/
def coneIso : obj F (mappingCone f) ≅ mappingCocone (map F f) where
  hom := coneHom F f
  inv := coneInv F f
  hom_inv_id := coneHom_coneInv F f
  inv_hom_id := coneInv_coneHom F f

end

end Submission.Obl.hs304_local_verdier_theory_exists.Contravariant
