import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.CompatibleFamilyProducts

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- Split off the first coordinate over an arbitrary lower-coordinate subset. -/
def tailCylinderHomeomorph {X : Type} [TopologicalSpace X] {n : ℕ}
    (C : Set (Fin n → ℝ)) :
    {z : X × (Fin (n + 1) → ℝ) // Fin.tail z.2 ∈ C} ≃ₜ ((X × C) × ℝ) where
  toFun z := ((z.val.1, ⟨Fin.tail z.val.2, z.property⟩), z.val.2 0)
  invFun y := ⟨(y.1.1, Fin.cons y.2 y.1.2.val), by
    simpa only [Fin.tail_cons] using y.1.2.property⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (Fin.cons_self_tail z.val.2)
  right_inv y := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        rfl
    · rfl
  continuous_toFun :=
    (continuous_subtype_val.fst.prodMk
      ((continuous_pi fun i => (continuous_apply i.succ).comp
        continuous_subtype_val.snd).subtype_mk _)).prodMk
      ((continuous_apply 0).comp continuous_subtype_val.snd)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_fst.fst.prodMk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_snd
    · exact (continuous_apply j).comp
        (continuous_subtype_val.comp continuous_fst.snd)

namespace CompatibleFamilyProduct

variable {B I : Type} [TopologicalSpace B] {n : ℕ}
    {T : I → Set (B × (Fin n → ℝ))} {W : TopologicalSpace.Opens B}

/-- Identify the lower-coordinate cylinder base with the actual family union. -/
def cylinderBaseHomeomorph (M : CompatibleFamilyProduct T W)
    (C : Set (Fin n → ℝ))
    (hC : ∀ (w : W) x, (∃ i, (w.val, x) ∈ T i) ↔ x ∈ C) :
    (W × C) ≃ₜ (W × realization M.complex) := by
  let a : (W × C) ≃ₜ relativeFamilyUnion T W :=
    { toFun z := ⟨(z.1, z.2.val), (hC z.1 z.2.val).mpr z.2.property⟩
      invFun z := (z.val.1, ⟨z.val.2, (hC z.val.1 z.val.2).mp z.property⟩)
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun :=
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun := continuous_subtype_val.fst.prodMk
        (continuous_subtype_val.snd.subtype_mk _) }
  exact a.trans M.homeomorph

/-- The actual lower-dimensional family model lifts to a cylinder chart by
leaving the new vertical coordinate unchanged. -/
def cylinderHomeomorph (M : CompatibleFamilyProduct T W)
    (C : Set (Fin n → ℝ))
    (hC : ∀ (w : W) x, (∃ i, (w.val, x) ∈ T i) ↔ x ∈ C) :
    {z : W × (Fin (n + 1) → ℝ) // Fin.tail z.2 ∈ C} ≃ₜ
      ((W × realization M.complex) × ℝ) :=
  (tailCylinderHomeomorph C).trans
    ((M.cylinderBaseHomeomorph C hC).prodCongr (Homeomorph.refl ℝ))

theorem cylinderHomeomorph_apply (M : CompatibleFamilyProduct T W)
    (C : Set (Fin n → ℝ))
    (hC : ∀ (w : W) x, (∃ i, (w.val, x) ∈ T i) ↔ x ∈ C)
    (z : {z : W × (Fin (n + 1) → ℝ) // Fin.tail z.2 ∈ C}) :
    M.cylinderHomeomorph C hC z =
      (M.homeomorph ⟨(z.val.1, Fin.tail z.val.2),
        (hC z.val.1 (Fin.tail z.val.2)).mpr z.property⟩, z.val.2 0) := rfl

theorem cylinderHomeomorph_base (M : CompatibleFamilyProduct T W)
    (C : Set (Fin n → ℝ))
    (hC : ∀ (w : W) x, (∃ i, (w.val, x) ∈ T i) ↔ x ∈ C)
    (z : {z : W × (Fin (n + 1) → ℝ) // Fin.tail z.2 ∈ C}) :
    (M.cylinderHomeomorph C hC z).1.1 = z.val.1 :=
  M.base_preserved _

theorem cylinderHomeomorph_inverse_coordinates (M : CompatibleFamilyProduct T W)
    (C : Set (Fin n → ℝ))
    (hC : ∀ (w : W) x, (∃ i, (w.val, x) ∈ T i) ↔ x ∈ C)
    (y : (W × realization M.complex) × ℝ) :
    ((M.cylinderHomeomorph C hC).symm y).val.2 =
      Fin.cons y.2 (M.sourceCoordinates y.1) := rfl

theorem cylinderHomeomorph_inverse_base (M : CompatibleFamilyProduct T W)
    (C : Set (Fin n → ℝ))
    (hC : ∀ (w : W) x, (∃ i, (w.val, x) ∈ T i) ↔ x ∈ C)
    (y : (W × realization M.complex) × ℝ) :
    ((M.cylinderHomeomorph C hC).symm y).val.1 = y.1.1 := M.inverse_base y.1

theorem cylinderHomeomorph_member_iff (M : CompatibleFamilyProduct T W)
    (C : Set (Fin n → ℝ))
    (hC : ∀ (w : W) x, (∃ i, (w.val, x) ∈ T i) ↔ x ∈ C)
    (i : I) (z : {z : W × (Fin (n + 1) → ℝ) // Fin.tail z.2 ∈ C}) :
    (z.val.1.val, Fin.tail z.val.2) ∈ T i ↔
      ((M.cylinderHomeomorph C hC z).1.2).val ∈ realization (M.subcomplex i) :=
  M.member_iff i ⟨(z.val.1, Fin.tail z.val.2),
    (hC z.val.1 (Fin.tail z.val.2)).mpr z.property⟩

end CompatibleFamilyProduct

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
