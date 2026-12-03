/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.LowComparison
import Submission.Lib.HS304BicomplexChains

/-! # Boundary identities for the low-degree diagonal/total maps -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.LowBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open BisimplicialChains LowComparison

variable (R : Type) [CommRing R]

theorem horizontal_boundary :
    cellInclusion R 1 0 1 rfl ≫ (totalComplex R).d 1 0 =
      (cellMap R (SimplexCategory.δ (0 : Fin 2)).op (𝟙 (op ⦋0⦌)) -
        cellMap R (SimplexCategory.δ (1 : Fin 2)).op (𝟙 (op ⦋0⦌))) ≫
          cellInclusion R 0 0 0 rfl := by
  apply NatTrans.ext
  funext X
  change ((bicomplex R).obj X.unop.unop).ιTotal (ComplexShape.down ℕ) 1 0 1 rfl ≫
    (((bicomplex R).obj X.unop.unop).total (ComplexShape.down ℕ)).d 1 0 = _
  rw [Submission.Lib.HS304BicomplexChains.total_d_inclusion_succ_zero _ 0 0 rfl,
    bicomplex_d_horizontal]
  simp [Fin.sum_univ_two, sub_eq_add_neg, cellMap_app, cellInclusion]

theorem vertical_boundary :
    cellInclusion R 0 1 1 rfl ≫ (totalComplex R).d 1 0 =
      (cellMap R (𝟙 (op ⦋0⦌)) (SimplexCategory.δ (0 : Fin 2)).op -
        cellMap R (𝟙 (op ⦋0⦌)) (SimplexCategory.δ (1 : Fin 2)).op) ≫
          cellInclusion R 0 0 0 rfl := by
  apply NatTrans.ext
  funext X
  change ((bicomplex R).obj X.unop.unop).ιTotal (ComplexShape.down ℕ) 0 1 1 rfl ≫
    (((bicomplex R).obj X.unop.unop).total (ComplexShape.down ℕ)).d 1 0 = _
  rw [Submission.Lib.HS304BicomplexChains.total_d_inclusion_zero_succ _ 0 0 rfl]
  change (((freeChains R).obj ((Functor.curry.obj X.unop.unop).obj (op ⦋0⦌))).d 1 0) ≫ _ = _
  rw [freeChains_d]
  simp [Fin.sum_univ_two, sub_eq_add_neg, cellMap_app, cellInclusion, SimplicialObject.δ]

theorem forwardOne_boundary :
    forwardOne R ≫ (totalComplex R).d 1 0 = (diagonalComplex R).d 1 0 ≫ (zeroIso R).hom := by
  rw [forwardOne, add_comp, Category.assoc, horizontal_boundary,
    Category.assoc, vertical_boundary, diagonal_d_one, zeroIso_hom]
  simp only [comp_sub, sub_comp, ← Category.assoc, cellMap_comp, Category.id_comp, Category.comp_id]
  abel

theorem backwardOne_boundary :
    backwardOne R ≫ (diagonalComplex R).d 1 0 = (totalComplex R).d 1 0 ≫ (zeroIso R).inv := by
  apply (cancel_mono (zeroIso R).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [zeroIso_hom]
  apply (cancel_epi (totalDegreeIso R 1).inv).mp
  apply Sigma.hom_ext
  intro d
  simp only [totalDegreeIso, Sigma.ι_comp_desc_assoc]
  simp only [← Category.assoc]
  rw [inclusion_backwardOne]
  rcases d with ⟨⟨p, q⟩, h⟩
  cases p with
  | zero =>
      have hq : q = 1 := by omega
      subst q
      rw [vertical_boundary, diagonal_d_one, backwardSummand_zero_one]
      simp only [comp_sub, sub_comp, cellMap_comp, Category.id_comp, zero_hom_id]
  | succ p =>
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst p q
      rw [horizontal_boundary, diagonal_d_one, backwardSummand_one_zero]
      simp only [comp_sub, sub_comp, cellMap_comp, Category.id_comp, zero_hom_id]

end

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.LowBoundary
