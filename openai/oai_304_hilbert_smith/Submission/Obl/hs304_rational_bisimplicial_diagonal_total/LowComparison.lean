/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.BisimplicialChains

/-! # The first two degrees of the diagonal/total comparison -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.LowComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open BisimplicialChains

variable (R : Type) [CommRing R]

/-- A map in the two simplex variables induces a natural map of free chains. -/
def cellMap {s t s' t' : ℕ} (a : op ⦋s⦌ ⟶ op ⦋s'⦌) (b : op ⦋t⦌ ⟶ op ⦋t'⦌) :
    cell R s t ⟶ cell R s' t' :=
  Functor.whiskerRight
    (Functor.whiskerLeft (opOpEquivalence BiSet).functor
      ((evaluation (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) (Type)).map (a, b))) (ModuleCat.free R)

theorem cellMap_app {s t s' t' : ℕ}
    (a : op ⦋s⦌ ⟶ op ⦋s'⦌) (b : op ⦋t⦌ ⟶ op ⦋t'⦌) (X : BiSetᵒᵖᵒᵖ) :
    (cellMap R a b).app X = (ModuleCat.free R).map (X.unop.unop.map (a, b)) := rfl

theorem cellMap_comp {s t s' t' s'' t'' : ℕ}
    (a : op ⦋s⦌ ⟶ op ⦋s'⦌) (b : op ⦋t⦌ ⟶ op ⦋t'⦌)
    (c : op ⦋s'⦌ ⟶ op ⦋s''⦌) (d : op ⦋t'⦌ ⟶ op ⦋t''⦌) :
    cellMap R a b ≫ cellMap R c d = cellMap R (a ≫ c) (b ≫ d) := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, cellMap_app]
  apply ModuleCat.free_hom_ext
  intro x
  erw [ModuleCat.comp_apply, ModuleCat.free_map_apply, ModuleCat.free_map_apply,
    ModuleCat.free_map_apply]
  apply congrArg ModuleCat.freeMk
  exact (ConcreteCategory.congr_hom (X.unop.unop.map_comp
    ((a, b) : (op ⦋s⦌, op ⦋t⦌) ⟶ (op ⦋s'⦌, op ⦋t'⦌))
    ((c, d) : (op ⦋s'⦌, op ⦋t'⦌) ⟶ (op ⦋s''⦌, op ⦋t''⦌))) x).symm

theorem cellMap_id (s t : ℕ) :
    cellMap R (𝟙 (op ⦋s⦌)) (𝟙 (op ⦋t⦌)) = 𝟙 (cell R s t) := by
  apply NatTrans.ext
  funext X
  change (ModuleCat.free R).map (X.unop.unop.map (𝟙 (op ⦋s⦌, op ⦋t⦌))) = 𝟙 _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

private abbrev ZeroDiagonal := {ij : ℕ × ℕ // ij.1 + ij.2 = 0}

local instance : Unique ZeroDiagonal where
  default := ⟨(0, 0), rfl⟩
  uniq d := by
    apply Subtype.ext
    apply Prod.ext <;> have h := d.property <;> dsimp at h ⊢ <;> omega

/-- In total degree zero there is exactly one bidegree. -/
def zeroIso : (diagonalComplex R).X 0 ≅ (totalComplex R).X 0 :=
  (totalDegreeIso R 0 ≪≫ coproductUniqueIso
    (fun d : ZeroDiagonal => cell R d.1.1 d.1.2)).symm

theorem zeroIso_hom : (zeroIso R).hom = cellInclusion R 0 0 0 rfl := by
  simp [zeroIso, totalDegreeIso]
  rfl

/-- The diagonal boundary of an edge is the difference of its two endpoints. -/
theorem diagonal_d_one : (diagonalComplex R).d 1 0 =
    cellMap R (SimplexCategory.δ (0 : Fin 2)).op (SimplexCategory.δ (0 : Fin 2)).op -
      cellMap R (SimplexCategory.δ (1 : Fin 2)).op (SimplexCategory.δ (1 : Fin 2)).op := by
  apply NatTrans.ext
  funext X
  change ((freeChains R).obj (diagonal.obj X.unop.unop)).d 1 0 =
    (ModuleCat.free R).map (X.unop.unop.map
      ((SimplexCategory.δ (0 : Fin 2)).op, (SimplexCategory.δ (0 : Fin 2)).op)) -
    (ModuleCat.free R).map (X.unop.unop.map
      ((SimplexCategory.δ (1 : Fin 2)).op, (SimplexCategory.δ (1 : Fin 2)).op))
  rw [freeChains_d]
  simp [Fin.sum_univ_two, SimplicialObject.δ, diagonal, sub_eq_add_neg]

/-- Cut a diagonal edge into a horizontal edge followed by a vertical edge. -/
def forwardOne : (diagonalComplex R).X 1 ⟶ (totalComplex R).X 1 :=
  cellMap R (𝟙 (op ⦋1⦌)) (SimplexCategory.δ (1 : Fin 2)).op ≫
      cellInclusion R 1 0 1 rfl +
    cellMap R (SimplexCategory.δ (0 : Fin 2)).op (𝟙 (op ⦋1⦌)) ≫
      cellInclusion R 0 1 1 rfl

/-- A horizontal or vertical edge becomes a diagonal edge by repeating the
vertex in the other simplex direction. -/
def backwardSummand (d : {ij : ℕ × ℕ // ij.1 + ij.2 = 1}) :
    cell R d.1.1 d.1.2 ⟶ (diagonalComplex R).X 1 := by
  rcases d with ⟨⟨p, q⟩, h⟩
  cases p with
  | zero =>
      have hq : q = 1 := by omega
      subst q
      exact cellMap R (SimplexCategory.σ (0 : Fin 1)).op (𝟙 (op ⦋1⦌))
  | succ p =>
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst p q
      exact cellMap R (𝟙 (op ⦋1⦌)) (SimplexCategory.σ (0 : Fin 1)).op

theorem backwardSummand_zero_one (h : 0 + 1 = 1) :
    backwardSummand R ⟨(0, 1), h⟩ =
      cellMap R (SimplexCategory.σ (0 : Fin 1)).op (𝟙 (op ⦋1⦌)) := by
  rfl

theorem backwardSummand_one_zero (h : 1 + 0 = 1) :
    backwardSummand R ⟨(1, 0), h⟩ =
      cellMap R (𝟙 (op ⦋1⦌)) (SimplexCategory.σ (0 : Fin 1)).op := by
  rfl

def backwardOne : (totalComplex R).X 1 ⟶ (diagonalComplex R).X 1 :=
  totalDegreeToSum R 1 ≫ Sigma.desc (backwardSummand R)

theorem inclusion_backwardOne (p q : ℕ) (h : p + q = 1) :
    cellInclusion R p q 1 h ≫ backwardOne R = backwardSummand R ⟨(p, q), h⟩ := by
  apply NatTrans.ext
  funext X
  simp [backwardOne, totalDegreeToSum, cellInclusion]

theorem zero_hom_id (f : op ⦋0⦌ ⟶ op ⦋0⦌) : f = 𝟙 _ :=
  Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)

end

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.LowComparison
