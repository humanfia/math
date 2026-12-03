/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.SwapChains
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.ModelExactness
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.LowComparison

/-! # Homotopy symmetry of natural diagonal-total comparisons -/

open CategoryTheory CategoryTheory.Functor Opposite

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.SymmetryHomotopy

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open BisimplicialChains SwapChains LowComparison

variable (R : Type) [CommRing R]

/-- Reindex a complex of natural operations by exchanging the simplex directions. -/
def reindex :
    ChainComplex (BiSetᵒᵖᵒᵖ ⥤ ModuleCat R) ℕ ⥤
      ChainComplex (BiSetᵒᵖᵒᵖ ⥤ ModuleCat R) ℕ :=
  ((whiskeringLeft BiSetᵒᵖᵒᵖ BiSetᵒᵖᵒᵖ (ModuleCat R)).obj swapBiSet.op.op).mapHomologicalComplex
    (ComplexShape.down ℕ)

/-- The diagonal is unchanged when the two directions are interchanged. -/
def diagonalSwapIso : (reindex R).obj (diagonalComplex R) ≅ diagonalComplex R := Iso.refl _

variable [TotalComplexShapeSymmetry (ComplexShape.down ℕ) (ComplexShape.down ℕ)
  (ComplexShape.down ℕ)]

/-- Total symmetry as an isomorphism of complexes of natural operations. -/
def totalSwapIso : (reindex R).obj (totalComplex R) ≅ totalComplex R where
  hom := ChainFunctor.ofNatTrans
    (Functor.whiskerLeft (opOpEquivalence BiSet).functor (totalFlipNatIso R).hom)
  inv := ChainFunctor.ofNatTrans
    (Functor.whiskerLeft (opOpEquivalence BiSet).functor (totalFlipNatIso R).inv)
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply NatTrans.ext
    funext X
    exact HomologicalComplex.congr_hom (totalFlipIso R X.unop.unop).hom_inv_id n
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply NatTrans.ext
    funext X
    exact HomologicalComplex.congr_hom (totalFlipIso R X.unop.unop).inv_hom_id n

/-- Exchange the variables of a natural comparison and return by signed total symmetry. -/
def swapped (F : diagonalComplex R ⟶ totalComplex R) :
    diagonalComplex R ⟶ totalComplex R :=
  (diagonalSwapIso R).inv ≫ (reindex R).map F ≫ (totalSwapIso R).hom

/-- Signed swap preserves the canonical degree-zero comparison. -/
theorem swapped_zero (F : diagonalComplex R ⟶ totalComplex R)
    (hF : F.f 0 = (zeroIso R).hom)
    (hσ : ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) 0 0 = 1) : (swapped R F).f 0 = (zeroIso R).hom := by
  apply NatTrans.ext
  funext X
  change 𝟙 _ ≫ (F.f 0).app (op (op (swapBiSet.obj X.unop.unop))) ≫
    (totalFlipIso R X.unop.unop).hom.f 0 = (zeroIso R).hom.app X
  rw [Category.id_comp, hF, zeroIso_hom]
  exact (inclusion_totalFlipIso R X.unop.unop 0 0 0 rfl).trans (by simp [hσ, cellInclusion])

/-- Every natural diagonal-total comparison normalized in degree zero is symmetric up to
natural chain homotopy. -/
theorem nonempty_symmetryHomotopy (F : diagonalComplex R ⟶ totalComplex R)
    (hF : F.f 0 = (zeroIso R).hom)
    (hσ : ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) 0 0 = 1) : Nonempty (Homotopy (swapped R F) F) :=
  PositiveModels.nonempty_homotopy (diagonalBasis R)
    (ModelExactness.diagonal_total R) (swapped R F) F ((swapped_zero R F hF hσ).trans hF.symm)

end

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.SymmetryHomotopy
