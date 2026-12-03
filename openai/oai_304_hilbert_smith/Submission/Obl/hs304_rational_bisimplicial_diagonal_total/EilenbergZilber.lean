/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.ModelExactness
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.LowBoundary
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.ProductTensor
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.SymmetryHomotopy
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.LiteralChains

/-! # Natural diagonal-total Eilenberg–Zilber comparison -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.EilenbergZilber

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open BisimplicialChains LowComparison LowBoundary

variable (R : Type) [CommRing R]

private theorem exists_naturalEquivalence :
    ∃ e : HomotopyEquiv (diagonalComplex R) (totalComplex R),
      e.hom.f 0 = (zeroIso R).hom ∧ e.inv.f 0 = (zeroIso R).inv ∧
      e.hom.f 1 = forwardOne R ∧ e.inv.f 1 = backwardOne R :=
  PositiveModels.exists_homotopyEquiv
    (diagonalBasis R) (totalBasis R)
    (ModelExactness.diagonal_diagonal R) (ModelExactness.diagonal_total R)
    (ModelExactness.total_diagonal R) (ModelExactness.total_total R)
    (zeroIso R) (forwardOne R) (backwardOne R)
    (forwardOne_boundary R) (backwardOne_boundary R)

/-- The diagonal and total chain functors are naturally chain homotopy equivalent. -/
def naturalEquivalence : HomotopyEquiv (diagonalComplex R) (totalComplex R) :=
  (exists_naturalEquivalence R).choose

theorem naturalEquivalence_hom_zero : (naturalEquivalence R).hom.f 0 = (zeroIso R).hom :=
  (exists_naturalEquivalence R).choose_spec.1

theorem naturalEquivalence_inv_zero : (naturalEquivalence R).inv.f 0 = (zeroIso R).inv :=
  (exists_naturalEquivalence R).choose_spec.2.1

theorem naturalEquivalence_hom_one : (naturalEquivalence R).hom.f 1 = forwardOne R :=
  (exists_naturalEquivalence R).choose_spec.2.2.1

theorem naturalEquivalence_inv_one : (naturalEquivalence R).inv.f 1 = backwardOne R :=
  (exists_naturalEquivalence R).choose_spec.2.2.2

/-- Any two natural comparisons that agree in degree zero are homotopic. -/
theorem comparison_unique (F G : diagonalComplex R ⟶ totalComplex R)
    (h : F.f 0 = G.f 0) : Nonempty (Homotopy F G) :=
  PositiveModels.nonempty_homotopy (diagonalBasis R)
    (ModelExactness.diagonal_total R) F G h

/-- Interchanging the simplex directions changes the chosen comparison by a natural
chain homotopy, with the signed total symmetry on the target. -/
theorem nonempty_symmetryHomotopy
    [TotalComplexShapeSymmetry (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)]
    (hσ : ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) 0 0 = 1) :
    Nonempty (Homotopy (SymmetryHomotopy.swapped R (naturalEquivalence R).hom)
      (naturalEquivalence R).hom) :=
  SymmetryHomotopy.nonempty_symmetryHomotopy R (naturalEquivalence R).hom
    (naturalEquivalence_hom_zero R) hσ

/-- The same natural comparison on ordinary functors of bisimplicial sets.
This form can be transported by any additive linearization functor. -/
def plainEquivalence : HomotopyEquiv (ChainFunctor.ofFunctor (diagonalChains R))
    (ChainFunctor.ofFunctor (totalChains R)) :=
  ((Functor.whiskeringLeft BiSet BiSetᵒᵖᵒᵖ (ModuleCat.{0} R)).obj
    (opOpEquivalence BiSet).inverse).mapHomotopyEquiv (naturalEquivalence R)

theorem plainEquivalence_hom_zero (X : BiSet) :
    ((plainEquivalence R).hom.f 0).app X =
      ((bicomplex R).obj X).ιTotal (ComplexShape.down ℕ) 0 0 0 rfl := by
  change ((naturalEquivalence R).hom.f 0).app (op (op X)) = _
  rw [naturalEquivalence_hom_zero, zeroIso_hom]
  rfl

/-- Evaluate the natural equivalence on one bisimplicial set. -/
def equivalence (X : BiSet) :
    HomotopyEquiv ((diagonalChains R).obj X) ((totalChains R).obj X) :=
  ((evaluation BiSetᵒᵖᵒᵖ (ModuleCat.{0} R)).obj (op (op X))).mapHomotopyEquiv
    (naturalEquivalence R)

/-- Eilenberg–Zilber with Mathlib's literal simplicial chain complex on the diagonal. -/
def simplicialEquivalence (X : BiSet) :
    HomotopyEquiv ((diagonal.obj X).chainComplex (ModuleCat.of R R))
      (((bicomplex R).obj X).total (ComplexShape.down ℕ)) :=
  (HomotopyEquiv.ofIso ((freeChainsIso R).app (diagonal.obj X)).symm).trans
    (equivalence R X)

/-- The comparison on a curried bisimplicial set, using literal Mathlib chains
in both directions. -/
def curriedEquivalence (X : SimplicialObject SSet.{0}) :
    HomotopyEquiv
      ((diagonal.obj (Functor.uncurry.obj X)).chainComplex (ModuleCat.of R R))
      (HomologicalComplex₂.total
        ((AlgebraicTopology.alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} R) ℕ)).obj
          (X ⋙ (SSet.chainComplexFunctor.{0} (ModuleCat.{0} R)).obj (ModuleCat.of R R)))
        (ComplexShape.down ℕ)) :=
  (simplicialEquivalence R (Functor.uncurry.obj X)).trans
    (HomotopyEquiv.ofIso (LiteralChains.totalIso R X))

/-- The resulting linear equivalence on homology. -/
def curriedHomologyEquiv (X : SimplicialObject SSet.{0}) (q : ℕ) :=
  ((curriedEquivalence R X).toHomologyIso q).toLinearEquiv

/-- Eilenberg–Zilber for the product of two simplicial sets, on literal Mathlib chains. -/
def productEquivalence (X Y : SSet.{0}) :
    HomotopyEquiv
      ((diagonal.obj (ProductTensor.externalProduct X Y)).chainComplex (ModuleCat.of R R))
      (X.chainComplex (ModuleCat.of R R) ⊗ Y.chainComplex (ModuleCat.of R R)) :=
  (simplicialEquivalence R (ProductTensor.externalProduct X Y)).trans
    ((HomotopyEquiv.ofIso (ProductTensor.totalIso R X Y)).trans
      (TensorModels.tensorEquiv
        (HomotopyEquiv.ofIso ((freeChainsIso R).app X))
        (HomotopyEquiv.ofIso ((freeChainsIso R).app Y))))

end

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.EilenbergZilber
