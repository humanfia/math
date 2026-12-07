/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.BisimplicialChains
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.ProductTensor

/-! # Rectangular chains and tensor products -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped Simplicial TensorProduct

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.RectangularTensor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open BisimplicialChains

variable (R : Type) [CommRing R]

/-- A rectangle simplex is a pair of simplices in its two factors. -/
def cellEquiv (p q s t : ℕ) :
    (model p q).obj (op ⦋s⦌, op ⦋t⦌) ≃
      (Δ[p] : SSet.{0}) _⦋s⦌ × (Δ[q] : SSet.{0}) _⦋t⦌ where
  toFun f := (SSet.stdSimplex.objEquiv.symm f.1.unop,
    SSet.stdSimplex.objEquiv.symm f.2.unop)
  invFun z := ((SSet.stdSimplex.objEquiv z.1).op, (SSet.stdSimplex.objEquiv z.2).op)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The representing rectangle is the product of its two standard simplices. -/
def asProductIso (p q : ℕ) :
    model p q ≅ ProductTensor.externalProduct (Δ[p] : SSet.{0}) Δ[q] :=
  NatIso.ofComponents (fun n => (cellEquiv p q n.1.unop.len n.2.unop.len).toIso)
    (by
      intro n m f
      apply ConcreteCategory.hom_ext
      intro z
      rfl)

/-- The rectangular tensor bicomplex. -/
abbrev tensorBicomplex (p q : ℕ) := ProductTensor.tensorBicomplex R Δ[p] Δ[q]

/-- Rectangular chains are identified with the tensor bicomplex of their factors. -/
def bicomplexIso (p q : ℕ) : (bicomplex R).obj (model p q) ≅ tensorBicomplex R p q :=
  (bicomplex R).mapIso (asProductIso p q) ≪≫ ProductTensor.bicomplexIso R Δ[p] Δ[q]

/-- Total chains on a rectangular model are the tensor of its factor chains. -/
def totalIso (p q : ℕ) : (totalChains R).obj (model p q) ≅
    ((freeChains R).obj Δ[p] ⊗ (freeChains R).obj Δ[q]) :=
  HomologicalComplex₂.total.mapIso (bicomplexIso R p q) (ComplexShape.down ℕ)

/-- Every total rectangular model contracts onto the coefficient module. -/
def totalContraction (p q : ℕ) :
    HomotopyEquiv ((totalChains R).obj (model p q))
      (HomologicalComplex.tensorUnit (ModuleCat R) (ComplexShape.down ℕ)) :=
  (HomotopyEquiv.ofIso (totalIso R p q)).trans
    ((TensorModels.tensorEquiv
      (HomotopyEquiv.ofIso ((freeChainsIso R).app Δ[p]))
      (HomotopyEquiv.ofIso ((freeChainsIso R).app Δ[q]))).trans
        (TensorModels.simplexTensorContraction R p q))

end

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.RectangularTensor
