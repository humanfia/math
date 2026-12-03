/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.RectangularModels
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.RectangularTensor
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.PositiveModels

/-! # Positive exactness on the diagonal and rectangular model families -/

open CategoryTheory CategoryTheory.Limits

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.ModelExactness

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open BisimplicialChains PositiveModels

variable (R : Type) [CommRing R]

theorem diagonal_model (p q k : ℕ) :
    (ShortComplex.mk
      (((diagonalChains R).obj (model p q)).d (k + 2) (k + 1))
      (((diagonalChains R).obj (model p q)).d (k + 1) k)
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact :=
  TensorModels.exact_positive (RectangularModels.diagonalModelContraction R p q) k

theorem total_model (p q k : ℕ) :
    (ShortComplex.mk
      (((totalChains R).obj (model p q)).d (k + 2) (k + 1))
      (((totalChains R).obj (model p q)).d (k + 1) k)
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact :=
  TensorModels.exact_positive (RectangularTensor.totalContraction R p q) k

theorem diagonal_diagonal : PositiveExact (diagonalBasis R) (diagonalComplex R) := by
  intro n i k
  change (ShortComplex.mk
    (((diagonalChains R).obj (model n n)).d (k + 2) (k + 1))
    (((diagonalChains R).obj (model n n)).d (k + 1) k) _).Exact
  exact diagonal_model R n n k

theorem diagonal_total : PositiveExact (diagonalBasis R) (totalComplex R) := by
  intro n i k
  change (ShortComplex.mk
    (((totalChains R).obj (model n n)).d (k + 2) (k + 1))
    (((totalChains R).obj (model n n)).d (k + 1) k) _).Exact
  exact total_model R n n k

theorem total_diagonal : PositiveExact (totalBasis R) (diagonalComplex R) := by
  intro n i k
  change (ShortComplex.mk
    (((diagonalChains R).obj (model i.1.1.1 i.1.1.2)).d (k + 2) (k + 1))
    (((diagonalChains R).obj (model i.1.1.1 i.1.1.2)).d (k + 1) k) _).Exact
  exact diagonal_model R _ _ k

theorem total_total : PositiveExact (totalBasis R) (totalComplex R) := by
  intro n i k
  change (ShortComplex.mk
    (((totalChains R).obj (model i.1.1.1 i.1.1.2)).d (k + 2) (k + 1))
    (((totalChains R).obj (model i.1.1.1 i.1.1.2)).d (k + 1) k) _).Exact
  exact total_model R _ _ k

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.ModelExactness
