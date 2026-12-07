import Submission.CM163EliminationFinalData
import Submission.CM163SparsePolynomial

set_option warningAsError false

namespace CM163EliminationCertificate

open CM163EliminationSparseData CM163SparsePolynomial

def guilleraSmallFactorData : SparseBivariatePolynomial :=
  [[(0, 16)], [], [], [], [(8, 1)], [], [], [], [(4, 1)]]

def canonicalP41Data : SparseBivariatePolynomial :=
  bivariateSubFast (bivariateMulFast q41Data q41Data)
    (bivariateYShiftFast 1
      (bivariateXShiftFast 1 (bivariateMulFast r41Data r41Data)))

def firstIdentityLeft : SparseBivariatePolynomial :=
  bivariateXShiftFast 140 canonicalP41Data

def firstIdentityRight : SparseBivariatePolynomial :=
  bivariateSubFast
    (bivariateMulFast firstQuotientData guilleraSmallFactorData)
    firstRemainderData

theorem first_elimination_identity_data :
    firstIdentityLeft = firstIdentityRight := by
  decide +kernel

theorem first_elimination_identity {R : Type*} [CommRing R] (x y : R) :
    x ^ 140 *
        (bivariateEval x y q41Data ^ 2 -
          x * y * bivariateEval x y r41Data ^ 2) =
      bivariateEval x y firstQuotientData *
          (x ^ 8 * y ^ 4 + x ^ 4 * y ^ 8 + 16) -
        bivariateEval x y firstRemainderData := by
  have h := congrArg (bivariateEval x y) first_elimination_identity_data
  simp only [firstIdentityLeft, firstIdentityRight, canonicalP41Data,
    guilleraSmallFactorData, bivariateEval_xShiftFast,
    bivariateEval_yShiftFast, bivariateEval_subFast,
    bivariateEval_mulFast] at h
  norm_num [bivariateEval, sparseEval] at h
  ring_nf at h ⊢
  exact h

end CM163EliminationCertificate
