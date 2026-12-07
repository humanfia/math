import Submission.CM163EliminationFirstCheck

set_option warningAsError false

namespace CM163EliminationCertificate

open CM163EliminationSparseData CM163SparsePolynomial

def secondIdentityLeft : SparseBivariatePolynomial :=
  bivariateAddFast
    (bivariateMulFast secondSData guilleraSmallFactorData)
    (bivariateMulFast secondTData firstRemainderData)

def secondIdentityRight : SparseBivariatePolynomial :=
  [secondDData, [], [], [], [], [], [], [], [], [], [], [], [], [], []]

theorem second_elimination_identity_row0 :
    secondIdentityLeft.getD 0 [] = secondDData := by
  decide +kernel

theorem second_elimination_identity_row1 :
    secondIdentityLeft.getD 1 [] = [] := by
  decide +kernel

theorem second_elimination_identity_row2 :
    secondIdentityLeft.getD 2 [] = [] := by
  decide +kernel

theorem second_elimination_identity_row3 :
    secondIdentityLeft.getD 3 [] = [] := by
  decide +kernel

theorem second_elimination_identity_row4 :
    secondIdentityLeft.getD 4 [] = [] := by
  decide +kernel

-- The remaining ten rows are checked in separately compiled stages.

end CM163EliminationCertificate
