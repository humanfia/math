import Submission.CM163EliminationSecondRowsA

set_option warningAsError false

namespace CM163EliminationCertificate

open CM163EliminationSparseData CM163SparsePolynomial

theorem second_elimination_identity_row10 :
    secondIdentityLeft.getD 10 [] = [] := by
  decide +kernel

theorem second_elimination_identity_row11 :
    secondIdentityLeft.getD 11 [] = [] := by
  decide +kernel

theorem second_elimination_identity_row12 :
    secondIdentityLeft.getD 12 [] = [] := by
  decide +kernel

theorem second_elimination_identity_row13 :
    secondIdentityLeft.getD 13 [] = [] := by
  decide +kernel

theorem second_elimination_identity_row14 :
    secondIdentityLeft.getD 14 [] = [] := by
  decide +kernel

end CM163EliminationCertificate
