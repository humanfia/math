import Submission.CM163EliminationSecondCheck

set_option warningAsError false

namespace CM163EliminationCertificate

open CM163EliminationSparseData CM163SparsePolynomial

theorem second_elimination_identity_row5 :
    secondIdentityLeft.getD 5 [] = [] := by
  decide +kernel

theorem second_elimination_identity_row6 :
    secondIdentityLeft.getD 6 [] = [] := by
  decide +kernel

theorem second_elimination_identity_row7 :
    secondIdentityLeft.getD 7 [] = [] := by
  decide +kernel

theorem second_elimination_identity_row8 :
    secondIdentityLeft.getD 8 [] = [] := by
  decide +kernel

theorem second_elimination_identity_row9 :
    secondIdentityLeft.getD 9 [] = [] := by
  decide +kernel

end CM163EliminationCertificate
