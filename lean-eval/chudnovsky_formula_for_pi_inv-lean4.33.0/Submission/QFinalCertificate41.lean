import Submission.QFinalGroupedCertificate41

namespace Submission.Helpers

theorem phi41PrincipalDigits_pad_eq :
    padDigits 1765 (phi41PrincipalDigits true) =
      padDigits 1765 (phi41PrincipalDigits false) :=
  phi41PrincipalDigits_pad_eq_grouped

end Submission.Helpers
