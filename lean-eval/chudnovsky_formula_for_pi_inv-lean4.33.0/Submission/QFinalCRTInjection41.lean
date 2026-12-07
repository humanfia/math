import Submission.QFinalCertificateDigitBound41

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41PrincipalDigits_pad_eq_of_certificates
    (certificates : List Phi41FactorCertificate)
    (hproduct :
      (phi41FactorBases certificates).prod =
        phi41CertificatePrimeProduct)
    (hcoprime : (phi41FactorBases certificates).Pairwise Nat.Coprime)
    (hexplicitBase_lt : 10 ^ 3560 < phi41CertificateBase) :
    padDigits 1765 (phi41PrincipalDigits true) =
      padDigits 1765 (phi41PrincipalDigits false) := by
  exact padDigits_eq_of_ofDigits_mod_eq 1765 phi41CertificateBase
    (phi41CertificateBase_one_lt hexplicitBase_lt)
    (phi41PrincipalDigits_lt_certificateBase true hexplicitBase_lt)
    (phi41PrincipalDigits_lt_certificateBase false hexplicitBase_lt)
    (phi41PrincipalDigits_modEq_certificateModulus
      certificates hproduct hcoprime)

end Submission.Helpers
