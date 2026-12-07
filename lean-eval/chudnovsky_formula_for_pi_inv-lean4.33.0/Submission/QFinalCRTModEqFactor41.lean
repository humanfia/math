import Submission.QFinalCRTFactors41
import Submission.QFinalSpecs41

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

lemma phi41PrincipalDigits_modEq_factor
    (certificates : List Phi41FactorCertificate)
    (hproduct :
      (phi41FactorBases certificates).prod =
        phi41CertificatePrimeProduct)
    {factorBase : Nat} (hfactor : factorBase ∈ phi41FactorBases certificates) :
    Nat.ofDigits phi41CertificateBase (phi41PrincipalDigits true) ≡
      Nat.ofDigits phi41CertificateBase (phi41PrincipalDigits false)
        [MOD phi41CertificateFactor factorBase] := by
  have hdiv :=
    phi41CertificateFactor_dvd_modulus certificates hproduct hfactor
  have hpositive :=
    phi41PrincipalCode_spec (phi41CertificateFactor factorBase) true hdiv
  have hnegative :=
    phi41PrincipalCode_spec (phi41CertificateFactor factorBase) false hdiv
  change Nat.ofDigits phi41CertificateBase
      (phi41PrincipalDigits true) % phi41CertificateFactor factorBase =
    Nat.ofDigits phi41CertificateBase
      (phi41PrincipalDigits false) % phi41CertificateFactor factorBase
  rw [hpositive, hnegative,
    phi41FactorCode_eq_of_mem certificates hfactor]

end Submission.Helpers
