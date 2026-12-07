import Submission.QFinalCode41

namespace Submission.Helpers

structure Phi41FactorCertificate where
  factorBase : Nat
  code_eq :
    phi41PrincipalCode (phi41CertificateFactor factorBase) true =
      phi41PrincipalCode (phi41CertificateFactor factorBase) false

lemma phi41PrincipalCode_eq_of_codes_eq (modulus : Nat)
    (h : let codes := phi41PrincipalCodes modulus
      codes.1 = codes.2) :
    phi41PrincipalCode modulus true =
      phi41PrincipalCode modulus false := by
  simpa [phi41PrincipalCode, phi41PrincipalCodes,
    phi41PrincipalCodeFromSeeds, phi41PrincipalCodesFromSeeds] using h

end Submission.Helpers
