import Submission.QFinalCRTModEqFactor41

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41PrincipalDigits_modEq_certificateModulus
    (certificates : List Phi41FactorCertificate)
    (hproduct :
      (phi41FactorBases certificates).prod =
        phi41CertificatePrimeProduct)
    (hcoprime : (phi41FactorBases certificates).Pairwise Nat.Coprime) :
    Nat.ofDigits phi41CertificateBase (phi41PrincipalDigits true) ≡
      Nat.ofDigits phi41CertificateBase (phi41PrincipalDigits false)
        [MOD phi41CertificateModulus] := by
  have hfactorCoprime :=
    phi41CertificateFactors_pairwise certificates hcoprime
  have hmod :
      Nat.ofDigits phi41CertificateBase (phi41PrincipalDigits true) ≡
        Nat.ofDigits phi41CertificateBase (phi41PrincipalDigits false)
          [MOD ((phi41FactorBases certificates).map
            phi41CertificateFactor).prod] :=
    (Nat.modEq_list_map_prod_iff hfactorCoprime).2
      (fun factorBase hfactor =>
        phi41PrincipalDigits_modEq_factor certificates hproduct hfactor)
  rw [phi41CertificateFactors_product certificates hproduct] at hmod
  exact hmod

end Submission.Helpers
