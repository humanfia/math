import Submission.QFinalFactorCertificate41
import Submission.QFinalArithmeticSpecs41
import Mathlib.Data.Nat.ChineseRemainder

open scoped Function

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def phi41FactorBases (certificates : List Phi41FactorCertificate) : List Nat :=
  certificates.map Phi41FactorCertificate.factorBase

lemma phi41CertificateFactor_eq_pow (factorBase : Nat) :
    phi41CertificateFactor factorBase =
      factorBase ^ phi41CertificateFactorExponent := by
  simp [phi41CertificateFactor, powMod_eq]

lemma phi41FactorCode_eq_of_mem
    (certificates : List Phi41FactorCertificate) {factorBase : Nat}
    (hfactor : factorBase ∈ phi41FactorBases certificates) :
    phi41PrincipalCode (phi41CertificateFactor factorBase) true =
      phi41PrincipalCode (phi41CertificateFactor factorBase) false := by
  obtain ⟨certificate, _, rfl⟩ := List.mem_map.mp hfactor
  exact certificate.code_eq

lemma phi41CertificateFactor_dvd_modulus
    (certificates : List Phi41FactorCertificate)
    (hproduct :
      (phi41FactorBases certificates).prod =
        phi41CertificatePrimeProduct)
    {factorBase : Nat} (hfactor : factorBase ∈ phi41FactorBases certificates) :
    phi41CertificateFactor factorBase ∣ phi41CertificateModulus := by
  have hbase : factorBase ∣ phi41CertificatePrimeProduct := by
    rw [← hproduct]
    exact List.dvd_prod hfactor
  rw [phi41CertificateFactor_eq_pow]
  unfold phi41CertificateFactorExponent
  unfold phi41CertificateModulus phi41CertificateBase
  calc
    factorBase ^ 3530 ∣ phi41CertificatePrimeProduct ^ 3530 :=
      pow_dvd_pow_of_dvd hbase 3530
    _ = (phi41CertificatePrimeProduct ^ 2) ^ 1765 := by
      rw [← pow_mul]

lemma phi41CertificateFactors_pairwise
    (certificates : List Phi41FactorCertificate)
    (hcoprime : (phi41FactorBases certificates).Pairwise Nat.Coprime) :
    (phi41FactorBases certificates).Pairwise
      (Nat.Coprime on phi41CertificateFactor) := by
  apply hcoprime.imp
  intro a b hab
  simpa only [Function.onFun, phi41CertificateFactor_eq_pow] using
    hab.pow phi41CertificateFactorExponent phi41CertificateFactorExponent

lemma List.prod_map_pow_nat (values : List Nat) (exponent : Nat) :
    (values.map fun value => value ^ exponent).prod =
      values.prod ^ exponent := by
  induction values with
  | nil => simp
  | cons value values ih =>
      simp [ih, mul_pow]

lemma phi41CertificateFactors_product
    (certificates : List Phi41FactorCertificate)
    (hproduct :
      (phi41FactorBases certificates).prod =
        phi41CertificatePrimeProduct) :
    ((phi41FactorBases certificates).map phi41CertificateFactor).prod =
      phi41CertificateModulus := by
  have hmap :
      (phi41FactorBases certificates).map phi41CertificateFactor =
        (phi41FactorBases certificates).map
          (fun factorBase =>
            factorBase ^ phi41CertificateFactorExponent) := by
    apply List.map_congr_left
    intro factorBase _
    exact phi41CertificateFactor_eq_pow factorBase
  rw [hmap]
  rw [List.prod_map_pow_nat, hproduct]
  unfold phi41CertificateFactorExponent
  unfold phi41CertificateModulus phi41CertificateBase
  rw [← pow_mul]

end Submission.Helpers
