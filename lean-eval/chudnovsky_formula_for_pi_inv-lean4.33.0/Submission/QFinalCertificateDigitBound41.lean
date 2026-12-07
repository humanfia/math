import Submission.QFinalDigitInjection41

namespace Submission.Helpers

lemma phi41CertificateBase_one_lt
    (hexplicitBase_lt : 10 ^ 3560 < phi41CertificateBase) :
    1 < phi41CertificateBase := by
  have htenPositive : 0 < 10 ^ 3560 :=
    pow_pos (by norm_num : 0 < 10) 3560
  have htenOne : 1 ≤ 10 ^ 3560 := htenPositive
  exact htenOne.trans_lt hexplicitBase_lt

lemma phi41PrincipalDigits_lt_certificateBase (positive : Bool)
    (hexplicitBase_lt : 10 ^ 3560 < phi41CertificateBase) :
    ∀ z ∈ phi41PrincipalDigits positive, z < phi41CertificateBase := by
  intro z hz
  exact (phi41PrincipalDigits_lt_explicit_base positive hz).trans
    hexplicitBase_lt

end Submission.Helpers
