import Submission.QFinalGroupedBatch00Certificate
import Submission.QFinalGroupedBatch01Certificate
import Submission.QFinalGroupedBatch02Certificate
import Submission.QFinalGroupedBatch03Certificate
import Submission.QFinalGroupedBatch04Certificate
import Submission.QFinalGroupedBatch05Certificate
import Submission.QFinalCRTInjection41

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 1000
set_option maxHeartbeats 0

def phi41GroupedFactorCertificates : List Phi41FactorCertificate :=
  phi41GroupedFactorCertificates00 ++
    phi41GroupedFactorCertificates01 ++
    phi41GroupedFactorCertificates02 ++
    phi41GroupedFactorCertificates03 ++
    phi41GroupedFactorCertificates04 ++
    phi41GroupedFactorCertificates05

theorem phi41GroupedFactorCertificates_bases :
    phi41FactorBases phi41GroupedFactorCertificates =
      phi41GroupedFactorBases := by
  decide

theorem phi41PrincipalDigits_pad_eq_grouped :
    padDigits 1765 (phi41PrincipalDigits true) =
      padDigits 1765 (phi41PrincipalDigits false) := by
  apply phi41PrincipalDigits_pad_eq_of_certificates
    phi41GroupedFactorCertificates
  · rw [phi41GroupedFactorCertificates_bases]
    exact phi41GroupedFactorBases_product
  · rw [phi41GroupedFactorCertificates_bases]
    exact phi41GroupedFactorBases_pairwise
  · exact phi41CertificateBase_explicit_bound

end Submission.Helpers
