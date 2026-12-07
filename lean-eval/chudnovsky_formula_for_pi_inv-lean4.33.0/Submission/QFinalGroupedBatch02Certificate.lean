import Submission.QFinalGroupedBatch02Code09

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41GroupedPrincipalCodesFromSeeds02_eq
    (localIndex : Fin phi41GroupedBatchSize) :
    let codes := phi41GroupedPrincipalCodesFromSeedsAt
      2 phi41GroupedPowerSeeds02
        phi41GroupedExpandedPowerSeeds02 localIndex
    codes.1 = codes.2 := by
  fin_cases localIndex
  · simpa using phi41GroupedPrincipalCodesFromSeeds02_00_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds02_01_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds02_02_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds02_03_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds02_04_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds02_05_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds02_06_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds02_07_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds02_08_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds02_09_eq

def phi41GroupedFactorCertificates02 :
    List Phi41FactorCertificate :=
  List.ofFn fun localIndex : Fin phi41GroupedBatchSize =>
    phi41GroupedFactorCertificateAt
      2 phi41GroupedPowerSeeds02
      phi41GroupedExpandedPowerSeeds02
      phi41GroupedPowerSeeds02_eq
      phi41GroupedExpandedPowerSeeds02_eq
      phi41GroupedPrincipalCodesFromSeeds02_eq
      localIndex

end Submission.Helpers
