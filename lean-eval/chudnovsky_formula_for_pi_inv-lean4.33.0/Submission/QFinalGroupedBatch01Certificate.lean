import Submission.QFinalGroupedBatch01Code09

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41GroupedPrincipalCodesFromSeeds01_eq
    (localIndex : Fin phi41GroupedBatchSize) :
    let codes := phi41GroupedPrincipalCodesFromSeedsAt
      1 phi41GroupedPowerSeeds01
        phi41GroupedExpandedPowerSeeds01 localIndex
    codes.1 = codes.2 := by
  fin_cases localIndex
  · simpa using phi41GroupedPrincipalCodesFromSeeds01_00_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds01_01_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds01_02_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds01_03_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds01_04_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds01_05_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds01_06_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds01_07_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds01_08_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds01_09_eq

def phi41GroupedFactorCertificates01 :
    List Phi41FactorCertificate :=
  List.ofFn fun localIndex : Fin phi41GroupedBatchSize =>
    phi41GroupedFactorCertificateAt
      1 phi41GroupedPowerSeeds01
      phi41GroupedExpandedPowerSeeds01
      phi41GroupedPowerSeeds01_eq
      phi41GroupedExpandedPowerSeeds01_eq
      phi41GroupedPrincipalCodesFromSeeds01_eq
      localIndex

end Submission.Helpers
