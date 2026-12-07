import Submission.QFinalGroupedBatch03Code09

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41GroupedPrincipalCodesFromSeeds03_eq
    (localIndex : Fin phi41GroupedBatchSize) :
    let codes := phi41GroupedPrincipalCodesFromSeedsAt
      3 phi41GroupedPowerSeeds03
        phi41GroupedExpandedPowerSeeds03 localIndex
    codes.1 = codes.2 := by
  fin_cases localIndex
  · simpa using phi41GroupedPrincipalCodesFromSeeds03_00_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds03_01_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds03_02_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds03_03_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds03_04_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds03_05_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds03_06_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds03_07_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds03_08_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds03_09_eq

def phi41GroupedFactorCertificates03 :
    List Phi41FactorCertificate :=
  List.ofFn fun localIndex : Fin phi41GroupedBatchSize =>
    phi41GroupedFactorCertificateAt
      3 phi41GroupedPowerSeeds03
      phi41GroupedExpandedPowerSeeds03
      phi41GroupedPowerSeeds03_eq
      phi41GroupedExpandedPowerSeeds03_eq
      phi41GroupedPrincipalCodesFromSeeds03_eq
      localIndex

end Submission.Helpers
