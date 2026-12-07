import Submission.QFinalGroupedBatch05Code09

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41GroupedPrincipalCodesFromSeeds05_eq
    (localIndex : Fin phi41GroupedBatchSize) :
    let codes := phi41GroupedPrincipalCodesFromSeedsAt
      5 phi41GroupedPowerSeeds05
        phi41GroupedExpandedPowerSeeds05 localIndex
    codes.1 = codes.2 := by
  fin_cases localIndex
  · simpa using phi41GroupedPrincipalCodesFromSeeds05_00_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds05_01_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds05_02_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds05_03_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds05_04_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds05_05_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds05_06_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds05_07_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds05_08_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds05_09_eq

def phi41GroupedFactorCertificates05 :
    List Phi41FactorCertificate :=
  List.ofFn fun localIndex : Fin phi41GroupedBatchSize =>
    phi41GroupedFactorCertificateAt
      5 phi41GroupedPowerSeeds05
      phi41GroupedExpandedPowerSeeds05
      phi41GroupedPowerSeeds05_eq
      phi41GroupedExpandedPowerSeeds05_eq
      phi41GroupedPrincipalCodesFromSeeds05_eq
      localIndex

end Submission.Helpers
