import Submission.QFinalGroupedBatch00Code09

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41GroupedPrincipalCodesFromSeeds00_eq
    (localIndex : Fin phi41GroupedBatchSize) :
    let codes := phi41GroupedPrincipalCodesFromSeedsAt
      0 phi41GroupedPowerSeeds00
        phi41GroupedExpandedPowerSeeds00 localIndex
    codes.1 = codes.2 := by
  fin_cases localIndex
  · simpa using phi41GroupedPrincipalCodesFromSeeds00_00_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds00_01_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds00_02_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds00_03_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds00_04_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds00_05_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds00_06_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds00_07_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds00_08_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds00_09_eq

def phi41GroupedFactorCertificates00 :
    List Phi41FactorCertificate :=
  List.ofFn fun localIndex : Fin phi41GroupedBatchSize =>
    phi41GroupedFactorCertificateAt
      0 phi41GroupedPowerSeeds00
      phi41GroupedExpandedPowerSeeds00
      phi41GroupedPowerSeeds00_eq
      phi41GroupedExpandedPowerSeeds00_eq
      phi41GroupedPrincipalCodesFromSeeds00_eq
      localIndex

end Submission.Helpers
