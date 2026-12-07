import Submission.QFinalGroupedBatch04Code09

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41GroupedPrincipalCodesFromSeeds04_eq
    (localIndex : Fin phi41GroupedBatchSize) :
    let codes := phi41GroupedPrincipalCodesFromSeedsAt
      4 phi41GroupedPowerSeeds04
        phi41GroupedExpandedPowerSeeds04 localIndex
    codes.1 = codes.2 := by
  fin_cases localIndex
  · simpa using phi41GroupedPrincipalCodesFromSeeds04_00_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds04_01_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds04_02_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds04_03_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds04_04_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds04_05_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds04_06_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds04_07_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds04_08_eq
  · simpa using phi41GroupedPrincipalCodesFromSeeds04_09_eq

def phi41GroupedFactorCertificates04 :
    List Phi41FactorCertificate :=
  List.ofFn fun localIndex : Fin phi41GroupedBatchSize =>
    phi41GroupedFactorCertificateAt
      4 phi41GroupedPowerSeeds04
      phi41GroupedExpandedPowerSeeds04
      phi41GroupedPowerSeeds04_eq
      phi41GroupedExpandedPowerSeeds04_eq
      phi41GroupedPrincipalCodesFromSeeds04_eq
      localIndex

end Submission.Helpers
