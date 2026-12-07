import Submission.QFinalGroupedBatchBase41
import Mathlib.Data.List.GetD

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41GroupedCertificateFactorsBatch_eq
    (batchIndex : Nat) :
    (phi41GroupedFactorBasesBatch batchIndex).map
        phi41CertificateFactor =
      phi41GroupedFactorModuliBatch batchIndex := by
  unfold phi41GroupedFactorBasesBatch
    phi41GroupedFactorModuliBatch
  rw [List.map_take, List.map_drop,
    phi41GroupedCertificateFactors_eq]

abbrev phi41GroupedDefaultModulus : Nat :=
  phi41CertificateFactor 0

def phi41GroupedFactorBaseAt
    (batchIndex localIndex : Nat) : Nat :=
  (phi41GroupedFactorBasesBatch batchIndex).getD
    localIndex 0

def phi41GroupedFactorModulusAt
    (batchIndex localIndex : Nat) : Nat :=
  (phi41GroupedFactorModuliBatch batchIndex).getD
    localIndex phi41GroupedDefaultModulus

theorem phi41GroupedCertificateFactorAt_eq
    (batchIndex localIndex : Nat) :
    phi41CertificateFactor
        (phi41GroupedFactorBaseAt batchIndex localIndex) =
      phi41GroupedFactorModulusAt batchIndex localIndex := by
  have h := congrArg
    (fun values =>
      values.getD localIndex phi41GroupedDefaultModulus)
    (phi41GroupedCertificateFactorsBatch_eq batchIndex)
  simpa [phi41GroupedFactorBaseAt,
    phi41GroupedFactorModulusAt, List.getD_map] using h

def phi41GroupedPowerSeedAt
    (powerSeeds : List Nat) (localIndex : Nat) : Nat :=
  powerSeeds.getD localIndex
    (phi41PowerSeed phi41GroupedDefaultModulus)

def phi41GroupedExpandedPowerSeedAt
    (expandedPowerSeeds : List Nat)
    (localIndex : Nat) : Nat :=
  expandedPowerSeeds.getD localIndex
    (phi41ExpandedPowerSeed phi41GroupedDefaultModulus)

theorem phi41GroupedPowerSeedAt_eq
    (batchIndex : Nat) (powerSeeds : List Nat)
    (hpower :
      phi41GroupedPowerSeedsFor
          (phi41GroupedFactorModuliBatch batchIndex) =
        powerSeeds)
    (localIndex : Nat) :
    phi41PowerSeed
        (phi41GroupedFactorModulusAt batchIndex localIndex) =
      phi41GroupedPowerSeedAt powerSeeds localIndex := by
  have h := congrArg
    (fun values => values.getD localIndex
      (phi41PowerSeed phi41GroupedDefaultModulus))
    hpower
  simpa [phi41GroupedPowerSeedsFor,
    phi41GroupedFactorModulusAt,
    phi41GroupedPowerSeedAt, List.getD_map] using h

theorem phi41GroupedExpandedPowerSeedAt_eq
    (batchIndex : Nat) (expandedPowerSeeds : List Nat)
    (hexpanded :
      phi41GroupedExpandedPowerSeedsFor
          (phi41GroupedFactorModuliBatch batchIndex) =
        expandedPowerSeeds)
    (localIndex : Nat) :
    phi41ExpandedPowerSeed
        (phi41GroupedFactorModulusAt batchIndex localIndex) =
      phi41GroupedExpandedPowerSeedAt
        expandedPowerSeeds localIndex := by
  have h := congrArg
    (fun values => values.getD localIndex
      (phi41ExpandedPowerSeed phi41GroupedDefaultModulus))
    hexpanded
  simpa [phi41GroupedExpandedPowerSeedsFor,
    phi41GroupedFactorModulusAt,
    phi41GroupedExpandedPowerSeedAt, List.getD_map] using h

def phi41GroupedPrincipalCodesFromSeedsAt
    (batchIndex : Nat) (powerSeeds expandedPowerSeeds : List Nat)
    (localIndex : Nat) : Nat × Nat :=
  phi41PrincipalCodesFromSeeds
    (phi41GroupedFactorModulusAt batchIndex localIndex)
    (phi41GroupedPowerSeedAt powerSeeds localIndex)
    (phi41GroupedExpandedPowerSeedAt
      expandedPowerSeeds localIndex)

theorem phi41GroupedPrincipalCodesAt_eq
    (batchIndex : Nat) (powerSeeds expandedPowerSeeds : List Nat)
    (hpower :
      phi41GroupedPowerSeedsFor
          (phi41GroupedFactorModuliBatch batchIndex) =
        powerSeeds)
    (hexpanded :
      phi41GroupedExpandedPowerSeedsFor
          (phi41GroupedFactorModuliBatch batchIndex) =
        expandedPowerSeeds)
    (hcodes : ∀ localIndex : Fin phi41GroupedBatchSize,
      let codes := phi41GroupedPrincipalCodesFromSeedsAt
        batchIndex powerSeeds expandedPowerSeeds localIndex
      codes.1 = codes.2)
    (localIndex : Fin phi41GroupedBatchSize) :
    let codes := phi41PrincipalCodes
      (phi41GroupedFactorModulusAt batchIndex localIndex)
    codes.1 = codes.2 := by
  unfold phi41PrincipalCodes
  rw [phi41GroupedPowerSeedAt_eq
      batchIndex powerSeeds hpower localIndex,
    phi41GroupedExpandedPowerSeedAt_eq
      batchIndex expandedPowerSeeds hexpanded localIndex]
  exact hcodes localIndex

theorem phi41GroupedPrincipalCodeAt_eq
    (batchIndex : Nat) (powerSeeds expandedPowerSeeds : List Nat)
    (hpower :
      phi41GroupedPowerSeedsFor
          (phi41GroupedFactorModuliBatch batchIndex) =
        powerSeeds)
    (hexpanded :
      phi41GroupedExpandedPowerSeedsFor
          (phi41GroupedFactorModuliBatch batchIndex) =
        expandedPowerSeeds)
    (hcodes : ∀ localIndex : Fin phi41GroupedBatchSize,
      let codes := phi41GroupedPrincipalCodesFromSeedsAt
        batchIndex powerSeeds expandedPowerSeeds localIndex
      codes.1 = codes.2)
    (localIndex : Fin phi41GroupedBatchSize) :
    phi41PrincipalCode
        (phi41CertificateFactor
          (phi41GroupedFactorBaseAt batchIndex localIndex)) true =
      phi41PrincipalCode
        (phi41CertificateFactor
          (phi41GroupedFactorBaseAt batchIndex localIndex)) false := by
  rw [phi41GroupedCertificateFactorAt_eq]
  exact phi41PrincipalCode_eq_of_codes_eq _
    (phi41GroupedPrincipalCodesAt_eq
      batchIndex powerSeeds expandedPowerSeeds
      hpower hexpanded hcodes localIndex)

def phi41GroupedFactorCertificateAt
    (batchIndex : Nat) (powerSeeds expandedPowerSeeds : List Nat)
    (hpower :
      phi41GroupedPowerSeedsFor
          (phi41GroupedFactorModuliBatch batchIndex) =
        powerSeeds)
    (hexpanded :
      phi41GroupedExpandedPowerSeedsFor
          (phi41GroupedFactorModuliBatch batchIndex) =
        expandedPowerSeeds)
    (hcodes : ∀ localIndex : Fin phi41GroupedBatchSize,
      let codes := phi41GroupedPrincipalCodesFromSeedsAt
        batchIndex powerSeeds expandedPowerSeeds localIndex
      codes.1 = codes.2)
    (localIndex : Fin phi41GroupedBatchSize) :
    Phi41FactorCertificate :=
  ⟨phi41GroupedFactorBaseAt batchIndex localIndex,
    phi41GroupedPrincipalCodeAt_eq
      batchIndex powerSeeds expandedPowerSeeds
      hpower hexpanded hcodes localIndex⟩

end Submission.Helpers
