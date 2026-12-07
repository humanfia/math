import Submission.Escalator.ThreeSquaresLeaves
import Submission.Escalator.OneTwoFourLeaves
import Submission.Escalator.EasyOrthogonalLeaves
import Submission.Escalator.OddParentLeaves
import Submission.Escalator.SixScaledParentLeaves
import Submission.Escalator.RegularTernaryObstructions
import Submission.Escalator.ExceptionalLeaves

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

set_option maxRecDepth 10000

def certifiedTernaryCertificates : List TernaryEscalatorCertificate :=
  (oneOneOneCertificates ++ oneTwoTwoCertificates ++ oneOneTwoCertificates ++
    oneTwoFourCertificates ++ easyOrthogonalTernaryCertificates ++
    oddParentTernaryCertificates ++ sixScaledTernaryCertificates).eraseDups

theorem certifiedTernaryCertificates_length : certifiedTernaryCertificates.length = 150 := by
  decide

theorem certifiedTernaryCertificates_nonexceptional :
    certifiedTernaryCertificates.Forall (· ∈ nonexceptionalTernaryCertificates) := by
  decide

theorem certifiedTernaryCertificates_universal :
    certifiedTernaryCertificates.Forall
      (fun certificate => IsUniversal certificate.quaternaryForm) := by
  have hall :
      (oneOneOneCertificates ++ oneTwoTwoCertificates ++ oneOneTwoCertificates ++
        oneTwoFourCertificates ++ easyOrthogonalTernaryCertificates ++
        oddParentTernaryCertificates ++ sixScaledTernaryCertificates).Forall
          (fun certificate => IsUniversal certificate.quaternaryForm) := by
    have h₁ := List.forall_append.mpr
      ⟨oneOneOneCertificates_universal, oneTwoTwoCertificates_universal⟩
    have h₂ := List.forall_append.mpr ⟨h₁, oneOneTwoCertificates_universal⟩
    have h₃ := List.forall_append.mpr ⟨h₂, oneTwoFourCertificates_universal⟩
    have h₄ := List.forall_append.mpr ⟨h₃, easyOrthogonalTernaryCertificates_universal⟩
    have h₅ := List.forall_append.mpr ⟨h₄, oddParentTernaryCertificates_universal⟩
    exact List.forall_append.mpr ⟨h₅, sixScaledTernaryCertificates_universal⟩
  rw [certifiedTernaryCertificates, List.forall_iff_forall_mem]
  intro certificate hcertificate
  rw [List.forall_iff_forall_mem] at hall
  exact hall certificate (List.mem_eraseDups.mp hcertificate)

def remainingTernaryCertificates : List TernaryEscalatorCertificate :=
  nonexceptionalTernaryCertificates.filter (· ∉ certifiedTernaryCertificates)

theorem remainingTernaryCertificates_length : remainingTernaryCertificates.length = 51 := by
  decide

def oneOneThreeTernaryCertificates : List TernaryEscalatorCertificate :=
  [ ⟨17, 1, 3, 6, 2, 0, 0⟩,
    ⟨18, 1, 3, 6, 0, 0, 0⟩,
    ⟨8, 1, 3, 3, 2, 0, 0⟩,
    ⟨9, 1, 3, 3, 0, 0, 0⟩,
    ⟨11, 1, 3, 4, 2, 0, 0⟩,
    ⟨12, 1, 3, 4, 0, 0, 0⟩,
    ⟨14, 1, 3, 5, 2, 0, 0⟩,
    ⟨15, 1, 3, 5, 0, 0, 0⟩ ]

def sevenAdicTernaryCertificates : List TernaryEscalatorCertificate :=
  [ ⟨49, 2, 4, 7, 0, 0, 2⟩,
    ⟨17, 2, 3, 4, 0, 2, 2⟩,
    ⟨34, 2, 4, 6, 4, 0, 2⟩,
    ⟨35, 2, 4, 5, 0, 0, 2⟩,
    ⟨38, 2, 4, 6, 0, 2, 2⟩,
    ⟨40, 2, 4, 6, 2, 0, 2⟩,
    ⟨41, 2, 4, 7, 4, 0, 2⟩,
    ⟨42, 2, 4, 6, 0, 0, 2⟩,
    ⟨24, 2, 4, 4, 0, 2, 2⟩,
    ⟨45, 2, 4, 7, 0, 2, 2⟩,
    ⟨47, 2, 4, 7, 2, 0, 2⟩ ]

def tableTwoExceptionalTernaryCertificates : List TernaryEscalatorCertificate :=
  [ ⟨8, 2, 2, 3, 2, 2, 0⟩,
    ⟨24, 2, 2, 7, 2, 2, 0⟩,
    ⟨96, 2, 4, 13, 4, 0, 0⟩ ]

def fiveAdicTernaryCertificates : List TernaryEscalatorCertificate :=
  remainingTernaryCertificates.filter
    (· ∉ oneOneThreeTernaryCertificates ++ sevenAdicTernaryCertificates ++
      tableTwoExceptionalTernaryCertificates)

theorem oneOneThreeTernaryCertificates_length :
    oneOneThreeTernaryCertificates.length = 8 := by
  rfl

theorem sevenAdicTernaryCertificates_length :
    sevenAdicTernaryCertificates.length = 11 := by
  rfl

theorem fiveAdicTernaryCertificates_length :
    fiveAdicTernaryCertificates.length = 29 := by
  decide

theorem tableTwoExceptionalTernaryCertificates_length :
    tableTwoExceptionalTernaryCertificates.length = 3 := by
  rfl

theorem remainingTernaryCertificates_partition :
    (oneOneThreeTernaryCertificates ++ sevenAdicTernaryCertificates ++
      fiveAdicTernaryCertificates ++ tableTwoExceptionalTernaryCertificates).toFinset =
        remainingTernaryCertificates.toFinset := by
  decide

theorem remainingTernaryCertificates_partition_nodup :
    (oneOneThreeTernaryCertificates ++ sevenAdicTernaryCertificates ++
      fiveAdicTernaryCertificates ++ tableTwoExceptionalTernaryCertificates).Nodup := by
  decide

theorem remainingTernaryCertificates_universal_of_partition
    (honeOneThree : oneOneThreeTernaryCertificates.Forall
      (fun certificate => IsUniversal certificate.quaternaryForm))
    (hsevenAdic : sevenAdicTernaryCertificates.Forall
      (fun certificate => IsUniversal certificate.quaternaryForm))
    (hfiveAdic : fiveAdicTernaryCertificates.Forall
      (fun certificate => IsUniversal certificate.quaternaryForm))
    (htableTwo : tableTwoExceptionalTernaryCertificates.Forall
      (fun certificate => IsUniversal certificate.quaternaryForm)) :
    remainingTernaryCertificates.Forall
      (fun certificate => IsUniversal certificate.quaternaryForm) := by
  rw [List.forall_iff_forall_mem] at honeOneThree hsevenAdic hfiveAdic htableTwo ⊢
  intro certificate hcertificate
  have hcombined : certificate ∈
      oneOneThreeTernaryCertificates ++ sevenAdicTernaryCertificates ++
        fiveAdicTernaryCertificates ++ tableTwoExceptionalTernaryCertificates := by
    rw [← List.mem_toFinset, remainingTernaryCertificates_partition, List.mem_toFinset]
    exact hcertificate
  rcases List.mem_append.mp hcombined with hfirstThree | htableTwoMem
  rcases List.mem_append.mp hfirstThree with hfirstTwo | hfiveAdicMem
  rcases List.mem_append.mp hfirstTwo with honeOneThreeMem | hsevenAdicMem
  · exact honeOneThree certificate honeOneThreeMem
  · exact hsevenAdic certificate hsevenAdicMem
  · exact hfiveAdic certificate hfiveAdicMem
  · exact htableTwo certificate htableTwoMem

theorem nonexceptionalTernaryCertificates_universal_of_remaining
    (hremaining : remainingTernaryCertificates.Forall
      (fun certificate => IsUniversal certificate.quaternaryForm)) :
    ∀ certificate ∈ nonexceptionalTernaryCertificates,
      IsUniversal certificate.quaternaryForm := by
  intro certificate hcertificate
  by_cases hcertified : certificate ∈ certifiedTernaryCertificates
  · have hcertifiedUniversal := certifiedTernaryCertificates_universal
    rw [List.forall_iff_forall_mem] at hcertifiedUniversal
    exact hcertifiedUniversal certificate hcertified
  · rw [List.forall_iff_forall_mem] at hremaining
    exact hremaining certificate
      (List.mem_filter.mpr ⟨hcertificate, decide_eq_true hcertified⟩)

end Submission.Escalator
