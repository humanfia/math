import Submission.Escalator.Initial
import Submission.Escalator.ExceptionalSquarefreeLeaves

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

open Submission.Helpers

set_option maxRecDepth 10000

private theorem forall_representsSquarefreeNoncritical_of_forall_universal
    {certificates : List TernaryEscalatorCertificate}
    (hcertificates : certificates.Forall
      (fun certificate => IsUniversal certificate.quaternaryForm)) :
    certificates.Forall
      (fun certificate => RepresentsSquarefreeNoncritical certificate.quaternaryForm) := by
  rw [List.forall_iff_forall_mem] at hcertificates ⊢
  intro certificate hcertificate
  exact representsSquarefreeNoncritical_of_universal
    (hcertificates certificate hcertificate)


theorem certifiedTernaryCertificates_representsSquarefreeNoncritical :
    certifiedTernaryCertificates.Forall
      (fun certificate => RepresentsSquarefreeNoncritical certificate.quaternaryForm) :=
  forall_representsSquarefreeNoncritical_of_forall_universal
    certifiedTernaryCertificates_universal


theorem oneOneThreeTernaryCertificates_representsSquarefreeNoncritical
    (hregular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions) :
    oneOneThreeTernaryCertificates.Forall
      (fun certificate => RepresentsSquarefreeNoncritical certificate.quaternaryForm) :=
  forall_representsSquarefreeNoncritical_of_forall_universal
    (oneOneThreeTernaryCertificates_universal hregular)


theorem fiveAdicTernaryCertificates_representsSquarefreeNoncritical
    (hregular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions) :
    fiveAdicTernaryCertificates.Forall
      (fun certificate => RepresentsSquarefreeNoncritical certificate.quaternaryForm) :=
  forall_representsSquarefreeNoncritical_of_forall_universal
    (fiveAdicTernaryCertificates_universal hregular)


theorem remainingTernaryCertificates_representsSquarefreeNoncritical_of_partition
    (honeOneThree : oneOneThreeTernaryCertificates.Forall
      (fun certificate => RepresentsSquarefreeNoncritical certificate.quaternaryForm))
    (hsevenAdic : sevenAdicTernaryCertificates.Forall
      (fun certificate => RepresentsSquarefreeNoncritical certificate.quaternaryForm))
    (hfiveAdic : fiveAdicTernaryCertificates.Forall
      (fun certificate => RepresentsSquarefreeNoncritical certificate.quaternaryForm))
    (htableTwo : tableTwoExceptionalTernaryCertificates.Forall
      (fun certificate => RepresentsSquarefreeNoncritical certificate.quaternaryForm)) :
    remainingTernaryCertificates.Forall
      (fun certificate => RepresentsSquarefreeNoncritical certificate.quaternaryForm) := by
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


theorem nonexceptionalTernaryCertificates_representsSquarefreeNoncritical_of_remaining
    (hremaining : remainingTernaryCertificates.Forall
      (fun certificate => RepresentsSquarefreeNoncritical certificate.quaternaryForm)) :
    ∀ certificate ∈ nonexceptionalTernaryCertificates,
      RepresentsSquarefreeNoncritical certificate.quaternaryForm := by
  intro certificate hcertificate
  by_cases hcertified : certificate ∈ certifiedTernaryCertificates
  · have hcertifiedSemantic := certifiedTernaryCertificates_representsSquarefreeNoncritical
    rw [List.forall_iff_forall_mem] at hcertifiedSemantic
    exact hcertifiedSemantic certificate hcertified
  · rw [List.forall_iff_forall_mem] at hremaining
    exact hremaining certificate
      (List.mem_filter.mpr ⟨hcertificate, decide_eq_true hcertified⟩)


theorem universal_of_critical_and_remaining_squarefree_semantics {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (hcritical : ∀ k ∈ criticalValues, Represents Q k)
    (honeOneThreeRegular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions)
    (hsevenAdic : sevenAdicTernaryCertificates.Forall
      (fun certificate => RepresentsSquarefreeNoncritical certificate.quaternaryForm))
    (honeTwoFiveRegular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions)
    (htableTwo : tableTwoExceptionalTernaryCertificates.Forall
      (fun certificate => RepresentsSquarefreeNoncritical certificate.quaternaryForm)) :
    IsUniversal Q := by
  have hremaining := remainingTernaryCertificates_representsSquarefreeNoncritical_of_partition
    (oneOneThreeTernaryCertificates_representsSquarefreeNoncritical honeOneThreeRegular)
    hsevenAdic
    (fiveAdicTernaryCertificates_representsSquarefreeNoncritical honeTwoFiveRegular)
    htableTwo
  apply universal_of_critical_and_rankFour_squarefree_semantics hQ hcritical
  · exact nonexceptionalTernaryCertificates_representsSquarefreeNoncritical_of_remaining hremaining
  · exact exceptionalTernaryCertificates_representsSquarefreeNoncritical honeTwoFiveRegular

end Submission.Escalator
