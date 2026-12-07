import Submission.Round8
import Submission.Degree41Finite.Certificate

set_option warningAsError false

namespace Degree41Integration

theorem sourceRecords_eq_canonical :
    Degree41Finite.sourceRecords =
      Degree41Certificate.phi41Records := by
  decide +kernel

theorem records_eq_canonical :
    Degree41Finite.records =
      Degree41Certificate.phi41ExpandedRecords := by
  decide +kernel

def canonicalCandidateCoefficient (j n : Nat) : Int :=
  Degree41Certificate.phi41ExpandedRecords.foldl
    (fun acc r ↦
      if r.2.1 = j ∧ Degree41Finite.sourceExponent r ≤ n ∧
          41 ∣ n - Degree41Finite.sourceExponent r then
        acc + r.2.2 * Degree41Finite.powerCoefficient r.1
          ((n - Degree41Finite.sourceExponent r) / 41)
      else acc)
    0

theorem candidateCoefficient_eq_canonical (j n : Nat) :
    Degree41Finite.candidateCoefficient j n =
      canonicalCandidateCoefficient j n := by
  unfold Degree41Finite.candidateCoefficient canonicalCandidateCoefficient
  rw [records_eq_canonical]

theorem certificate_all (j : Fin 43) (n : Fin 141) :
    Degree41Finite.certificateEquation j n := by
  fin_cases j
  · exact Degree41Finite.certificate_00 n
  · exact Degree41Finite.certificate_01 n
  · exact Degree41Finite.certificate_02 n
  · exact Degree41Finite.certificate_03 n
  · exact Degree41Finite.certificate_04 n
  · exact Degree41Finite.certificate_05 n
  · exact Degree41Finite.certificate_06 n
  · exact Degree41Finite.certificate_07 n
  · exact Degree41Finite.certificate_08 n
  · exact Degree41Finite.certificate_09 n
  · exact Degree41Finite.certificate_10 n
  · exact Degree41Finite.certificate_11 n
  · exact Degree41Finite.certificate_12 n
  · exact Degree41Finite.certificate_13 n
  · exact Degree41Finite.certificate_14 n
  · exact Degree41Finite.certificate_15 n
  · exact Degree41Finite.certificate_16 n
  · exact Degree41Finite.certificate_17 n
  · exact Degree41Finite.certificate_18 n
  · exact Degree41Finite.certificate_19 n
  · exact Degree41Finite.certificate_20 n
  · exact Degree41Finite.certificate_21 n
  · exact Degree41Finite.certificate_22 n
  · exact Degree41Finite.certificate_23 n
  · exact Degree41Finite.certificate_24 n
  · exact Degree41Finite.certificate_25 n
  · exact Degree41Finite.certificate_26 n
  · exact Degree41Finite.certificate_27 n
  · exact Degree41Finite.certificate_28 n
  · exact Degree41Finite.certificate_29 n
  · exact Degree41Finite.certificate_30 n
  · exact Degree41Finite.certificate_31 n
  · exact Degree41Finite.certificate_32 n
  · exact Degree41Finite.certificate_33 n
  · exact Degree41Finite.certificate_34 n
  · exact Degree41Finite.certificate_35 n
  · exact Degree41Finite.certificate_36 n
  · exact Degree41Finite.certificate_37 n
  · exact Degree41Finite.certificate_38 n
  · exact Degree41Finite.certificate_39 n
  · exact Degree41Finite.certificate_40 n
  · exact Degree41Finite.certificate_41 n
  · exact Degree41Finite.certificate_42 n

theorem canonical_certificate_all (j : Fin 43) (n : Fin 141) :
    canonicalCandidateCoefficient j n =
      Degree41Finite.rootCoefficient j n := by
  rw [← candidateCoefficient_eq_canonical]
  exact certificate_all j n

end Degree41Integration
