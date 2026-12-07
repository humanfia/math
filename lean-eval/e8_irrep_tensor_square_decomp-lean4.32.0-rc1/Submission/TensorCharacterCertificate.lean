import Submission.TensorCharacterCertificateRow00
import Submission.TensorCharacterCertificateRow01
import Submission.TensorCharacterCertificateRow02
import Submission.TensorCharacterCertificateRow03
import Submission.TensorCharacterCertificateRow04
import Submission.TensorCharacterCertificateRow05
import Submission.TensorCharacterCertificateRow06
import Submission.TensorCharacterCertificateRow07
import Submission.TensorCharacterCertificateRow08
import Submission.TensorCharacterCertificateRow09
import Submission.TensorCharacterCertificateRow10
import Submission.TensorCharacterCertificateRow11
import Submission.TensorCharacterCertificateRow12
import Submission.TensorCharacterCertificateRow13
import Submission.TensorCharacterCertificateRow14
import Submission.TensorCharacterCertificateRow15
import Submission.TensorCharacterCertificateRow16
import Submission.TensorCharacterCertificateRow17
import Submission.TensorCharacterCertificateRow18
import Submission.TensorCharacterCertificateRow19
import Submission.TensorCharacterCertificateRow20
import Submission.TensorCharacterCertificateRow21
import Submission.TensorCharacterCertificateRow22
import Submission.TensorCharacterCertificateRow23
import Submission.TensorCharacterCertificateRow24
import Submission.TensorCharacterCertificateRow25
import Submission.TensorCharacterCertificateRow26
import Submission.TensorCharacterCertificateRow27
import Submission.TensorCharacterCertificateRow28
import Submission.TensorCharacterCertificateRow29
import Submission.TensorCharacterCertificateRow30
import Submission.TensorCharacterCertificateRow31
import Submission.TensorCharacterCertificateRow32
import Submission.TensorCharacterCertificateRow33
import Submission.TensorCharacterCertificateRow34
import Submission.TensorCharacterCertificateRow35
import Submission.TensorCharacterCertificateRow36
import Submission.TensorCharacterCertificateRow37
import Submission.TensorCharacterCertificateRow38
import Submission.TensorCharacterCertificateRow39
import Submission.TensorCoefficientCertificate
import Submission.TensorSimpleLabel

namespace Submission.TensorCharacterCertificate

open LieModule
open Submission.TensorRecurrenceData
open Submission.TensorHighestWeights

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem recurrence_table (h : Fin 40) : RecurrenceStatement h := by
  fin_cases h
  · exact recurrence_00
  · exact recurrence_01
  · exact recurrence_02
  · exact recurrence_03
  · exact recurrence_04
  · exact recurrence_05
  · exact recurrence_06
  · exact recurrence_07
  · exact recurrence_08
  · exact recurrence_09
  · exact recurrence_10
  · exact recurrence_11
  · exact recurrence_12
  · exact recurrence_13
  · exact recurrence_14
  · exact recurrence_15
  · exact recurrence_16
  · exact recurrence_17
  · exact recurrence_18
  · exact recurrence_19
  · exact recurrence_20
  · exact recurrence_21
  · exact recurrence_22
  · exact recurrence_23
  · exact recurrence_24
  · exact recurrence_25
  · exact recurrence_26
  · exact recurrence_27
  · exact recurrence_28
  · exact recurrence_29
  · exact recurrence_30
  · exact recurrence_31
  · exact recurrence_32
  · exact recurrence_33
  · exact recurrence_34
  · exact recurrence_35
  · exact recurrence_36
  · exact recurrence_37
  · exact recurrence_38
  · exact recurrence_39

theorem boundary_table (h : Fin 40) : BoundaryStatement h := by
  fin_cases h
  · exact boundary_00
  · exact boundary_01
  · exact boundary_02
  · exact boundary_03
  · exact boundary_04
  · exact boundary_05
  · exact boundary_06
  · exact boundary_07
  · exact boundary_08
  · exact boundary_09
  · exact boundary_10
  · exact boundary_11
  · exact boundary_12
  · exact boundary_13
  · exact boundary_14
  · exact boundary_15
  · exact boundary_16
  · exact boundary_17
  · exact boundary_18
  · exact boundary_19
  · exact boundary_20
  · exact boundary_21
  · exact boundary_22
  · exact boundary_23
  · exact boundary_24
  · exact boundary_25
  · exact boundary_26
  · exact boundary_27
  · exact boundary_28
  · exact boundary_29
  · exact boundary_30
  · exact boundary_31
  · exact boundary_32
  · exact boundary_33
  · exact boundary_34
  · exact boundary_35
  · exact boundary_36
  · exact boundary_37
  · exact boundary_38
  · exact boundary_39

theorem reconstruction : ReconstructionStatement :=
  of_decide_eq_true (by with_unfolding_all rfl)

theorem coefficient_eq_value (d j : Fin 40) :
    TensorCoefficientCertificate.coefficient d j = coefficientValue d j := by
  simpa [coefficientValue] using
    TensorCoefficientCertificate.coefficient_eq_table d j

theorem character_satisfies_recurrence (h : Fin 40) :
    TensorCharacterUniqueness.SatisfiesRecurrence h (characterValue h) := by
  intro d
  simpa only [coefficient_eq_value] using recurrence_table h d

theorem character_has_highest_boundary (h : Fin 40) :
    TensorCharacterUniqueness.HasHighestBoundary h (characterValue h) :=
  boundary_table h

noncomputable def simpleMultiplicity
    (S : LieSubmodule ℂ TensorSimpleLabel.L TensorSimpleLabel.T)
    (d : Fin 40) : Int :=
  E8FreudenthalFormula.multiplicity (M := S) (candidateWeight d)

theorem simple_character_eq
    (S : LieSubmodule ℂ TensorSimpleLabel.L TensorSimpleLabel.T)
    (irreducible : LieModule.IsIrreducible ℂ TensorSimpleLabel.L S) :
    simpleMultiplicity S =
      characterValue (TensorSimpleLabel.datum S irreducible).label := by
  let q := TensorSimpleLabel.datum S irreducible
  apply TensorCharacterUniqueness.eq_of_recurrence_of_boundary q.label
  · intro d
    simpa [simpleMultiplicity, q] using
      TensorSimpleLabel.character_recurrence S irreducible d
  · exact character_satisfies_recurrence q.label
  · simpa [simpleMultiplicity, q] using
      TensorSimpleLabel.character_highest_boundary S irreducible
  · exact character_has_highest_boundary q.label

end

end Submission.TensorCharacterCertificate
