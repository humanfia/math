import Submission.TensorRecurrenceData

namespace Submission.TensorCharacterCertificate

open Submission.TensorRecurrenceData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def characterValue (h d : Fin 40) : Int :=
  (simpleCharacterMatrix[h.val]!)[d.val]!

def coefficientValue (d j : Fin 40) : Int :=
  (recurrenceCoefficientMatrix[d.val]!)[j.val]!

abbrev RecurrenceStatement (h : Fin 40) : Prop :=
  ∀ d : Fin 40,
    ((casimir h : Int) - casimir d) * characterValue h d =
      ∑ j : Fin 40, characterValue h j * coefficientValue d j

abbrev BoundaryStatement (h : Fin 40) : Prop :=
  characterValue h h = 1 ∧
    ∀ d : Fin 40, d ≠ h → casimir h ≤ casimir d →
      characterValue h d = 0

abbrev ReconstructionStatement : Prop :=
  ∀ d : Fin 40,
    expectedTensorMultiplicities[d.val]! =
      ∑ h : Fin 40,
        (expectedHighestMultiplicity h : Int) * characterValue h d

end Submission.TensorCharacterCertificate
