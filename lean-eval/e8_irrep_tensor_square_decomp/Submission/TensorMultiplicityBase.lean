import Submission.TensorCharacterConvolution

namespace Submission.TensorMultiplicityCertificate

open Submission.TensorCharacterConvolution
open Submission.TensorRecurrenceData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def expected : Array Nat :=
  #[51093000, 56442, 20, 681674, 1476224, 6457248, 1130, 4, 100,
    56574, 306544, 306579, 133780, 98530929, 46, 26, 360, 134358,
    14, 1, 105, 3374, 2, 22922, 3264, 3121214, 112, 10, 681898,
    13097184, 6457787, 3304, 22932, 8868, 2, 26086074, 358, 175,
    1148, 8894]

abbrev RowStatement (d : Fin 40) : Prop :=
  tensorMultiplicity (label d) = expected[d.val]!

end Submission.TensorMultiplicityCertificate
