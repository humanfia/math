import Submission.TensorMultiplicityRow00
import Submission.TensorMultiplicityRow01
import Submission.TensorMultiplicityRow02
import Submission.TensorMultiplicityRow03
import Submission.TensorMultiplicityRow04
import Submission.TensorMultiplicityRow05
import Submission.TensorMultiplicityRow06
import Submission.TensorMultiplicityRow07
import Submission.TensorMultiplicityRow08
import Submission.TensorMultiplicityRow09
import Submission.TensorMultiplicityRow10
import Submission.TensorMultiplicityRow11
import Submission.TensorMultiplicityRow12
import Submission.TensorMultiplicityRow13
import Submission.TensorMultiplicityRow14
import Submission.TensorMultiplicityRow15
import Submission.TensorMultiplicityRow16
import Submission.TensorMultiplicityRow17
import Submission.TensorMultiplicityRow18
import Submission.TensorMultiplicityRow19
import Submission.TensorMultiplicityRow20
import Submission.TensorMultiplicityRow21
import Submission.TensorMultiplicityRow22
import Submission.TensorMultiplicityRow23
import Submission.TensorMultiplicityRow24
import Submission.TensorMultiplicityRow25
import Submission.TensorMultiplicityRow26
import Submission.TensorMultiplicityRow27
import Submission.TensorMultiplicityRow28
import Submission.TensorMultiplicityRow29
import Submission.TensorMultiplicityRow30
import Submission.TensorMultiplicityRow31
import Submission.TensorMultiplicityRow32
import Submission.TensorMultiplicityRow33
import Submission.TensorMultiplicityRow34
import Submission.TensorMultiplicityRow35
import Submission.TensorMultiplicityRow36
import Submission.TensorMultiplicityRow37
import Submission.TensorMultiplicityRow38
import Submission.TensorMultiplicityRow39

namespace Submission.TensorMultiplicityCertificate

open Submission.TensorCharacterConvolution
open Submission.TensorRecurrenceData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem tensorMultiplicity_candidate (d : Fin 40) :
    tensorMultiplicity (label d) = expected[d.val]! := by
  fin_cases d
  · exact row_00
  · exact row_01
  · exact row_02
  · exact row_03
  · exact row_04
  · exact row_05
  · exact row_06
  · exact row_07
  · exact row_08
  · exact row_09
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_28
  · exact row_29
  · exact row_30
  · exact row_31
  · exact row_32
  · exact row_33
  · exact row_34
  · exact row_35
  · exact row_36
  · exact row_37
  · exact row_38
  · exact row_39

theorem expected_eq_recurrenceData :
    expected.map (fun n => (n : Int)) = expectedTensorMultiplicities := by
  decide

end Submission.TensorMultiplicityCertificate
