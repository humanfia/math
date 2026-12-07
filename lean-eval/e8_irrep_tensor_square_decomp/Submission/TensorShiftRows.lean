import Submission.TensorShiftRow00
import Submission.TensorShiftRow01
import Submission.TensorShiftRow02
import Submission.TensorShiftRow03
import Submission.TensorShiftRow04
import Submission.TensorShiftRow05
import Submission.TensorShiftRow06
import Submission.TensorShiftRow07
import Submission.TensorShiftRow08
import Submission.TensorShiftRow09
import Submission.TensorShiftRow10
import Submission.TensorShiftRow11
import Submission.TensorShiftRow12
import Submission.TensorShiftRow13
import Submission.TensorShiftRow14
import Submission.TensorShiftRow15
import Submission.TensorShiftRow16
import Submission.TensorShiftRow17
import Submission.TensorShiftRow18
import Submission.TensorShiftRow19
import Submission.TensorShiftRow20
import Submission.TensorShiftRow21
import Submission.TensorShiftRow22
import Submission.TensorShiftRow23
import Submission.TensorShiftRow24
import Submission.TensorShiftRow25
import Submission.TensorShiftRow26
import Submission.TensorShiftRow27
import Submission.TensorShiftRow28
import Submission.TensorShiftRow29
import Submission.TensorShiftRow30
import Submission.TensorShiftRow31
import Submission.TensorShiftRow32
import Submission.TensorShiftRow33
import Submission.TensorShiftRow34
import Submission.TensorShiftRow35
import Submission.TensorShiftRow36
import Submission.TensorShiftRow37
import Submission.TensorShiftRow38
import Submission.TensorShiftRow39

namespace Submission.TensorShiftCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem shifted_certificate (d : Fin 40) : ShiftedStatement d := by
  fin_cases d
  · exact shifted_00
  · exact shifted_01
  · exact shifted_02
  · exact shifted_03
  · exact shifted_04
  · exact shifted_05
  · exact shifted_06
  · exact shifted_07
  · exact shifted_08
  · exact shifted_09
  · exact shifted_10
  · exact shifted_11
  · exact shifted_12
  · exact shifted_13
  · exact shifted_14
  · exact shifted_15
  · exact shifted_16
  · exact shifted_17
  · exact shifted_18
  · exact shifted_19
  · exact shifted_20
  · exact shifted_21
  · exact shifted_22
  · exact shifted_23
  · exact shifted_24
  · exact shifted_25
  · exact shifted_26
  · exact shifted_27
  · exact shifted_28
  · exact shifted_29
  · exact shifted_30
  · exact shifted_31
  · exact shifted_32
  · exact shifted_33
  · exact shifted_34
  · exact shifted_35
  · exact shifted_36
  · exact shifted_37
  · exact shifted_38
  · exact shifted_39

end Submission.TensorShiftCertificate
