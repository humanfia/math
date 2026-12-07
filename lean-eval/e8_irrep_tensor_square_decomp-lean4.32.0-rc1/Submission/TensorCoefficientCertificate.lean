import Submission.TensorCoefficientRow00
import Submission.TensorCoefficientRow01
import Submission.TensorCoefficientRow02
import Submission.TensorCoefficientRow03
import Submission.TensorCoefficientRow04
import Submission.TensorCoefficientRow05
import Submission.TensorCoefficientRow06
import Submission.TensorCoefficientRow07
import Submission.TensorCoefficientRow08
import Submission.TensorCoefficientRow09
import Submission.TensorCoefficientRow10
import Submission.TensorCoefficientRow11
import Submission.TensorCoefficientRow12
import Submission.TensorCoefficientRow13
import Submission.TensorCoefficientRow14
import Submission.TensorCoefficientRow15
import Submission.TensorCoefficientRow16
import Submission.TensorCoefficientRow17
import Submission.TensorCoefficientRow18
import Submission.TensorCoefficientRow19
import Submission.TensorCoefficientRow20
import Submission.TensorCoefficientRow21
import Submission.TensorCoefficientRow22
import Submission.TensorCoefficientRow23
import Submission.TensorCoefficientRow24
import Submission.TensorCoefficientRow25
import Submission.TensorCoefficientRow26
import Submission.TensorCoefficientRow27
import Submission.TensorCoefficientRow28
import Submission.TensorCoefficientRow29
import Submission.TensorCoefficientRow30
import Submission.TensorCoefficientRow31
import Submission.TensorCoefficientRow32
import Submission.TensorCoefficientRow33
import Submission.TensorCoefficientRow34
import Submission.TensorCoefficientRow35
import Submission.TensorCoefficientRow36
import Submission.TensorCoefficientRow37
import Submission.TensorCoefficientRow38
import Submission.TensorCoefficientRow39

namespace Submission.TensorCoefficientCertificate

open Submission.TensorRecurrenceData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem row_eq (d : Fin 40) :
    coefficientRow d = recurrenceCoefficientMatrix[d.val]! := by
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

theorem coefficient_eq_table (d j : Fin 40) :
    coefficient d j =
      (recurrenceCoefficientMatrix[d.val]!)[j.val]! := by
  calc
    coefficient d j = (coefficientRow d)[j.val]! :=
      (coefficientRow_get d j).symm
    _ = (recurrenceCoefficientMatrix[d.val]!)[j.val]! :=
      congrArg (fun row : Array Int => row[j.val]!) (row_eq d)

theorem triangular (d j : Fin 40) (h : coefficient d j ≠ 0) :
    casimir d < casimir j := by
  have htable :
      (recurrenceCoefficientMatrix[d.val]!)[j.val]! ≠ 0 := by
    rwa [← coefficient_eq_table d j]
  fin_cases d
  · exact triangular_00 j htable
  · exact triangular_01 j htable
  · exact triangular_02 j htable
  · exact triangular_03 j htable
  · exact triangular_04 j htable
  · exact triangular_05 j htable
  · exact triangular_06 j htable
  · exact triangular_07 j htable
  · exact triangular_08 j htable
  · exact triangular_09 j htable
  · exact triangular_10 j htable
  · exact triangular_11 j htable
  · exact triangular_12 j htable
  · exact triangular_13 j htable
  · exact triangular_14 j htable
  · exact triangular_15 j htable
  · exact triangular_16 j htable
  · exact triangular_17 j htable
  · exact triangular_18 j htable
  · exact triangular_19 j htable
  · exact triangular_20 j htable
  · exact triangular_21 j htable
  · exact triangular_22 j htable
  · exact triangular_23 j htable
  · exact triangular_24 j htable
  · exact triangular_25 j htable
  · exact triangular_26 j htable
  · exact triangular_27 j htable
  · exact triangular_28 j htable
  · exact triangular_29 j htable
  · exact triangular_30 j htable
  · exact triangular_31 j htable
  · exact triangular_32 j htable
  · exact triangular_33 j htable
  · exact triangular_34 j htable
  · exact triangular_35 j htable
  · exact triangular_36 j htable
  · exact triangular_37 j htable
  · exact triangular_38 j htable
  · exact triangular_39 j htable

theorem casimir_le_340 (d : Fin 40) : casimir d ≤ 340 := by
  fin_cases d <;>
    norm_num [casimir, TensorSquareData.summands]

end Submission.TensorCoefficientCertificate
