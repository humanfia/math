import Submission.E8RecurrenceRow0
import Submission.E8RecurrenceRow1
import Submission.E8RecurrenceRow2
import Submission.E8RecurrenceRow3
import Submission.E8RecurrenceRow4
import Submission.E8RecurrenceRow5
import Submission.E8RecurrenceRow6
import Submission.E8RecurrenceRow7
import Submission.E8RecurrenceRow8
import Submission.E8RecurrenceRow9

namespace Submission.E8RecurrenceCertificate

theorem rhsRow_eq_expected (d : Fin 10) : rhsRow d = expectedRow d := by
  fin_cases d
  · exact row_zero
  · exact row_one
  · exact row_two
  · exact row_three
  · exact row_four
  · exact row_five
  · exact row_six
  · exact row_seven
  · exact row_eight
  · exact row_nine

end Submission.E8RecurrenceCertificate
