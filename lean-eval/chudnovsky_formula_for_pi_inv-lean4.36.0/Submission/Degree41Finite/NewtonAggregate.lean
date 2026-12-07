import Submission.Degree41Finite.Newton

set_option warningAsError false

namespace Degree41Finite

theorem newton_recurrence
    (k : Nat) (hk0 : 0 < k) (hk41 : k ≤ 41)
    (n : Fin cutoff) :
    newtonEquation k n := by
  interval_cases k
  · exact newton01_recurrence n
  · exact newton02_recurrence n
  · exact newton03_recurrence n
  · exact newton04_recurrence n
  · exact newton05_recurrence n
  · exact newton06_recurrence n
  · exact newton07_recurrence n
  · exact newton08_recurrence n
  · exact newton09_recurrence n
  · exact newton10_recurrence n
  · exact newton11_recurrence n
  · exact newton12_recurrence n
  · exact newton13_recurrence n
  · exact newton14_recurrence n
  · exact newton15_recurrence n
  · exact newton16_recurrence n
  · exact newton17_recurrence n
  · exact newton18_recurrence n
  · exact newton19_recurrence n
  · exact newton20_recurrence n
  · exact newton21_recurrence n
  · exact newton22_recurrence n
  · exact newton23_recurrence n
  · exact newton24_recurrence n
  · exact newton25_recurrence n
  · exact newton26_recurrence n
  · exact newton27_recurrence n
  · exact newton28_recurrence n
  · exact newton29_recurrence n
  · exact newton30_recurrence n
  · exact newton31_recurrence n
  · exact newton32_recurrence n
  · exact newton33_recurrence n
  · exact newton34_recurrence n
  · exact newton35_recurrence n
  · exact newton36_recurrence n
  · exact newton37_recurrence n
  · exact newton38_recurrence n
  · exact newton39_recurrence n
  · exact newton40_recurrence n
  · exact newton41_recurrence n

end Degree41Finite
