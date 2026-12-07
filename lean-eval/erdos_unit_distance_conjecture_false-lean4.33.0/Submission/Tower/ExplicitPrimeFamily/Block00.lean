import Mathlib.Tactic.NormNum.Prime

namespace Submission.Tower.ExplicitPrimeFamily.Block00

def values : List ℕ :=
[  7, 13, 19, 31, 37, 43, 61, 67, 73, 79,
  97, 103, 109, 127, 139, 151, 157, 163, 181, 193,
  199, 211, 223, 229, 241, 271, 277, 283, 307, 313,
  331, 337, 349, 367, 373, 379, 397, 409, 421, 433,
  439, 457, 463, 487, 499, 523, 541, 547, 571, 577,
  601, 607, 613, 619, 631, 643, 661, 673, 691, 709,
  727, 733, 739, 751, 757, 769, 787, 811, 823, 829,
  853, 859, 877, 883, 907, 919, 937, 967, 991, 997,
  1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117,
  1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279]

theorem length : values.length = 100 := by rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem certified :
    ∀ p ∈ values, p.Prime ∧ p % 3 = 1 := by
  norm_num (config := { maxSteps := 100000 }) [values]

end Submission.Tower.ExplicitPrimeFamily.Block00
