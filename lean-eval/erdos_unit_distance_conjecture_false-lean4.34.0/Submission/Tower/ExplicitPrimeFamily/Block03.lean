import Mathlib.Tactic.NormNum.Prime

namespace Submission.Tower.ExplicitPrimeFamily.Block03

def values : List ℕ :=
[  4519, 4549, 4561, 4567, 4591, 4597, 4603, 4621, 4639, 4651,
  4657, 4663, 4723, 4729, 4759, 4783, 4789, 4801, 4813, 4831,
  4861, 4903, 4909, 4933, 4951, 4957, 4969, 4987, 4993, 4999,
  5011, 5023, 5059, 5077, 5101, 5107, 5113, 5119, 5167, 5179,
  5197, 5209, 5227, 5233, 5281, 5323, 5347, 5407, 5413, 5419,
  5431, 5437, 5443, 5449, 5479, 5503, 5521, 5527, 5557, 5563,
  5569, 5581, 5623, 5641, 5647, 5653, 5659, 5683, 5689, 5701,
  5737, 5743, 5749, 5779, 5791, 5821, 5827, 5839, 5851, 5857,
  5869, 5881, 5923, 5953, 6007, 6037, 6043, 6067, 6073, 6079,
  6091, 6121, 6133, 6151, 6163, 6199, 6211, 6217, 6229, 6247]

theorem length : values.length = 100 := by rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem certified :
    ∀ p ∈ values, p.Prime ∧ p % 3 = 1 := by
  norm_num (config := { maxSteps := 100000 }) [values]

end Submission.Tower.ExplicitPrimeFamily.Block03
