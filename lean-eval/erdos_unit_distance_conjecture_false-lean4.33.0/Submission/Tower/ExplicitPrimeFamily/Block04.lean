import Mathlib.Tactic.NormNum.Prime

namespace Submission.Tower.ExplicitPrimeFamily.Block04

def values : List ℕ :=
[  6271, 6277, 6301, 6337, 6343, 6361, 6367, 6373, 6379, 6397,
  6421, 6427, 6451, 6469, 6481, 6529, 6547, 6553, 6571, 6577,
  6607, 6619, 6637, 6661, 6673, 6679, 6691, 6703, 6709, 6733,
  6763, 6781, 6793, 6823, 6829, 6841, 6871, 6883, 6907, 6949,
  6961, 6967, 6991, 6997, 7027, 7039, 7057, 7069, 7129, 7159,
  7177, 7207, 7213, 7219, 7237, 7243, 7297, 7309, 7321, 7333,
  7351, 7369, 7393, 7411, 7417, 7459, 7477, 7489, 7507, 7537,
  7549, 7561, 7573, 7591, 7603, 7621, 7639, 7669, 7681, 7687,
  7699, 7717, 7723, 7741, 7753, 7759, 7789, 7867, 7873, 7879,
  7927, 7933, 7951, 7963, 7993, 8011, 8017, 8053, 8059, 8089]

theorem length : values.length = 100 := by rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem certified :
    ∀ p ∈ values, p.Prime ∧ p % 3 = 1 := by
  norm_num (config := { maxSteps := 100000 }) [values]

end Submission.Tower.ExplicitPrimeFamily.Block04
