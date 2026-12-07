import Mathlib.Tactic.NormNum.Prime

namespace Submission.Tower.ExplicitPrimeFamily.Block02

def values : List ℕ :=
[  2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037,
  3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187,
  3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331,
  3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511,
  3517, 3529, 3541, 3547, 3559, 3571, 3583, 3607, 3613, 3631,
  3637, 3643, 3673, 3691, 3697, 3709, 3727, 3733, 3739, 3769,
  3793, 3823, 3847, 3853, 3877, 3889, 3907, 3919, 3931, 3943,
  3967, 4003, 4021, 4027, 4051, 4057, 4093, 4099, 4111, 4129,
  4153, 4159, 4177, 4201, 4219, 4231, 4243, 4261, 4273, 4297,
  4327, 4339, 4357, 4363, 4423, 4441, 4447, 4483, 4507, 4513]

theorem length : values.length = 100 := by rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem certified :
    ∀ p ∈ values, p.Prime ∧ p % 3 = 1 := by
  norm_num (config := { maxSteps := 100000 }) [values]

end Submission.Tower.ExplicitPrimeFamily.Block02
