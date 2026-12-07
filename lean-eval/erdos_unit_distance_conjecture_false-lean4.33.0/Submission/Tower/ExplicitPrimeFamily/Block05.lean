import Mathlib.Tactic.NormNum.Prime

namespace Submission.Tower.ExplicitPrimeFamily.Block05

def values : List ℕ :=
[  8101, 8161, 8167, 8179, 8191, 8209, 8221, 8233, 8263, 8269,
  8287, 8293, 8311, 8317, 8329, 8353, 8377, 8389, 8419, 8431,
  8443, 8461, 8467, 8521, 8527, 8539, 8563, 8581, 8599, 8623,
  8629, 8641, 8647, 8677, 8689, 8707, 8713, 8719, 8731, 8737,
  8761, 8779, 8803, 8821, 8839, 8863, 8887, 8893, 8923, 8929,
  8941, 8971, 9001, 9007, 9013, 9043, 9049, 9067, 9091, 9103,
  9109, 9127, 9133, 9151, 9157, 9181, 9187, 9199, 9241, 9277,
  9283, 9319, 9337, 9343, 9349, 9391, 9397, 9403, 9421, 9433,
  9439, 9463, 9511, 9547, 9601, 9613, 9619, 9631, 9643, 9649,
  9661, 9679, 9697, 9721, 9733, 9739, 9769, 9781, 9787, 9811]

theorem length : values.length = 100 := by rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem certified :
    ∀ p ∈ values, p.Prime ∧ p % 3 = 1 := by
  norm_num (config := { maxSteps := 100000 }) [values]

end Submission.Tower.ExplicitPrimeFamily.Block05
