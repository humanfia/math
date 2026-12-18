-- Adapted from: here:root
import Submission.Lib.CliffordSquare.Crossing

/-! # A strict crossing of the Clifford level on any positive strip solution

`triangle_crossing` and `fold` apply at every nonnegative scale. The
proof uses the equation in the square of the angular variable, followed
by a maximum test perturbed in the angular direction only. `compare`
gives two-sided bounds on the principal symbol after extracting √s.
-/
