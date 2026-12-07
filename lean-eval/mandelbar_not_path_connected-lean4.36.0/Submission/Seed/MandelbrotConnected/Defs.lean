import Submission.Port.RealIrreducible
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Definitions of the `mandelbrot_connected` problem (seed copy)

Ported from our accepted answer `humanfia/lean-eval` `solutions/mandelbrot_connected`
(benchmark statement file `ChallengeDeps.lean` of `mandelbrot_connected`). The two
definitions are copied verbatim, but live in the seed namespace so that they do not
clash with the `mandelbar_not_path_connected` challenge.
-/

namespace Submission.Seed.MandelbrotConnected.MandelbrotProblem

open Function

/-- The quadratic family member `T_c(z) = z² + c`. -/
def Tc (c : ℂ) (z : ℂ) : ℂ := z ^ 2 + c

/-- The **Mandelbrot set** `M = { c ∈ ℂ | T_c^n(0) stays bounded }`. -/
def Mandelbrot : Set ℂ :=
  { c : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tc c)^[n] 0‖ ≤ M }

end Submission.Seed.MandelbrotConnected.MandelbrotProblem
