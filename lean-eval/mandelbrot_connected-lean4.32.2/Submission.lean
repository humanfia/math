import ChallengeDeps
import Submission.FinalReduction
import Submission.RegularApproximation

open LeanEval.ComplexAnalysis.MandelbrotProblem

namespace Submission

theorem mandelbrot_connected : IsConnected Mandelbrot :=
  RegularApproximation.mandelbrot_connected

end Submission
