-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/Formulas.lean.
import Submission.Lib.FramedMonopole

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole
open scoped Manifold ContDiff

theorem cliff_formula (j : Fin 3) (s : Spinor) : cliff j s =
    if j = 0 then (Complex.I * s.1, -Complex.I * s.2)
    else if j = 1 then (-s.2, s.1) else (Complex.I * s.2, Complex.I * s.1) := rfl

theorem realPair_formula (s t : Spinor) : realPair s t = (star s.1*t.1 + star s.2*t.2).re := rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] (f : Frame I M)

theorem christoffel_formula (i j k : Fin 3) (x : M) :
    f.christoffel i j k x = (f.bracket i j k x-f.bracket j k i x+f.bracket k i j x)/2 := rfl

theorem curl_formula (b : M → Fin 3 → ℝ) (x : M) (j : Fin 3) :
    f.curl b x j = f.deriv (j+1) (fun y => b y (j+2)) x - f.deriv (j+2) (fun y => b y (j+1)) x -
      ∑ k, f.bracket (j+1) (j+2) k x * b x k := rfl

theorem divergence_formula (b : M → Fin 3 → ℝ) (x : M) :
    f.divergence b x = ∑ j, (f.deriv j (fun y => b y j) x - ∑ k, f.christoffel j j k x * b x k) := rfl

theorem dirac_formula (b : M → Fin 3 → ℝ) (s : M → Spinor) (x : M) :
    f.dirac b s x = ∑ j, cliff j (f.deriv j s x + (Complex.I * (b x j : ℂ)) • s x +
      ∑ k, ∑ l, (f.christoffel j k l x / 4) • cliff k (cliff l (s x))) := rfl

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

theorem hessian_formula (r : ℝ) (u : Configuration I M) (t : ℝ) (v : M → Variation) (x : M) :
    hessian g r u t v x =
      let b := fun y => (v y).1
      let s := fun y => (v y).2.1
      let z := fun y => (v y).2.2
      let η := (t * Real.sqrt (2*r)) • u.spinor x
      let mix := fun j => Complex.I • cliff j η
      (fun j => g.frame.curl b x j + realPair (mix j) (s x) - g.frame.deriv j z x,
       g.frame.dirac (fun y j => t * g.frame.components u.potential y j) s x +
         (∑ j, b x j • mix j) + (Complex.I * (z x : ℂ)) • η,
       g.frame.divergence b x + realPair (Complex.I • η) (s x)) := rfl

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
