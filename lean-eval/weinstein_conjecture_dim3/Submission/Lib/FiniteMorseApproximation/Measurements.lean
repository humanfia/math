import Mathlib
import Submission.Lib.FloerStationaryApproximation
import Submission.Lib.FloerContinuationData

/-! Physical measurements of the two monopole rows in spatial and cylinder L². -/

noncomputable section

namespace Submission.Lib.FiniteMorseApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FloerStationaryApproximation MeasureTheory Set
open scoped Manifold ContDiff Interval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def accuracy (n : ℕ) : ℝ := 1/((n:ℝ)+1)

/-- Spatial squared residual and a signed small-eigenvalue window. -/
def spatialValues (h : OneForm I (M := M)) (r : ℝ) (d : ℤ) (K : ℝ) (n : ℕ) : Set ℝ :=
  {v | ∃ (u : Configuration I M) (j : ℤ),
    ContMDiff I 𝓘(ℝ, Spinor) ∞ u.spinor ∧ IsExteriorDerivative I u.potential u.curvature ∧
    (∀ x, realPair (u.spinor x) (u.spinor x) ≤ K) ∧
    (∫ x, ‖g.frame.dirac (g.frame.components u.potential) u.spinor x‖^2 +
      ∑ k, (g.frame.magnetic u.curvature x k -
        r * (moment k (u.spinor x) - g.frame.components a x k) -
        g.frame.curl (g.frame.components h) x k)^2 ∂g.vol) ≤ accuracy n ∧
    HasGrading g r u j ∧ j - (windowRank g r u 1 (accuracy n) : ℤ) ≤ d ∧
    d ≤ j + (negativeRank g r u (accuracy n) : ℤ) ∧
    v = Submission.Lib.MonopoleCurve.criticalValue g h r u}

/-- The fields are only measured between -(n+1) and n+1. The gain uses the
actual temporal connection velocity and curl on the changing unit interval. -/
def slabGains (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (K : ℝ) (n : ℕ) : Set ℝ :=
  {v | ∃ (B : ℝ × M → Fin 3 → ℝ) (Φ : ℝ × M → Spinor),
    let T : ℝ := (n:ℝ)+1
    let β := fun (t : ℝ) (x : M) (j : Fin 3) => deriv (fun s => B (s,x) j) t
    let ψ := fun (t : ℝ) (x : M) => deriv (fun s => Φ (s,x)) t
    let curlB := fun t => g.frame.curl (fun x => B (t,x))
    ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ B ∧
    ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,Spinor) ∞ Φ ∧
    (∀ t ∈ Icc (-T) T, ∀ x, realPair (Φ (t,x)) (Φ (t,x)) ≤ K) ∧
    (∫ t in -T..T, ∫ x, (∑ j, (β t x j)^2) + realPair (ψ t x) (ψ t x) ∂g.vol) ≤ K ∧
    (∫ t in -T..T, ∫ x,
      (∑ j, (β t x j + curlB t x j - moment j (Φ (t,x)) / 2 +
        ρ t * g.frame.components a x j - g.frame.curl (g.frame.components h) x j)^2) +
      ‖ψ t x + g.frame.dirac (fun y => B (t,y)) (fun y => Φ (t,y)) x‖^2 ∂g.vol) ≤ accuracy n ∧
    v = ∫ t in (0:ℝ)..1, ∫ x, -(∑ j, (β t x j)^2) +
      deriv ρ t / 2 * ∑ j, g.frame.components a x j * curlB t x j ∂g.vol}

end Submission.Lib.FiniteMorseApproximation
