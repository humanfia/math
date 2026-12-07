-- Adapted from: here:o028
import Submission.Lib.MonopoleCurve

/-! # Endpoint spectra and continuation of the framed monopole equations -/

noncomputable section

namespace Submission.Lib.FramedFloerTransport

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open MeasureTheory Set
open scoped Manifold ContDiff Interval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

/-- Critical actions on irreducibles in a specified straight-path window grading.
This is the real-parameter form of CriticalValues from o028/x0054, RationalLimit.lean. -/
def criticalValues (r : ℝ) (d : ℤ) : Set ℝ :=
  {v | ∃ u : Configuration I M, IrreducibleAt g h r u ∧
    (∀ j, HasGrading g r u j → j = d) ∧ v = criticalValue g h r u}

/-- The signed spectral flow to each reducible clears the given degree even
after subtracting the rank of the positive endpoint window [0,1). -/
def ReducibleMargin (r : ℝ) (sign bound : ℤ) : Prop :=
  ∀ u : Configuration I M, Solves g h r u → u.spinor = 0 →
    ∃ j : ℤ, HasGrading g r u j ∧ bound + (windowRank g r u 1 1 : ℤ) < sign * j

/-- Upper action increments on the varying part of an entire smooth
temporal-gauge continuation trajectory. The coupling changes on [0,1].
The spinor is in physical units and has a trajectory-dependent bound. The
energy identity gives the displayed upper increment upon discarding the
spinor dissipation. -/
def rampGains (p q : ℝ) : Set ℝ :=
  {v | ∃ (ρ : ℝ → ℝ) (B : ℝ × M → Fin 3 → ℝ) (Φ : ℝ × M → Spinor),
    ContDiff ℝ ∞ ρ ∧ (∀ t ≤ 0, ρ t = p) ∧ (∀ t ≥ 1, ρ t = q) ∧
    (∀ t, ρ t ∈ uIcc p q ∧ |deriv ρ t| ≤ 2 * |p - q|) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ B ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, Spinor) ∞ Φ ∧
    (∃ K : ℝ, ∀ z, realPair (Φ z) (Φ z) ≤ K) ∧
    (∀ t x j, deriv (fun s => B (s, x) j) t =
      -g.frame.curl (fun y => B (t, y)) x j + moment j (Φ (t, x)) / 2 -
      ρ t * g.frame.components a x j + g.frame.curl (g.frame.components h) x j) ∧
    (∀ t x, deriv (fun s => Φ (s, x)) t =
      -g.frame.dirac (fun y => B (t, y)) (fun y => Φ (t, y)) x) ∧
    v = ∫ t in (0 : ℝ)..1, ∫ x,
      -(∑ j, (deriv (fun s => B (s, x) j) t)^2) +
      deriv ρ t / 2 * ∑ j, g.frame.components a x j * g.frame.curl (fun y => B (t, y)) x j
      ∂g.vol}

end Submission.Lib.FramedFloerTransport
