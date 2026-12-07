-- Adapted from: here:o047
-- Centered columns and real spin axes from o047/x0089 (Geometry.CenterChart,
-- Geometry.CutoffColumn and Geometry.SpinTrace), originally o020/x0036 and o022/x0084.
import Submission.Lib.RadialGauge
import Submission.Lib.FramedWeitzenbock.SpinReaction

/-! # Localized magnetic heat columns in a spin framing -/

noncomputable section

namespace Submission.Lib.FramedHeatColumns

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open MeasureTheory Set
open scoped Manifold ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 3)

-- Gaussian normalization used in LeanPool.NavierStokesAndEuler,
-- NavierStokes/R3/HeatKernelCancellation.lean (NavierStokesR3.Comparison.heatKernel).
/-- The three-dimensional Euclidean heat kernel in centered frame coordinates. -/
def gaussian (u : ℝ) (z : Space) : ℝ :=
  (4 * Real.pi * u) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖z‖ ^ 2) / (4 * u))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Pullback of a one-form in a box chart. -/
def chartPull (e : OpenPartialHomeomorph BoxSpace M) (P : OneForm I (M := M))
    (p : BoxSpace) : BoxSpace →L[ℝ] ℝ :=
  (P (e p)).comp (mfderiv 𝓘(ℝ, BoxSpace) I e p)

/-- Chart displacement in the orthonormal coordinates at the source. -/
def displacement (f : Frame I M) (e : OpenPartialHomeomorph BoxSpace M)
    (p q : BoxSpace) : Space :=
  WithLp.toLp 2 fun k => chartPull e (f.covec k) p (q - p)

/-- The source weights and the common target cutoff for squaring half-time columns.
Both supports have a fixed margin inside their charts. -/
structure Localization (f : Frame I M) (c : BoxCover I M) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt_one : radius < 1
  cutoff : ContDiffBump (0 : Space)
  weight : Fin c.size → M → ℝ
  smooth_weight : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (weight i)
  weight_range : ∀ i x, weight i x ∈ Icc (0 : ℝ) 1
  weight_support : ∀ i, tsupport (weight i) ⊆ c.chart i '' Metric.ball 0 radius
  sum_sq : ∀ x, ∑ i, (weight i x)^2 = 1
  target_support : ∃ b : ℝ, b < 1 ∧ ∀ i p q, ‖p‖ ≤ radius →
    displacement f (c.chart i) p q ∈ tsupport ⇑cutoff → ‖q‖ ≤ b

variable {f : Frame I M} {c : BoxCover I M}

/-- A source-weighted column in the original frame. The phase transports the
spinor from the source to the target for the connection with potential iQ. -/
def kernel (L : Localization f c) (Q : OneForm I (M := M)) (G : TwoForm I (M := M))
    (i : Fin c.size) (u : ℝ) (x y : M) : SpinEnd :=
  let e := c.chart i
  let p := e.symm x
  L.weight i x • (e '' box).indicator (fun y' =>
    let q := e.symm y'
    let z := displacement f e p q
    let θ := RadialGauge.lineIntegral (chartPull e Q) p q
    let phase := Complex.exp ((-θ : ℝ) * Complex.I)
    (L.cutoff z * gaussian u z) • phase •
      (ContinuousLinearMap.id ℂ Spinor + u • spinCliffImag (f.magnetic G (e p)))) y

/-- Local Gaussian bound for the heat defect, in the target variable of the
physical column. Source weights and the target cutoff give zero extensions. -/
def ResidualBound (L : Localization f c) (Q : OneForm I (M := M)) (G : TwoForm I (M := M))
    (r C : ℝ) : Prop :=
  ∀ (i : Fin c.size) (p q : BoxSpace), ‖p‖ ≤ L.radius → q ∈ box →
    ∀ (u : ℝ), 0 < u → r * u ≤ 1 → ∀ v : Spinor,
      let e := c.chart i
      let k := fun t y => kernel L Q G i t (e p) y v
      let D := f.dirac (f.components Q)
      ‖deriv (fun t => k t (e q)) u + D (D (k u)) (e q)‖ ≤
        C * (1 / Real.sqrt u + r * Real.sqrt r * Real.sqrt u + r^2 * u) *
          gaussian (2 * u) (displacement f e p q) * ‖v‖

/-- The four real coordinate axes of the complex spin representation. -/
def spinAxis : Fin 4 → Spinor :=
  ![(1, 0), Complex.I • ((1, 0) : Spinor), (0, 1), Complex.I • ((0, 1) : Spinor)]

/-- The normalized source insertion in the squared, localized trial columns.
Q and G determine the twisted columns. P is the insertion. -/
def trialTrace [MeasurableSpace M] {a : OneForm I (M := M)} (g : Background a c)
    (L : Localization g.frame c) (Q : OneForm I (M := M)) (G : TwoForm I (M := M))
    (P : OneForm I (M := M)) (W : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * W⁻¹ * ∑ i, ∫ x, ∫ y,
    let K := kernel L Q G i (1 / (2 * W^2)) x y
    let V := spinCliffImag (g.frame.components P x)
    ∑ j, realPair (K (V (spinAxis j))) (K (spinAxis j)) ∂g.vol ∂g.vol

end Submission.Lib.FramedHeatColumns
