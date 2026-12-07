import Submission.Lib.TetrahedronLocalization

/-!
# The tetrahedron period on a cut torus

Cutting the torus along a circle with trivial underlying disk bundle gives a
cylinder with coordinates `(s, t mod 1)`. Its transition takes the point `x` at
`(1,t)` to `g(t)x` at `(0,t)`. Both the frame and the pair form are written in
these coordinates. Marking the frame at one fiber allows it to vary around the
cutting circle.

Adapted from: here:o005
The finite collision, exchange, smoothness and exterior conditions use the
polar model of `Submission.Lib.TetrahedronIntegral.Propagator`.
-/

namespace Submission.Lib.TetrahedronTorus

open TetrahedronIntegral MeasureTheory NormedSpace
open scoped ContDiff Manifold

noncomputable section

/-- The far-field chord interpolates between the two coordinate systems on the seam. -/
def exteriorChord (g : ℝ → E ≃ₘ[ℝ] E) (z : PairChart) : E :=
  let shift (x : E) := x + z.1.1 • (g z.1.2 x - x)
  shift z.2.2 - shift z.2.1

/-- A marked, framed disk-bundle chart on a cut torus with its normalized
two-point form. The seam equality is a pullback in all tangent slots,
including the one along the cutting circle. -/
structure CutTorus where
  clutch : ℝ → E ≃ₘ[ℝ] E
  periodic_clutch : Function.Periodic clutch 1
  smooth_clutch : ContDiff ℝ ∞ (fun z : ℝ × E ↦ clutch z.1 z.2)
  frame : Base × E → E →L[ℝ] E
  smooth_frame : ContDiff ℝ ∞ frame
  periodic_frame : ∀ s x, Function.Periodic (fun t ↦ frame ((s,t),x)) 1
  frame_bijective : ∀ q ∈ square, ∀ x, Function.Bijective (frame (q,x))
  marked : ∀ x, frame ((0,0),x) = ContinuousLinearMap.id ℝ E
  frame_seam : ∀ t x, frame ((1,t),x) =
    (frame ((0,t),clutch t x)).comp (fderiv ℝ (clutch t) x)
  collar : ∃ r < (1 : ℝ), ∀ q ∈ square, ∀ x : E, r < ‖x‖ →
    clutch q.2 x = x ∧ frame (q,x) = ContinuousLinearMap.id ℝ E
  form : ThreeForm PolarChart
  periodic_form : ∀ s x ρ u, Function.Periodic (fun t ↦ form ((s,t),x,ρ,u)) 1
  smooth : ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 →
    ContDiffAt ℝ ∞ form z
  closed : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    extDeriv (interior form) z = 0
  symmetric : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    pull (fun w : PairChart ↦ (w.1, w.2.swap)) (interior form) z = interior form z
  collision : ∀ z : PairChart, z.1 ∈ square → z.2.2 ≠ 0 →
    pull (fun w : PairChart ↦ (w.1, w.2.1, 0, normalize w.2.2)) form z =
      pull (fun w : PairChart ↦ frame (w.1, w.2.1) w.2.2) DiskAngular.normalizedAngular z
  exterior : ∃ R > (1 : ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    R < max ‖z.2.1‖ ‖z.2.2‖ →
    interior form z = pull (exteriorChord clutch) DiskAngular.normalizedAngular z
  seam : ∀ z : ℝ × (E × E), z.2.1 ≠ z.2.2 →
    pull (fun w : ℝ × (E × E) ↦ ((1,w.1), w.2)) (interior form) z =
      pull (fun w : ℝ × (E × E) ↦ ((0,w.1), clutch w.1 w.2.1, clutch w.1 w.2.2))
        (interior form) z

/-- The full configuration integral over one fundamental square. -/
def period (T : CutTorus) : ℝ := ∫ z in configurations, density T.form z

/-- Four disjoint measurable vertex regions in the chart, allowed to vary
with the base parameter. -/
structure Regions where
  piece : Fin 4 → Set (Base × E)
  measurable : ∀ i, MeasurableSet (piece i)
  disjoint : ∀ i j, i ≠ j → Disjoint (piece i) (piece j)

/-- The contribution with vertex i in surgery region i. -/
def labelledPeriod (T : CutTorus) (U : Regions) : ℝ :=
  ∫ z in TetrahedronLocalization.chamber U.piece 1, density T.form z

/-- Integration over the two oriented zero-sphere switch parameters. -/
def switchSum (f : Bool → Bool → ℝ) : ℝ :=
  f true true - f true false - f false true + f false false

end

end Submission.Lib.TetrahedronTorus
