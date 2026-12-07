import Submission.Lib.TetrahedronIntegral

/-!
# Relative propagators over a homotopy of clutching loops

A smooth family has a real parameter in addition to the two square
coordinates. Its propagator is a three-form on the total two-point space.
The collision, side and exterior pullbacks all retain the homotopy parameter.
At each end we compare the tangential restriction on distinct pairs.
-/

namespace Submission.Lib.ClutchingCylinder

open TetrahedronIntegral
open scoped ContDiff

noncomputable section

/-- A family of smooth framed loops with jointly smooth coordinate data and
the specified end loops. The integral comparison uses the parameter in [0,1]. -/
structure SmoothFamily (p q : SmoothLoop) where
  slice : ℝ → SmoothLoop
  start : slice 0 = p
  finish : slice 1 = q
  smooth_motion : ContDiff ℝ ∞ (fun z : ℝ × ℝ × E ↦ (slice z.1).motion z.2)
  smooth_frame : ContDiff ℝ ∞ (fun z : ℝ × Base × E ↦ (slice z.1).frame z.2)

/-- Pullback from polar coordinates, including the homotopy coordinate. -/
def pairForm (η : ThreeForm (ℝ × PolarChart)) : ThreeForm (ℝ × PairChart) :=
  pull (fun z : ℝ × PairChart ↦
    let d := z.2.2.2 - z.2.2.1
    (z.1, z.2.1, z.2.2.1, ‖d‖, NormedSpace.normalize d)) η

/-- Restriction to a square side throughout a homotopy. -/
def SideTrace (η : ThreeForm (ℝ × PolarChart)) (side : ℝ → Base)
    (g : ℝ × ℝ × E → E) : Prop :=
  ∀ z : ℝ × ℝ × (E × E), z.1 ∈ Set.Icc 0 1 → z.2.1 ∈ Set.Icc 0 1 → z.2.2.1 ≠ z.2.2.2 →
    pull (fun y : ℝ × ℝ × (E × E) ↦ (y.1, side y.2.1, y.2.2)) (pairForm η) z =
      pull (fun y : ℝ × ℝ × (E × E) ↦ g (y.1, y.2.1, y.2.2.2) - g (y.1, y.2.1, y.2.2.1))
        DiskAngular.normalizedAngular z

/-- Restriction at one end, evaluated on the configuration space of pairs. -/
def EndTrace (η : ThreeForm (ℝ × PolarChart)) (a : ℝ) (endForm : ThreeForm PolarChart) : Prop :=
  ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    pull (Prod.mk a) (pairForm η) z = interior endForm z

/-- A closed symmetric two-point form over a framed family with given end
propagators. The exterior prescription has one radius for the cylinder. -/
structure Extension {p q : SmoothLoop} (H : SmoothFamily p q)
    (u : Propagator p) (v : Propagator q) where
  form : ThreeForm (ℝ × PolarChart)
  smooth : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ z : PolarChart,
    z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 → ContDiffAt ℝ ∞ form (a, z)
  closed : ∀ z : ℝ × PairChart, z.1 ∈ Set.Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    extDeriv (pairForm form) z = 0
  symmetric : ∀ z : ℝ × PairChart, z.1 ∈ Set.Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    pull (fun y : ℝ × PairChart ↦ (y.1, y.2.1, y.2.2.swap)) (pairForm form) z = pairForm form z
  collision : ∀ z : ℝ × PairChart, z.1 ∈ Set.Icc 0 1 → z.2.1 ∈ square → z.2.2.2 ≠ 0 →
    pull (fun y : ℝ × PairChart ↦ (y.1, y.2.1, y.2.2.1, 0, NormedSpace.normalize y.2.2.2)) form z =
      pull (fun y : ℝ × PairChart ↦ (H.slice y.1).frame (y.2.1, y.2.2.1) y.2.2.2)
        DiskAngular.normalizedAngular z
  exterior : ∃ R > (1 : ℝ), ∀ z : ℝ × PairChart, z.1 ∈ Set.Icc 0 1 → z.2.1 ∈ square →
    z.2.2.1 ≠ z.2.2.2 → R < max ‖z.2.2.1‖ ‖z.2.2.2‖ →
      pairForm form z = pull (fun y : ℝ × PairChart ↦ exteriorDifference (H.slice y.1) y.2)
        DiskAngular.normalizedAngular z
  bottom : SideTrace form (fun t ↦ (0, t)) (fun z ↦ z.2.2)
  top : SideTrace form (fun t ↦ (1, t)) (fun z ↦ (H.slice z.1).motion z.2)
  left : SideTrace form (fun s ↦ (s, 0)) (fun z ↦ z.2.2)
  right : SideTrace form (fun s ↦ (s, 1)) (fun z ↦ z.2.2)
  start : EndTrace form 0 u.form
  finish : EndTrace form 1 v.form

end

end Submission.Lib.ClutchingCylinder
