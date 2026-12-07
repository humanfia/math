import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CanonicalPolar
import Submission.Lib.ClutchingCylinder

/- Adapted from this LOT tree, o003, x0014 at 4080155, CanonicalPolar.lean. -/

/-!
# Normalized polar representatives of arbitrary propagators

An ambient polar form includes components normal to the direction sphere.
Pullback under direction normalization recovers the entire form determined
by its interior and collision traces. Closedness on positive radii then
extends to radius zero by continuity.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPolar

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CanonicalPolar
open scoped ContDiff

noncomputable section

structure SmoothClosed (a : ThreeForm PolarChart) : Prop where
  smooth : ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 → ContDiffAt ℝ ∞ a z
  closed : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 → extDeriv (interior a) z = 0

theorem smooth_canonical_of {a : ThreeForm PolarChart} (w : SmoothClosed a) {z : PolarChart} (hz : Valid z) :
    ContDiffAt ℝ ∞ (canonical a) z :=
  AngularPullback.contDiffAt_pull (smooth_normalizePolar hz.2.2)
    (w.smooth (normalizePolar z) hz.1 hz.2.1 (norm_normalize hz.2.2))

theorem smooth_interior_of {a : ThreeForm PolarChart} (w : SmoothClosed a) {z : PairChart} (hq : z.1 ∈ square)
    (hd : z.2.1 ≠ z.2.2) : ContDiffAt ℝ ∞ (interior a) z :=
  AngularPullback.contDiffAt_pull (LocalPropagator.smooth_polarCoords hd)
    (w.smooth (LocalPropagator.polarCoords z) hq (norm_nonneg _) (norm_normalize (sub_ne_zero.mpr hd.symm)))

theorem closed_canonical_pos_of {a : ThreeForm PolarChart} (w : SmoothClosed a) {z : PolarChart} (hq : z.1 ∈ square)
    (hr : 0 < z.2.2.1) (hu : z.2.2.2 ≠ 0) : extDeriv (canonical a) z = 0 := by
  have hd := realizedPair_distinct hr hu
  have he : canonical a =ᶠ[𝓝 z] pull realizedPair (interior a) := by
    have hpos : IsOpen {v : PolarChart | 0 < v.2.2.1} := isOpen_lt continuous_const (by fun_prop)
    have hne : IsOpen {v : PolarChart | v.2.2.2 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    filter_upwards [hpos.mem_nhds hr,hne.mem_nhds hu] with v hv hv'
    exact canonical_eq_interior_pull a hv hv'
  refine he.extDeriv_eq.trans ?_
  change extDeriv (Prism.pull realizedPair (interior a)) z = 0
  rw [Prism.extDeriv_pull (smooth_realizedPair hu) (smooth_interior_of w hq hd)]
  exact Prism.pull_eq_zero (w.closed _ hq hd)

theorem closed_canonical_of {a : ThreeForm PolarChart} (w : SmoothClosed a) {z : PolarChart} (hz : Valid z) :
    extDeriv (canonical a) z = 0 := by
  rcases hz.2.1.eq_or_lt with h | h
  · have he : radiusAt z 0 = z := (congrArg (radiusAt z) h).trans rfl
    have hs : ContinuousAt (extDeriv (canonical a)) (radiusAt z 0) := by
      rw [he]
      exact (IntervalPrimitive.smooth_d (smooth_canonical_of w hz)).continuousAt
    have hlim := eq_at_zero_of_pos (f := fun r ↦ extDeriv (canonical a) (radiusAt z r)) (v := 0)
      (hs.comp (f := radiusAt z) (by unfold radiusAt; fun_prop))
      (fun r hr ↦ closed_canonical_pos_of w (z := radiusAt z r) hz.1 hr hz.2.2)
    simpa only [he] using hlim
  · exact closed_canonical_pos_of w hz.1 h hz.2.2

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPolar
