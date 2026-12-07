import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.Integrability
import Submission.Lib.TetrahedronTorus

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, TorusIntegrability.lean. -/

/-! # Absolute convergence on a cut torus and on a cap with static exterior -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Set MeasureTheory
open scoped ContDiff Manifold

noncomputable section

def SquareCoordinates.ofCutTorus (T : CutTorus) : SquareCoordinates where
  position z := z.2 + z.1.1 • (T.clutch z.1.2 z.2 - z.2)
  smooth := contDiff_snd.add ((contDiff_fst.comp contDiff_fst).smul
    ((T.smooth_clutch.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).sub contDiff_snd))
  outside b hb y hy := by
    obtain ⟨r,hr,he⟩ := T.collar
    simp only [(he b hb y (hr.trans hy)).1,sub_self,smul_zero,add_zero]

theorem integrableOn_cutTorus (T : CutTorus) : IntegrableOn (density T.form) configurations :=
  (⟨.ofCutTorus T,T.form,T.smooth,T.symmetric,T.exterior⟩ : SquarePairForm).integrableOn_configurations

theorem integrableOn_static_exterior (A : ThreeForm PolarChart)
    (hA : ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 → ContDiffAt ℝ ∞ A z)
    (hs : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
      pull (fun w : PairChart ↦ (w.1,w.2.swap)) (interior A) z = interior A z)
    (he : ∃ R > (1 : ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
      R < max ‖z.2.1‖ ‖z.2.2‖ →
      interior A z = pull (fun y : PairChart ↦ y.2.2 - y.2.1) Submission.Lib.DiskAngular.normalizedAngular z) :
    IntegrableOn (density A) configurations :=
  (⟨.standard,A,hA,hs,he⟩ : SquarePairForm).integrableOn_configurations

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
