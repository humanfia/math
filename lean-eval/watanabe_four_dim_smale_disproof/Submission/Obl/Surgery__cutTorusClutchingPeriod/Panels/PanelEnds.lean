import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelExterior
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelFrames

/- Adapted from this LOT tree, o003, x0014 at 4080155, PanelEnds.lean. -/

/-! # The two endpoint collars of the radial cylinder -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelEnds

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanelMaps
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanels
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value)
open scoped ContDiff Manifold

noncomputable section

variable {T : CutTorus}

def direction (w : PolarChart) := w.2.2.2

theorem smooth_direction : ContDiff ℝ ∞ direction := by unfold direction; fun_prop

theorem angular_normalize {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} {x : X} (hf : ContDiffAt ℝ ∞ f x) (hn : f x ≠ 0) :
    pull (NormedSpace.normalize ∘ f) DiskAngular.normalizedAngular x = pull f DiskAngular.normalizedAngular x := by
  have hs := (AngularPullback.smooth_normalize hn).comp x hf
  apply AngularPullback.pull_angular_eq_of_eqOn uniqueDiffWithinAt_univ trivial (hs.differentiableAt (by simp))
    (hf.differentiableAt (by simp)) ((normalize_eq_zero_iff _).not.mpr hn) hn
  intro v _
  exact normalize_normalize (f v)

theorem pure_cap {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (H : CutCap.Filling T) {z : PairChart}
    (hs : h z.1.1 < 1/3) (hd : z.2.1 ≠ z.2.2) : interior (pull (polar h) (RelativeCutCap.form H)) z =
    pull PanelExterior.chord DiskAngular.normalizedAngular z := by
  let j := polar h ∘ LocalPropagator.polarCoords
  have hc := LocalPropagator.smooth_polarCoords hd
  have hj := (smooth_polar hh).contDiffAt.comp z hc
  change pull LocalPropagator.polarCoords (pull (polar h) _) z = _
  rw [AngularPullback.pull_comp _ (hc.differentiableAt (by simp)) ((smooth_polar hh).differentiable (by simp) _)]
  change pull j (RelativeCutCap.form H) z = _
  have he : RelativeCutCap.form H (j z) = pull direction DiskAngular.normalizedAngular (j z) :=
    RelativeCutCap.center H (z := j z) hs
  rw [pull_eq_of_value j he,
    AngularPullback.pull_comp _ (hj.differentiableAt (by simp)) (smooth_direction.differentiable (by simp) _)]
  exact angular_normalize PanelExterior.smooth_chord.contDiffAt (sub_ne_zero.mpr hd.symm)

theorem center_pair (H : CutCap.Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hs : z.1.1 ≤ 1/3)
    (hl : leftClock z.1.1 < 1/3) (hd : z.2.1 ≠ z.2.2) :
    interior (CutPanels.form H) z = pull PanelExterior.chord DiskAngular.normalizedAngular z :=
  (on_left H ht hs hd).trans (pure_cap smooth_leftClock H hl hd)

theorem rim_pair (H : CutCap.Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hs : 2/3 ≤ z.1.1)
    (hr : rightClock z.1.1 < 1/3) (hd : z.2.1 ≠ z.2.2) :
    interior (CutPanels.form H) z =
      pull (fun w : PairChart ↦ T.clutch w.1.2 w.2.2 - T.clutch w.1.2 w.2.1) DiskAngular.normalizedAngular z := by
  rw [on_right H ht hs hd,right,interior_fiber _ _ hd,pull_eq_of_value (fiberPair T) (x := z)
    (pure_cap smooth_rightClock H (z := fiberPair T z) hr ((T.clutch _).injective.ne hd))]
  exact AngularPullback.pull_comp _ ((smooth_fiberPair T).differentiable (by simp) _)
    (PanelExterior.smooth_chord.differentiable (by simp) _)

theorem left_neighborhood : ∀ᶠ s in 𝓝 (0:ℝ), s ≤ 1/3 ∧ leftClock s < 1/3 := by
  have h : leftClock 0 < 1/3 := by norm_num [leftClock]
  filter_upwards [continuousAt_id.eventually_lt_const (by norm_num : (0:ℝ)<1/3),
    smooth_leftClock.continuous.continuousAt.eventually_lt_const h] with s hs ht
  exact ⟨hs.le,ht⟩

theorem right_neighborhood : ∀ᶠ s in 𝓝 (1:ℝ), 2/3 ≤ s ∧ rightClock s < 1/3 := by
  have h : rightClock 1 < 1/3 := by norm_num [rightClock,leftClock]
  filter_upwards [continuousAt_id.eventually_const_lt (by norm_num : (2/3:ℝ)<1),
    smooth_rightClock.continuous.continuousAt.eventually_lt_const h] with s hs ht
  exact ⟨hs.le,ht⟩

theorem center (H : CutCap.Filling T) : ∀ᶠ s in 𝓝 (0:ℝ),
    (∀ t x, PanelFrames.frame H ((s,t),x) = ContinuousLinearMap.id ℝ E) ∧
    ∀ z : PairChart, z.1.1 = s → z.1.2 ∈ Icc 0 1 → z.2.1 ≠ z.2.2 →
      interior (CutPanels.form H) z = pull PanelExterior.chord DiskAngular.normalizedAngular z := by
  filter_upwards [left_neighborhood] with s hs
  refine ⟨fun t x ↦ PanelFrames.center H (z := ((s,t),x)) hs.1 hs.2.le,?_⟩
  intro z he ht hd
  exact center_pair H ht (he.symm ▸ hs.1) (he.symm ▸ hs.2) hd

theorem rim (H : CutCap.Filling T) : ∀ᶠ s in 𝓝 (1:ℝ),
    (∀ t x, PanelFrames.frame H ((s,t),x) = fderiv ℝ (T.clutch t) x) ∧
    ∀ z : PairChart, z.1.1 = s → z.1.2 ∈ Icc 0 1 → z.2.1 ≠ z.2.2 →
      interior (CutPanels.form H) z =
        pull (fun w : PairChart ↦ T.clutch w.1.2 w.2.2-T.clutch w.1.2 w.2.1) DiskAngular.normalizedAngular z := by
  filter_upwards [right_neighborhood] with s hs
  refine ⟨fun t x ↦ PanelFrames.rim H (z := ((s,t),x)) hs.1 hs.2.le,?_⟩
  intro z he ht hd
  exact rim_pair H ht (he.symm ▸ hs.1) (he.symm ▸ hs.2) hd

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelEnds
