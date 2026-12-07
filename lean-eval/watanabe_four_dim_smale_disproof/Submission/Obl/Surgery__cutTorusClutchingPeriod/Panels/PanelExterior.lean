import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelRegularity

/- Adapted from this LOT tree, o003, x0014 at 4080155, PanelExterior.lean. -/

/-! # Exchange symmetry and exterior positions on the radial cylinder -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelExterior

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanelMaps
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanels
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value)
open scoped ContDiff Manifold

noncomputable section

def Symmetric (a : ThreeForm PairChart) := ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
  pull ExteriorModel.swap a z = a z

theorem symmetric_pull {a : ThreeForm PairChart} (ha : Symmetric a) {f : PairChart → PairChart}
    (hf : ContDiff ℝ ∞ f) (hc : f ∘ ExteriorModel.swap = ExteriorModel.swap ∘ f)
    (hv : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 → (f z).1 ∈ square ∧ (f z).2.1 ≠ (f z).2.2) :
    Symmetric (pull f a) := by
  intro z hq hd
  obtain ⟨hm,hn⟩ := hv _ hq hd
  rw [CylinderExchange.pull_commute _ hc ExteriorModel.smooth_swap.contDiffAt hf.contDiffAt hf.contDiffAt
    ExteriorModel.smooth_swap.contDiffAt]
  exact pull_eq_of_value _ (ha _ hm hn)

theorem symmetric_of_eq {a b : ThreeForm PairChart} (ha : Symmetric a)
    (he : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 → b z = a z) : Symmetric b := by
  intro z hq hd
  rw [pull_eq_of_value ExteriorModel.swap (x := z) (he _ hq hd.symm),he _ hq hd,ha z hq hd]

theorem symmetric_radial {a : ThreeForm PolarChart} (ha : Symmetric (interior a)) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hm : ∀ s, h s ∈ Icc 0 1) : Symmetric (interior (pull (polar h) a)) :=
  symmetric_of_eq (symmetric_pull ha (smooth_pair hh) rfl (fun _ hq hd ↦ ⟨⟨hm _,hq.2⟩,hd⟩))
    (fun _ _ hd ↦ interior_radial hh a hd)

theorem symmetric_fiber (T : CutTorus) {a : ThreeForm PolarChart} (ha : Symmetric (interior a)) :
    Symmetric (interior (pull (fiberPolar T) a)) :=
  symmetric_of_eq (symmetric_pull ha (smooth_fiberPair T) rfl (fun _ hq hd ↦ ⟨hq,(T.clutch _).injective.ne hd⟩))
    (fun _ _ hd ↦ interior_fiber T a hd)

variable {T : CutTorus}

theorem symmetric (H : CutCap.Filling T) : Symmetric (interior (CutPanels.form H)) := by
  have hC : Symmetric (interior (RelativeCutCap.form H)) := fun _ ↦ RelativeCutCap.symmetric H
  have hT : Symmetric (interior (CanonicalPolar.canonical T.form)) :=
    symmetric_of_eq T.symmetric (fun _ _ hd ↦ CanonicalPolar.interior_canonical _ hd)
  intro z hq hd
  by_cases hL : z.1.1 ≤ 1/3
  · rw [pull_eq_of_value ExteriorModel.swap (x := z) (on_left H (z := ExteriorModel.swap z) hq.2 hL hd.symm),
      on_left H hq.2 hL hd]
    exact symmetric_radial hC smooth_leftClock left_mem _ hq hd
  by_cases hR : 2/3 ≤ z.1.1
  · rw [pull_eq_of_value ExteriorModel.swap (x := z) (on_right H (z := ExteriorModel.swap z) hq.2 hR hd.symm),
      on_right H hq.2 hR hd]
    exact symmetric_fiber T (symmetric_radial hC smooth_rightClock right_mem) _ hq hd
  · rw [pull_eq_of_value ExteriorModel.swap (x := z)
      (on_middle H (z := ExteriorModel.swap z) hq.2 (le_of_not_ge hL) (le_of_not_ge hR) hd.symm),
      on_middle H hq.2 (le_of_not_ge hL) (le_of_not_ge hR) hd]
    exact symmetric_radial hT smooth_middleClock middle_mem _ hq hd

def position (T : CutTorus) (z : Base × E) := z.2 + middleClock z.1.1 • (T.clutch z.1.2 z.2-z.2)
def chord (z : PairChart) := z.2.2-z.2.1
def movedChord (T : CutTorus) (z : PairChart) := position T (z.1,z.2.2)-position T (z.1,z.2.1)

theorem smooth_position (T : CutTorus) : ContDiff ℝ ∞ (position T) :=
  contDiff_snd.add ((smooth_middleClock.comp (contDiff_fst.comp contDiff_fst)).smul
    ((T.smooth_clutch.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).sub contDiff_snd))

theorem position_fixed (T : CutTorus) {q : Base} (hq : q ∈ square) {x : E} (hx : 1 < ‖x‖) :
    position T (q,x) = x := by
  obtain ⟨r,hr,h⟩ := T.collar
  simp [position,(h q hq x (hr.trans hx)).1]

theorem smooth_chord : ContDiff ℝ ∞ chord := by unfold chord; fun_prop

theorem cap_exterior {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hm : ∀ s, h s ∈ Icc 0 1) (H : CutCap.Filling T)
    {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hd : z.2.1 ≠ z.2.2) (he : RelativeCutCap.bound T < ExteriorModel.extent z) :
    interior (pull (polar h) (RelativeCutCap.form H)) z = pull chord DiskAngular.normalizedAngular z := by
  rw [interior_radial hh _ hd,pull_eq_of_value (pair h) (x := z)
    (RelativeCutCap.exterior H (z := pair h z) ⟨hm _,ht⟩ hd he)]
  exact AngularPullback.pull_comp _ ((smooth_pair hh).differentiable (by simp) _) (smooth_chord.differentiable (by simp) _)

def bound (T : CutTorus) : ℝ := max (RelativeCutCap.bound T) T.exterior.choose

theorem one_lt_bound (T : CutTorus) : 1 < bound T := T.exterior.choose_spec.1.trans_le (le_max_right ..)

theorem far_after_clutch (T : CutTorus) {z : PairChart} (hq : z.1 ∈ square) (he : bound T < ExteriorModel.extent z) :
    bound T < ExteriorModel.extent (fiberPair T z) := by
  obtain ⟨r,hr,h⟩ := T.collar
  change bound T < max ‖T.clutch z.1.2 z.2.1‖ ‖T.clutch z.1.2 z.2.2‖
  rcases lt_max_iff.mp he with hl | hl
  · rw [(h z.1 hq z.2.1 ((hr.trans (one_lt_bound T)).trans hl)).1]
    exact hl.trans_le (le_max_left ..)
  · rw [(h z.1 hq z.2.2 ((hr.trans (one_lt_bound T)).trans hl)).1]
    exact hl.trans_le (le_max_right ..)

theorem exterior (H : CutCap.Filling T) {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2)
    (he : bound T < ExteriorModel.extent z) :
    interior (CutPanels.form H) z = pull (movedChord T) DiskAngular.normalizedAngular z := by
  by_cases hs : z.1.1 ≤ 1/3
  · rw [on_left H hq.2 hs hd,
      show interior (left H) z = _ from cap_exterior smooth_leftClock left_mem H hq.2 hd ((le_max_left ..).trans_lt he)]
    apply CanonicalPolar.pull_congr_eventually _ _
    filter_upwards [(isOpen_lt (f := fun w : PairChart ↦ w.1.1) (g := fun _ ↦ 4/9) (by fun_prop)
      continuous_const).mem_nhds (by linarith : z.1.1 < 4/9)] with w hw
    have h : middleClock w.1.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [chord,movedChord,position,h]
  by_cases hr : 2/3 ≤ z.1.1
  · have hh := cap_exterior smooth_rightClock right_mem H (z := fiberPair T z) hq.2
      ((T.clutch _).injective.ne hd) ((le_max_left ..).trans_lt (far_after_clutch T hq he))
    rw [on_right H hq.2 hr hd,right,interior_fiber _ _ hd,pull_eq_of_value (fiberPair T) (x := z) hh,
      AngularPullback.pull_comp _ ((smooth_fiberPair T).differentiable (by simp) _) (smooth_chord.differentiable (by simp) _)]
    apply CanonicalPolar.pull_congr_eventually _ _
    filter_upwards [(isOpen_lt (f := fun _ : PairChart ↦ 5/9) (g := fun w ↦ w.1.1) continuous_const
      (by fun_prop)).mem_nhds (by linarith : 5/9 < z.1.1)] with w hw
    have h : middleClock w.1.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [chord,fiberPair,movedChord,position,h]
  · rw [on_middle H hq.2 (le_of_not_ge hs) (le_of_not_ge hr) hd,middle_pair T hd,
      pull_eq_of_value (pair middleClock) (x := z) (T.exterior.choose_spec.2 _ ⟨middle_mem _,hq.2⟩ hd ((le_max_right ..).trans_lt he))]
    exact AngularPullback.pull_comp _ ((smooth_pair smooth_middleClock).differentiable (by simp) _)
      ((CutRim.smooth_exteriorChord T).differentiable (by simp) _)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelExterior
