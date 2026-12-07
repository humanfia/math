import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutRim
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PrescribedEnds

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, RelativeCutCap.lean. -/

/-!
# Filling a prescribed two-point form on the cutting circle

Run the supported transport backwards from the rim, and average over the
exchange of the two points. The correction has zero collision trace.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RelativeCutCap

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace MeasureTheory
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange
open Submission.Obl.Configuration__existsClutchingPropagator (pull_add pull_smul pull_eq_of_value closed_pull)
open scoped ContDiff Manifold

noncomputable section

variable {T : CutTorus}

def time (s : ℝ) : ℝ := 1-CutCap.delay s
def diag (z : PolarChart) : Polars := (time z.1.1,z)
def pairDiag (z : PairChart) : Pairs := (time z.1.1,z)
def chart (z : PairChart) : Polars := diag (LocalPropagator.polarCoords z)

theorem smooth_time : ContDiff ℝ ∞ time := contDiff_const.sub CutCap.smooth_delay
theorem smooth_diag : ContDiff ℝ ∞ diag :=
  (smooth_time.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_id
theorem smooth_pairDiag : ContDiff ℝ ∞ pairDiag :=
  (smooth_time.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_id
theorem smooth_chart {z : PairChart} (hd : z.2.1 ≠ z.2.2) : ContDiffAt ℝ ∞ chart z :=
  smooth_diag.contDiffAt.comp z (LocalPropagator.smooth_polarCoords hd)

def moved (H : CutCap.Filling T) := CapTransport.Supported.form (CutRim.supported H)
def correction (H : CutCap.Filling T) := pull diag (sym (moved H))
def form (H : CutCap.Filling T) : ThreeForm PolarChart := CutCap.form H + correction H

theorem regular_correction (H : CutCap.Filling T) {z : PolarChart} (hz : CanonicalPolar.Valid z) :
    ContDiffAt ℝ ∞ (correction H) z ∧ extDeriv (correction H) z = 0 := by
  have hr := sym_regular (moved H) (fun _ h ↦ CapTransport.Supported.form_regular _ h) (z := diag z) hz
  exact ⟨Prism.smooth_pull smooth_diag.contDiffAt hr.1,closed_pull smooth_diag.contDiffAt hr.1 hr.2⟩

theorem regular (H : CutCap.Filling T) {z : PolarChart} (hz : CanonicalPolar.Valid z) :
    ContDiffAt ℝ ∞ (form H) z ∧ extDeriv (form H) z = 0 := by
  obtain ⟨hs,hd⟩ := regular_correction H hz
  have hs' := CutCap.smooth_form H hz.1.2 hz.2.2
  refine ⟨hs'.add hs,?_⟩
  rw [form,extDeriv_add (hs'.differentiableAt (by simp)) (hs.differentiableAt (by simp)),CutCap.closed_form H hz.1.2 hz.2.2,hd,add_zero]

theorem interior_sum (H : CutCap.Filling T) :
    interior (form H) = interior (CutCap.form H) + interior (correction H) :=
  PrescribedEnds.pull_sum LocalPropagator.polarCoords _ _

theorem closed (H : CutCap.Filling T) {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    extDeriv (interior (form H)) z = 0 := by
  obtain ⟨hs,h⟩ := regular H (coords_valid (z := (0,z)) hq hd)
  exact closed_pull (LocalPropagator.smooth_polarCoords hd) hs h

theorem interior_correction (H : CutCap.Filling T) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (correction H) z = pull chart (sym (moved H)) z :=
  AngularPullback.pull_comp _ ((LocalPropagator.smooth_polarCoords hd).differentiableAt (by simp))
    (smooth_diag.differentiable (by simp) _)

theorem exchange_chart : exchangePolar ∘ chart = chart ∘ ExteriorModel.swap :=
  funext fun w ↦ congrFun exchange_coordinates (pairDiag w)

theorem symmetric_correction (H : CutCap.Filling T) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    pull ExteriorModel.swap (interior (correction H)) z = interior (correction H) z := by
  rw [pull_eq_of_value _ (x := z) (interior_correction H (z := ExteriorModel.swap z) hd.symm),
    interior_correction H hd,
    pull_commute (sym (moved H)) exchange_chart.symm ExteriorModel.smooth_swap.contDiffAt
      (smooth_chart (z := ExteriorModel.swap z) hd.symm) (smooth_chart hd) smooth_exchangePolar.contDiffAt]
  exact pull_eq_of_value _ (sym_exchange _ _)

theorem symmetric (H : CutCap.Filling T) {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    pull ExteriorModel.swap (interior (form H)) z = interior (form H) z := by
  rw [interior_sum,PrescribedEnds.pull_sum,Pi.add_apply,Pi.add_apply,CutCap.symmetric H hq.2 hd,
    symmetric_correction H hd]

theorem sym_collision (A : CapTransport.SupportedForm) {w : Pairs} (hq : w.2.1 ∈ square) (hu : w.2.2.2 ≠ 0) :
    pull EndTransport.cylCollision (sym (CapTransport.Supported.form A)) w = 0 := by
  have he : exchangePolar ∘ EndTransport.cylCollision = EndTransport.cylCollision ∘ negateDirection := by
    funext z
    simp [exchangePolar,EndTransport.cylCollision,CanonicalPolar.collision,negateDirection,reversePolar]
  unfold sym
  rw [pull_smul,pull_add,CapTransport.Supported.form_collision A hq hu,
    pull_commute _ he EndTransport.smooth_cylCollision.contDiffAt smooth_exchangePolar.contDiffAt
      smooth_negateDirection.contDiffAt EndTransport.smooth_cylCollision.contDiffAt,
    show pull negateDirection (pull EndTransport.cylCollision (CapTransport.Supported.form A)) w = 0 from
      Prism.pull_eq_zero (CapTransport.Supported.form_collision A (w := negateDirection w) hq (neg_ne_zero.mpr hu)),
    zero_add,smul_zero]

theorem collision (H : CutCap.Filling T) {z : PairChart} (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    pull FamilyCollision.normalizedCollision (form H) z =
      pull (fun w : PairChart ↦ CutCap.capFrame H (w.1,w.2.1) w.2.2) DiskAngular.normalizedAngular z := by
  have hj := FamilyCollision.smooth_normalizedCollision hu
  let g (w : PairChart) : Pairs := (time w.1.1,w.1,w.2.1,normalize w.2.2)
  have hn := (AngularPullback.smooth_normalize hu).comp z (f := fun w : PairChart ↦ w.2.2) (by fun_prop)
  have hg : ContDiffAt ℝ ∞ g z :=
    (smooth_time.comp (contDiff_fst.comp contDiff_fst)).contDiffAt.prodMk
      (contDiffAt_fst.prodMk ((contDiffAt_fst.comp z contDiffAt_snd).prodMk hn))
  have h : pull FamilyCollision.normalizedCollision (correction H) z = 0 := by
    unfold correction
    rw [pull_commute _ (show diag ∘ FamilyCollision.normalizedCollision = EndTransport.cylCollision ∘ g from rfl)
      hj smooth_diag.contDiffAt hg EndTransport.smooth_cylCollision.contDiffAt]
    exact Prism.pull_eq_zero (sym_collision (CutRim.supported H) (w := g z) hq ((normalize_eq_zero_iff _).not.mpr hu))
  rw [form,PrescribedEnds.pull_sum,Pi.add_apply,h,add_zero,CutCap.collision H hq.2 hu]

def bound (T : CutTorus) : ℝ := 3*CutRim.bound T+4

theorem exterior (H : CutCap.Filling T) {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2)
    (he : bound T < ExteriorModel.extent z) : interior (form H) z =
      pull (fun w : PairChart ↦ w.2.2-w.2.1) DiskAngular.normalizedAngular z := by
  have he' : bound T < ExteriorModel.extent (ExteriorModel.swap z) := by
    simpa only [ExteriorModel.extent,ExteriorModel.swap,Prod.swap,max_comm ‖z.2.2‖ ‖z.2.1‖] using he
  have hbound : 14 ≤ CutRim.bound T := le_max_right .. 
  have hfar := CutCap.exterior H hq.2 hd (show 14 < ExteriorModel.extent z by unfold bound at he; linarith)
  have hs : moved H (chart z) = 0 := CapTransport.Supported.form_far (CutRim.supported H) (time z.1.1) hq hd he
  have ht : moved H (exchangePolar (chart z)) = 0 := by
    rw [show exchangePolar (chart z) = chart (ExteriorModel.swap z) from congrFun exchange_chart z]
    exact CapTransport.Supported.form_far (CutRim.supported H) (time z.1.1) hq hd.symm he'
  rw [interior_sum,Pi.add_apply,hfar,interior_correction H hd]
  apply add_eq_left.mpr
  apply Prism.pull_eq_zero (f := chart)
  change (1/2:ℝ) • (moved H (chart z) + Prism.pull exchangePolar (moved H) (chart z)) = 0
  rw [hs,Prism.pull_eq_zero ht,add_zero,smul_zero]

theorem center_correction (H : CutCap.Filling T) {z : PolarChart} (hs : z.1.1 ≤ 1/3) :
    correction H z = 0 := by
  have h : time z.1.1 = 1 := by simp [time,CutCap.delay_center hs]
  apply Prism.pull_eq_zero (f := diag)
  change (1/2:ℝ) • (moved H (diag z) + Prism.pull exchangePolar (moved H) (diag z)) = 0
  rw [show moved H (diag z) = 0 from CapTransport.Supported.form_finish _ (z := diag z) h,
    Prism.pull_eq_zero (show moved H (exchangePolar (diag z)) = 0 from
      CapTransport.Supported.form_finish _ (z := exchangePolar (diag z)) h),add_zero,smul_zero]

theorem center (H : CutCap.Filling T) {z : PolarChart} (hs : z.1.1 < 1/3) :
    form H z = pull (fun w : PolarChart ↦ w.2.2.2) DiskAngular.normalizedAngular z := by
  have hv : CutCap.vector H =ᶠ[𝓝 z] fun w ↦ w.2.2.2 := by
    filter_upwards [(isOpen_lt (f := fun w : PolarChart ↦ w.1.1) (g := fun _ ↦ 1/3)
      (by fun_prop) continuous_const).mem_nhds hs] with w hw
    simp [CutCap.vector,CutCap.parameter,CutCap.delay_center hw.le,H.center]
  change CutCap.form H z + correction H z = _
  rw [center_correction H hs.le,add_zero]
  exact CanonicalPolar.pull_congr_eventually hv DiskAngular.normalizedAngular


theorem rim_pair (H : CutCap.Filling T) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (CutRim.difference H) z =
      pull (CutRim.pairAt 0) (interior T.form) z - pull (CutRim.pairAt 1) (interior (CutCap.form H)) z := by
  change Prism.pull LocalPropagator.polarCoords (CutRim.trace 0 T.form - CutRim.trace 1 (CutCap.form H)) z = _
  rw [IntervalPrimitive.pull_sub,Pi.sub_apply]
  exact congrArg₂ (· - ·) (CutRim.trace_pair 0 _ hd) (CutRim.trace_pair 1 _ hd)

theorem symmetric_slice (s : ℝ) (a : ThreeForm PairChart) {z : PairChart}
    (ha : pull ExteriorModel.swap a (CutRim.pairAt s z) = a (CutRim.pairAt s z)) :
    pull ExteriorModel.swap (pull (CutRim.pairAt s) a) z = pull (CutRim.pairAt s) a z := by
  rw [pull_commute _ (show CutRim.pairAt s ∘ ExteriorModel.swap = ExteriorModel.swap ∘ CutRim.pairAt s from rfl)
    ExteriorModel.smooth_swap.contDiffAt (CutRim.smooth_pairAt s).contDiffAt (CutRim.smooth_pairAt s).contDiffAt
    ExteriorModel.smooth_swap.contDiffAt]
  exact pull_eq_of_value _ ha

theorem rim_symmetric (H : CutCap.Filling T) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1) (hd : z.2.1 ≠ z.2.2) :
    pull ExteriorModel.swap (interior (CutRim.difference H)) z = interior (CutRim.difference H) z := by
  let d := pull (CutRim.pairAt 0) (interior T.form) - pull (CutRim.pairAt 1) (interior (CutCap.form H))
  have h : ∀ {w : PairChart}, w.2.1 ≠ w.2.2 → interior (CutRim.difference H) w = d w := rim_pair H
  rw [pull_eq_of_value ExteriorModel.swap (x := z) (h (w := ExteriorModel.swap z) hd.symm),rim_pair H hd]
  change Prism.pull ExteriorModel.swap (_-_) z = _
  rw [IntervalPrimitive.pull_sub,Pi.sub_apply]
  exact congrArg₂ (· - ·) (symmetric_slice 0 _ (T.symmetric (CutRim.pairAt 0 z) ⟨by simp [CutRim.pairAt],ht⟩ hd))
    (symmetric_slice 1 _ (CutCap.symmetric H (z := CutRim.pairAt 1 z) ht hd))

theorem raw_at_rim (H : CutCap.Filling T) {z : PairChart} (hq : z.1 ∈ square) (hs : 2/3 ≤ z.1.1)
    (hd : z.2.1 ≠ z.2.2) : pull chart (moved H) z = interior (CutRim.difference H) z := by
  have h : (chart z).1 = 0 := by change 1-CutCap.delay z.1.1 = 0; rw [CutCap.delay_rim hs,sub_self]
  have hh := CapTransport.Supported.form_start (CutRim.supported H) (z := chart z) h (coords_valid (z := pairDiag z) hq hd)
  change pull chart (CapTransport.Supported.form (CutRim.supported H)) z = _
  rw [pull_eq_of_value chart hh,AngularPullback.pull_comp _ ((smooth_chart hd).differentiableAt (by simp)) differentiableAt_snd]
  rfl

theorem correction_at_rim (H : CutCap.Filling T) {z : PairChart} (hq : z.1 ∈ square)
    (hs : 2/3 ≤ z.1.1) (hd : z.2.1 ≠ z.2.2) : interior (correction H) z = interior (CutRim.difference H) z := by
  rw [interior_correction H hd]
  unfold sym
  rw [pull_smul,pull_add,pull_commute _ exchange_chart (smooth_chart hd) smooth_exchangePolar.contDiffAt
    ExteriorModel.smooth_swap.contDiffAt (smooth_chart (z := ExteriorModel.swap z) hd.symm)]
  rw [raw_at_rim H hq hs hd,pull_eq_of_value ExteriorModel.swap (x := z) (raw_at_rim H (z := ExteriorModel.swap z) hq hs hd.symm),
    rim_symmetric H hq.2 hd]
  module

theorem cap_flat_rim (H : CutCap.Filling T) {z : PairChart} (hs : 2/3 < z.1.1) (hd : z.2.1 ≠ z.2.2) :
    interior (CutCap.form H) z = pull (CutRim.pairAt 1) (interior (CutCap.form H)) z := by
  rw [CutCap.interior_eq H hd,
    pull_eq_of_value (CutRim.pairAt 1) (x := z) (CutCap.interior_eq H (z := CutRim.pairAt 1 z) hd),
    AngularPullback.pull_comp _ ((CutRim.smooth_pairAt 1).differentiable (by simp) _)
      ((CutCap.smooth_pairVector H (z := CutRim.pairAt 1 z) hd).differentiableAt (by simp))]
  apply CanonicalPolar.pull_congr_eventually _ _
  filter_upwards [(isOpen_lt (f := fun _ : PairChart ↦ 2/3) (g := fun w ↦ w.1.1)
    continuous_const (by fun_prop)).mem_nhds hs] with w hw
  rw [Function.comp_apply,CutCap.pair_formula,CutCap.pair_formula]
  simp [CutRim.pairAt,CutCap.delay_rim hw.le,CutCap.delay_rim (s := 1) (by norm_num),RayExtension.pairWeight]

/-- On the entire outer collar the cap has exactly the prescribed two-point
form, pulled back from the cutting circle with all tangential slots. -/
theorem rim (H : CutCap.Filling T) {z : PairChart} (hq : z.1 ∈ square)
    (hs : 2/3 < z.1.1) (hd : z.2.1 ≠ z.2.2) : interior (form H) z = pull (CutRim.pairAt 0) (interior T.form) z := by
  rw [interior_sum,Pi.add_apply,correction_at_rim H hq hs.le hd,rim_pair H hd,cap_flat_rim H hs hd]
  abel

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RelativeCutCap
