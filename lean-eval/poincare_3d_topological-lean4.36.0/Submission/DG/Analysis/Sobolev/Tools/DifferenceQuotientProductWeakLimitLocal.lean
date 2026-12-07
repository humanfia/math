-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Tools/DifferenceQuotientProductCutoff.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialGraph.lean, DifferentialGeometry/Analysis/Sobolev/Tools/SteklovAverage.lean, DifferentialGeometry/Analysis/Integration/Lp/SpatialSteklov.lean, DifferentialGeometry/Analysis/Sobolev/Tools/DifferenceQuotientProductWeakLimit.lean, DifferentialGeometry/Analysis/Sobolev/Tools/DifferenceQuotientProductWeakLimitLocal.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.Prod
import Submission.DG.Analysis.Sobolev.Tools.DifferenceQuotientBounds
import Submission.DG.Analysis.Integration.LpNorm
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Closedness
import Submission.DG.Analysis.Integration.Lp.Product
import Submission.DG.Analysis.InnerProductSpace.WeakCompactness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Submission.DG.Analysis.Sobolev.Tools.DifferenceQuotient
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/DifferenceQuotientProductCutoff.lean ======
section


noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "ν" => μ.prod (volume : Measure E)

private local instance : MeasurableSpace E := WithLp.measurableSpace 2 (Fin d → ℝ)

private theorem memLp_spatial_diffQuot {w : Z × E → ℝ} (hw : MemLp w 2 ν)
    (k : Fin d) (h : ℝ) :
    MemLp (fun p : Z × E => diffQuot k h (fun x => w (p.1, x)) p.2) 2 ν := by
  by_cases hh : h = 0
  · simp only [hh, diffQuot_zero_h, Pi.zero_apply]
    exact MemLp.zero
  have ht := hw.comp_measurePreserving ((MeasurePreserving.id μ).prod
    (measurePreserving_add_right volume (h • EuclideanSpace.single k (1 : ℝ))))
  have hb := (ht.sub hw).const_smul h⁻¹
  convert hb using 1
  funext p
  rw [diffQuot_apply_of_ne k hh]
  change (w (p.1, p.2 + h • EuclideanSpace.single k 1) - w p) / h =
    h⁻¹ * (w (p.1, p.2 + h • EuclideanSpace.single k 1) - w p)
  ring

omit [SFinite μ] in
private theorem memLp_spatial_mul_cutoff {w : Z × E → ℝ} (hw : MemLp w 2 ν)
    {η : E → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η) :
    MemLp (fun p : Z × E => η p.2 * w p) 2 ν := by
  obtain ⟨A, hA⟩ := hηc.exists_bound_of_continuous hη
  apply hw.of_le_mul (c := A) ((hη.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable.mul
    hw.aestronglyMeasurable)
  exact Eventually.of_forall fun p => by
    change ‖η p.2 * w p‖ ≤ A * ‖w p‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA p.2) (norm_nonneg _)

theorem eLpNorm_spatial_diffQuot_cutoff_mul_le
    {w : Z × E → ℝ} (hw : MemLp w 2 ν)
    {η : E → ℝ} (hη : Continuous η)
    (k : Fin d) (h : ℝ) {L : ℝ} (hL : ∀ x, |diffQuot k h η x| ≤ L) :
    eLpNorm (fun p : Z × E => diffQuot k h (fun x => η x * w (p.1, x)) p.2) 2 ν ≤
      eLpNorm (fun p : Z × E => η p.2 * diffQuot k h (fun x => w (p.1, x)) p.2) 2 ν +
        ENNReal.ofReal L * eLpNorm w 2 ν := by
  let f : Z × E → ℝ := fun p => η p.2 * diffQuot k h (fun x => w (p.1, x)) p.2
  let g : Z × E → ℝ := fun p => diffQuot k h η p.2 * w (p.1, p.2 + h • EuclideanSpace.single k 1)
  have htrans := (MeasurePreserving.id μ).prod
    (measurePreserving_add_right volume (h • EuclideanSpace.single k (1 : ℝ)))
  have ht : MemLp (fun p : Z × E => w (p.1, p.2 + h • EuclideanSpace.single k 1)) 2 ν :=
    hw.comp_measurePreserving htrans
  have hgm : AEStronglyMeasurable g ν :=
    (((continuous_diffQuot_of_continuous k h hη).stronglyMeasurable.comp_measurable
      measurable_snd).aestronglyMeasurable).mul ht.aestronglyMeasurable
  have hgb : ∀ᵐ p ∂ν, ‖g p‖ ≤ L * ‖w (p.1, p.2 + h • EuclideanSpace.single k 1)‖ :=
    Eventually.of_forall fun p => by
      dsimp only [g]
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hL p.2) (norm_nonneg _)
  have heq : (fun p : Z × E => diffQuot k h (fun x => η x * w (p.1, x)) p.2) = f + g := by
    funext p
    by_cases hh : h = 0
    · simp only [hh, diffQuot_zero_h, Pi.zero_apply, f, g, mul_zero, zero_mul, Pi.add_apply, add_zero]
    · simp only [diffQuot_apply_of_ne k hh, Pi.add_apply, f, g]
      ring
  rw [heq]
  calc
    _ ≤ eLpNorm f 2 ν + eLpNorm g 2 ν := eLpNorm_add_le (by norm_num)
    _ ≤ eLpNorm f 2 ν + ENNReal.ofReal L *
        eLpNorm (fun p : Z × E => w (p.1, p.2 + h • EuclideanSpace.single k 1)) 2 ν :=
      add_le_add_right (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hgm hgb 2) _
    _ = _ := by
      have he := eLpNorm_comp_measurePreserving (p := 2) hw.aestronglyMeasurable htrans
      exact congrArg (fun z => eLpNorm f 2 ν + ENNReal.ofReal L * z) he

theorem exists_uniform_eLpNorm_spatial_diffQuot_cutoff_mul_le
    {η : E → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {w : Z × E → ℝ}, MemLp w 2 ν →
      ∀ (k : Fin d) (h : ℝ),
      eLpNorm (fun p : Z × E => diffQuot k h (fun x => η x * w (p.1, x)) p.2) 2 ν ≤
        eLpNorm (fun p : Z × E => η p.2 * diffQuot k h (fun x => w (p.1, x)) p.2) 2 ν +
          ENNReal.ofReal L * eLpNorm w 2 ν := by
  obtain ⟨L, hL⟩ := (hηc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hη.continuous_fderiv (by norm_num))
  have hL0 : 0 ≤ L := (norm_nonneg (fderiv ℝ η 0)).trans (hL 0)
  refine ⟨L, hL0, ?_⟩
  intro w hw k h
  apply eLpNorm_spatial_diffQuot_cutoff_mul_le hw hη.continuous k h
  intro x
  exact abs_diffQuot_le_of_norm_fderiv_le (fun y _ => hη.differentiable_one y)
    (fun y _ => hL y) k h (subset_univ _)

theorem exists_uniform_integral_sq_spatial_diffQuot_cutoff_mul_le
    {η : E → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {w : Z × E → ℝ} (hw : MemLp w 2 ν)
      (k : Fin d) (h : ℝ),
      (∫ t, ∫ x, (diffQuot k h (fun y => η y * w (t, y)) x)^2 ∂volume ∂μ) ≤
        2 * (∫ t, ∫ x, (η x * diffQuot k h (fun y => w (t, y)) x)^2 ∂volume ∂μ) +
          L * ‖hw.toLp w‖^2 := by
  obtain ⟨L, hL, hbound⟩ := exists_uniform_eLpNorm_spatial_diffQuot_cutoff_mul_le
    (μ := μ) hη hηc
  refine ⟨2 * L^2, by positivity, ?_⟩
  intro w hw k h
  let f : Z × E → ℝ := fun p => diffQuot k h (fun x => η x * w (p.1, x)) p.2
  let g : Z × E → ℝ := fun p => η p.2 * diffQuot k h (fun x => w (p.1, x)) p.2
  have hf : MemLp f 2 ν := memLp_spatial_diffQuot (memLp_spatial_mul_cutoff hw hη.continuous hηc) k h
  have hg : MemLp g 2 ν := memLp_spatial_mul_cutoff (memLp_spatial_diffQuot hw k h) hη.continuous hηc
  have hb : (eLpNorm f 2 ν).toReal ≤ (eLpNorm g 2 ν).toReal + L * (eLpNorm w 2 ν).toReal := by
    have hnorm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hg.eLpNorm_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.eLpNorm_ne_top⟩)
        (hbound hw k h)
    rw [ENNReal.toReal_add hg.eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.eLpNorm_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at hnorm
    exact hnorm
  have hs : (eLpNorm f 2 ν).toReal^2 ≤
      2 * (eLpNorm g 2 ν).toReal^2 + 2 * L^2 * (eLpNorm w 2 ν).toReal^2 := by
    have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hb 2
    nlinarith [sq_nonneg ((eLpNorm g 2 ν).toReal - L * (eLpNorm w 2 ν).toReal)]
  rw [← Analysis.Integration.integral_sq_eq_l2 hf, ← Analysis.Integration.integral_sq_eq_l2 hg] at hs
  rw [integral_prod _ hf.integrable_sq, integral_prod _ hg.integrable_sq] at hs
  simpa only [Lp.norm_toLp] using hs

theorem exists_cutoff_toLp_spatial_diffQuot_uniform_bound
    {η : E → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {w : Z × E → ℝ}, MemLp w 2 ν →
      ∀ (k : Fin d) {C r : ℝ}, 0 ≤ C →
      (∀ h : ℝ, 0 < |h| → |h| ≤ r →
        eLpNorm (fun p : Z × E => η p.2 * diffQuot k h (fun x => w (p.1, x)) p.2)
          2 ν ≤ ENNReal.ofReal C) →
      ∃ u : Lp ℝ 2 ν, (u : Z × E → ℝ) =ᵐ[ν] (fun p => η p.2 * w p) ∧
        ∀ h : ℝ, 0 < |h| → |h| ≤ r →
        eLpNorm (fun p : Z × E => diffQuot k h (fun x => u (p.1, x)) p.2) 2 ν ≤
          ENNReal.ofReal (C + L * (eLpNorm w 2 ν).toReal) := by
  obtain ⟨L, hL, hbound⟩ := exists_uniform_eLpNorm_spatial_diffQuot_cutoff_mul_le
    (μ := μ) hη hηc
  refine ⟨L, hL, ?_⟩
  intro w hw k C r hC hlocal
  have hcut := memLp_spatial_mul_cutoff hw hη.continuous hηc
  let u : Lp ℝ 2 ν := hcut.toLp (fun p => η p.2 * w p)
  have hueq : (u : Z × E → ℝ) =ᵐ[ν] fun p => η p.2 * w p := hcut.coeFn_toLp
  refine ⟨u, hueq, ?_⟩
  intro h hh hhr
  have htrans := (MeasurePreserving.id μ).prod
    (measurePreserving_add_right volume (h • EuclideanSpace.single k (1 : ℝ)))
  have hdq : (fun p : Z × E => diffQuot k h (fun x => u (p.1, x)) p.2) =ᵐ[ν]
      fun p : Z × E => diffQuot k h (fun x => η x * w (p.1, x)) p.2 := by
    have hshift := htrans.quasiMeasurePreserving.ae_eq_comp hueq
    filter_upwards [hueq, hshift] with p hp hps
    have hp' : u (p.1, p.2) = η p.2 * w (p.1, p.2) := hp
    have hps' : u (p.1, p.2 + h • EuclideanSpace.single k 1) =
        η (p.2 + h • EuclideanSpace.single k 1) * w (p.1, p.2 + h • EuclideanSpace.single k 1) := hps
    simp only [diffQuot_apply_of_ne k (abs_pos.mp hh), hp', hps']
  rw [eLpNorm_congr_ae hdq]
  calc
    _ ≤ eLpNorm (fun p : Z × E => η p.2 * diffQuot k h (fun x => w (p.1, x)) p.2) 2 ν +
        ENNReal.ofReal L * eLpNorm w 2 ν := hbound hw k h
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal L * eLpNorm w 2 ν :=
      add_le_add_left (hlocal h hh hhr) _
    _ = _ := by
      rw [ENNReal.ofReal_add hC (mul_nonneg hL ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul hL, ENNReal.ofReal_toReal hw.eLpNorm_ne_top]

theorem exists_cutoff_toLp_spatial_diffQuot_uniform_bound_of_integral_sq
    {η : E → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {w : Z × E → ℝ}, MemLp w 2 ν →
      ∀ (k : Fin d) {C r : ℝ},
      (∀ h : ℝ, 0 < |h| → |h| ≤ r →
        (∫ t, ∫ x, (η x * diffQuot k h (fun y => w (t, y)) x)^2 ∂volume ∂μ) ≤ C) →
      ∃ u : Lp ℝ 2 ν, (u : Z × E → ℝ) =ᵐ[ν] (fun p => η p.2 * w p) ∧
        ∀ h : ℝ, 0 < |h| → |h| ≤ r →
        eLpNorm (fun p : Z × E => diffQuot k h (fun x => u (p.1, x)) p.2) 2 ν ≤
          ENNReal.ofReal (Real.sqrt C + L * (eLpNorm w 2 ν).toReal) := by
  obtain ⟨L, hL, hbound⟩ := exists_cutoff_toLp_spatial_diffQuot_uniform_bound (μ := μ) hη hηc
  refine ⟨L, hL, ?_⟩
  intro w hw k C r hlocal
  apply hbound hw k (Real.sqrt_nonneg C)
  intro h hh hr
  let f : Z × E → ℝ := fun p => η p.2 * diffQuot k h (fun x => w (p.1, x)) p.2
  have hf : MemLp f 2 ν := memLp_spatial_mul_cutoff (memLp_spatial_diffQuot hw k h) hη.continuous hηc
  have hs : (eLpNorm f 2 ν).toReal^2 ≤ C := by
    rw [← Analysis.Integration.integral_sq_eq_l2 hf, integral_prod _ hf.integrable_sq]
    exact hlocal h hh hr
  have hsqrt := Real.le_sqrt_of_sq_le hs
  calc
    _ = ENNReal.ofReal (eLpNorm f 2 ν).toReal := (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm
    _ ≤ ENNReal.ofReal (Real.sqrt C) := ENNReal.ofReal_le_ofReal hsqrt

omit [MeasurableSpace Z] in
private theorem spatial_indicator_eq_indicator_prod (Ω : Set E) (w : Z × E → ℝ) :
    (fun p : Z × E => Ω.indicator (fun x => w (p.1, x)) p.2) =
      (univ ×ˢ Ω).indicator w := by
  funext p
  by_cases hp : p.2 ∈ Ω
  · simp only [indicator_of_mem hp,
      indicator_of_mem (show p ∈ univ ×ˢ Ω from ⟨mem_univ _, hp⟩)]
  · simp only [indicator_of_notMem hp,
      indicator_of_notMem (show p ∉ univ ×ˢ Ω from fun h => hp h.2)]

private theorem memLp_spatial_indicator {Ω : Set E} (hΩ : MeasurableSet Ω)
    {w : Z × E → ℝ} (hw : MemLp w 2 (μ.prod (volume.restrict Ω))) :
    MemLp (fun p : Z × E => Ω.indicator (fun x => w (p.1, x)) p.2) 2 ν := by
  rw [spatial_indicator_eq_indicator_prod]
  apply (memLp_indicator_iff_restrict (MeasurableSet.univ.prod hΩ).nullMeasurableSet).mpr
  simpa only [← Measure.prod_restrict, Measure.restrict_univ] using hw

private theorem eLpNorm_spatial_indicator {Ω : Set E} (hΩ : MeasurableSet Ω)
    (w : Z × E → ℝ) :
    eLpNorm (fun p : Z × E => Ω.indicator (fun x => w (p.1, x)) p.2) 2 ν =
      eLpNorm w 2 (μ.prod (volume.restrict Ω)) := by
  rw [spatial_indicator_eq_indicator_prod,
    eLpNorm_indicator_eq_eLpNorm_restrict (MeasurableSet.univ.prod hΩ).nullMeasurableSet,
    ← Measure.prod_restrict, Measure.restrict_univ]

private theorem cutoff_mul_diffQuot_indicator_eq {Ω : Set E} {η w : E → ℝ}
    (k : Fin d) (h : ℝ) (hroom : cthickening |h| (tsupport η) ⊆ Ω) (x : E) :
    η x * diffQuot k h (Ω.indicator w) x = η x * diffQuot k h w x := by
  by_cases hηx : η x = 0
  · simp only [hηx, zero_mul]
  have hx := subset_tsupport η hηx
  have hxΩ := hroom (self_subset_cthickening _ hx)
  have hsΩ : x + h • EuclideanSpace.single k (1 : ℝ) ∈ Ω := by
    apply hroom
    apply closedBall_subset_cthickening hx |h|
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, le_refl]
  by_cases hh : h = 0
  · simp only [hh, diffQuot_zero_h, Pi.zero_apply]
  simp only [diffQuot_apply_of_ne k hh, indicator_of_mem hxΩ, indicator_of_mem hsΩ]

theorem exists_cutoff_toLp_spatial_diffQuot_uniform_bound_on
    {η : E → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {Ω : Set E}, MeasurableSet Ω →
      ∀ {w : Z × E → ℝ}, MemLp w 2 (μ.prod (volume.restrict Ω)) →
      ∀ (k : Fin d) {C r : ℝ}, cthickening r (tsupport η) ⊆ Ω →
      (∀ h : ℝ, 0 < |h| → |h| ≤ r →
        (∫ t, ∫ x, (η x * diffQuot k h (fun y => w (t, y)) x)^2 ∂volume ∂μ) ≤ C) →
      ∃ u : Lp ℝ 2 ν, (u : Z × E → ℝ) =ᵐ[ν] (fun p => η p.2 * w p) ∧
        ∀ h : ℝ, 0 < |h| → |h| ≤ r →
        eLpNorm (fun p : Z × E => diffQuot k h (fun x => u (p.1, x)) p.2) 2 ν ≤
          ENNReal.ofReal (Real.sqrt C + L * (eLpNorm w 2 (μ.prod (volume.restrict Ω))).toReal) := by
  obtain ⟨L, hL, hbound⟩ := exists_cutoff_toLp_spatial_diffQuot_uniform_bound_of_integral_sq
    (μ := μ) hη hηc
  refine ⟨L, hL, ?_⟩
  intro Ω hΩ w hw k C r hroom hlocal
  let W : Z × E → ℝ := fun p => Ω.indicator (fun x => w (p.1, x)) p.2
  have hW : MemLp W 2 ν := memLp_spatial_indicator hΩ hw
  have hηs : tsupport η ⊆ Ω := (self_subset_cthickening _).trans hroom
  have hcut : (fun p : Z × E => η p.2 * W p) = fun p => η p.2 * w p := by
    funext p
    by_cases hp : p.2 ∈ Ω
    · simp only [W, indicator_of_mem hp]
    · simp only [W, indicator_of_notMem hp, mul_zero,
        image_eq_zero_of_notMem_tsupport (fun h => hp (hηs h)), zero_mul]
  have hb : ∀ h : ℝ, 0 < |h| → |h| ≤ r →
      (∫ t, ∫ x, (η x * diffQuot k h (fun y => W (t, y)) x)^2 ∂volume ∂μ) ≤ C := by
    intro h hh hr
    have heq : (fun t => ∫ x, (η x * diffQuot k h (fun y => W (t, y)) x)^2) =
        fun t => ∫ x, (η x * diffQuot k h (fun y => w (t, y)) x)^2 := by
      funext t
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (fun z : ℝ => z^2)
        (cutoff_mul_diffQuot_indicator_eq k h ((cthickening_mono hr _).trans hroom) x)
    rw [heq]
    exact hlocal h hh hr
  obtain ⟨u, hu, hub⟩ := hbound hW k hb
  refine ⟨u, ?_, ?_⟩
  · exact hu.trans (Eventually.of_forall fun p => congrFun hcut p)
  · intro h hh hr
    have hb := hub h hh hr
    simpa only [W, eLpNorm_spatial_indicator hΩ w] using hb

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/DifferenceQuotientProductCutoff.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialGraph.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]
variable {μ : Measure Z} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "X" => Lp ℝ p (μ.prod (volume.restrict Ω))

theorem ae_hasWeakPartialDeriv_of_tendsto_Lp
    (hp : p ≠ ⊤) (k : Fin d)
    {U V : ℕ → X} {u v : X}
    (hU : Tendsto U atTop (𝓝 u)) (hV : Tendsto V atTop (𝓝 v))
    (hweak : ∀ n, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => V n (t, x)) (fun x => U n (t, x)) Ω) :
    ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => v (t, x)) (fun x => u (t, x)) Ω := by
  obtain ⟨σ, hσ, hσU⟩ := Lp.exists_subseq_tendsto_eLpNorm_prodMk_left hp hU
  obtain ⟨τ, hτ, hτV⟩ := Lp.exists_subseq_tendsto_eLpNorm_prodMk_left hp
    (hV.comp hσ.tendsto_atTop)
  have hUi := ae_all_iff.mpr (fun n => (Lp.memLp (U n)).prodMk_left hp)
  have hVi := ae_all_iff.mpr (fun n => (Lp.memLp (V n)).prodMk_left hp)
  have hwi := ae_all_iff.mpr hweak
  filter_upwards [hσU, hτV, hUi, hVi, hwi,
    (Lp.memLp u).prodMk_left hp, (Lp.memLp v).prodMk_left hp]
    with t htU htV htUi htVi htweak htu htv
  exact hasWeakPartialDeriv_of_tendsto_eLpNorm (Fact.out : 1 ≤ p) k
    (fun n => htUi (σ (τ n))) (fun n => htVi (σ (τ n))) htu htv
    (fun n => htweak (σ (τ n))) (htU.comp hτ.tendsto_atTop) htV

theorem isClosed_setOf_ae_hasWeakPartialDeriv
    (hp : p ≠ ⊤) (k : Fin d) :
    IsClosed {w : X × X | ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => w.2 (t, x)) (fun x => w.1 (t, x)) Ω} := by
  apply isSeqClosed_iff_isClosed.mp
  intro w v hw hlim
  exact ae_hasWeakPartialDeriv_of_tendsto_Lp hp k
    ((continuous_fst.tendsto v).comp hlim) ((continuous_snd.tendsto v).comp hlim) hw

end DifferentialGeometry.Analysis.Sobolev.Euclidean


namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]
variable {μ : Measure Z} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "X" => Lp ℝ p (μ.prod (volume.restrict Ω))

omit [Fact (1 ≤ p)] in
private theorem coeFn_smul_add (a b : ℝ) (u v : X) :
    (a • u + b • v : X) =ᵐ[μ.prod (volume.restrict Ω)]
      fun z => a * u z + b * v z := by
  filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v]
    with z hz ha hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz ha hb
  rw [hz, ha, hb]

private theorem integral_linear_combination_mul
    {f g : E → ℝ}
    (hf : MemLp f p (volume.restrict Ω)) (hg : MemLp g p (volume.restrict Ω))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (a b : ℝ) :
    (∫ x in Ω, (a * f x + b * g x) * φ x) =
      a * (∫ x in Ω, f x * φ x) + b * (∫ x in Ω, g x * φ x) := by
  have hfφ : Integrable (fun x => f x * φ x) (volume.restrict Ω) :=
    (hf.locallyIntegrable (Fact.out : 1 ≤ p)).integrable_smul_right_of_hasCompactSupport hφ hφc
  have hgφ : Integrable (fun x => g x * φ x) (volume.restrict Ω) :=
    (hg.locallyIntegrable (Fact.out : 1 ≤ p)).integrable_smul_right_of_hasCompactSupport hφ hφc
  simp_rw [add_mul, mul_assoc]
  rw [integral_add (hfφ.const_mul a) (hgφ.const_mul b), integral_const_mul, integral_const_mul]

theorem convex_setOf_ae_hasWeakPartialDeriv
    (hp : p ≠ ⊤) (k : Fin d) :
    Convex ℝ {w : X × X | ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => w.2 (t, x)) (fun x => w.1 (t, x)) Ω} := by
  intro A hA B hB a b _ _ _
  have hleft := Measure.ae_ae_of_ae_prod (coeFn_smul_add a b A.1 B.1)
  have hright := Measure.ae_ae_of_ae_prod (coeFn_smul_add a b A.2 B.2)
  filter_upwards [hA, hB, hleft, hright,
    (Lp.memLp A.1).prodMk_left hp, (Lp.memLp A.2).prodMk_left hp,
    (Lp.memLp B.1).prodMk_left hp, (Lp.memLp B.2).prodMk_left hp]
    with t htA htB htleft htright hA₁ hA₂ hB₁ hB₂
  intro φ hφ hφc hφs
  have hdφ : Continuous (fun x : E => fderiv ℝ φ x (EuclideanSpace.single k 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφc := hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single k 1)
  change (∫ x in Ω, (a • A.1 + b • B.1 : X) (t, x) *
    fderiv ℝ φ x (EuclideanSpace.single k 1)) =
      -∫ x in Ω, (a • A.2 + b • B.2 : X) (t, x) * φ x
  calc
    _ = ∫ x in Ω, (a * A.1 (t, x) + b * B.1 (t, x)) *
        fderiv ℝ φ x (EuclideanSpace.single k 1) := by
      apply integral_congr_ae
      filter_upwards [htleft] with x hx
      rw [hx]
    _ = a * (∫ x in Ω, A.1 (t, x) * fderiv ℝ φ x (EuclideanSpace.single k 1)) +
        b * (∫ x in Ω, B.1 (t, x) * fderiv ℝ φ x (EuclideanSpace.single k 1)) :=
      integral_linear_combination_mul hA₁ hB₁ hdφ hdφc a b
    _ = -(a * (∫ x in Ω, A.2 (t, x) * φ x) + b * (∫ x in Ω, B.2 (t, x) * φ x)) := by
      rw [htA φ hφ hφc hφs, htB φ hφ hφc hφs]
      ring
    _ = -(∫ x in Ω, (a * A.2 (t, x) + b * B.2 (t, x)) * φ x) := by
      rw [integral_linear_combination_mul hA₂ hB₂ hφ.continuous hφc a b]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [htright] with x hx
      rw [hx]

theorem isClosed_toWeakSpace_setOf_ae_hasWeakPartialDeriv
    (hp : p ≠ ⊤) (k : Fin d) :
    IsClosed ((toWeakSpace ℝ (X × X)) ''
      {w : X × X | ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
        (fun x => w.2 (t, x)) (fun x => w.1 (t, x)) Ω}) := by
  rw [← closure_eq_iff_isClosed]
  rw [← (convex_setOf_ae_hasWeakPartialDeriv hp k).toWeakSpace_closure ℝ,
    (isClosed_setOf_ae_hasWeakPartialDeriv hp k).closure_eq]

theorem ae_hasWeakPartialDeriv_of_tendsto_weak
    (hp : p ≠ ⊤) (k : Fin d)
    {A : Type*} {l : Filter A} [NeBot l]
    {U V : A → X} {u v : X}
    (hlim : Tendsto (fun a => toWeakSpace ℝ (X × X) (U a, V a)) l
      (𝓝 (toWeakSpace ℝ (X × X) (u, v))))
    (hweak : ∀ᶠ a in l, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => V a (t, x)) (fun x => U a (t, x)) Ω) :
    ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => v (t, x)) (fun x => u (t, x)) Ω := by
  have hmem := (isClosed_toWeakSpace_setOf_ae_hasWeakPartialDeriv hp k).mem_of_tendsto hlim
    (hweak.mono fun a ha => ⟨(U a, V a), ha, rfl⟩)
  obtain ⟨w, hw, heq⟩ := hmem
  have hEq : w = (u, v) := (toWeakSpace ℝ (X × X)).injective heq
  subst w
  exact hw

end DifferentialGeometry.Analysis.Sobolev.Euclidean


namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]
variable {μ : Measure Z} {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "X" => Lp ℝ 2 (μ.prod (volume.restrict Ω))

private theorem tendsto_weak_prod_of_tendsto_inner
    {A : Type*} {l : Filter A} {U V : A → X} {u v : X}
    (hU : Tendsto U l (𝓝 u))
    (hV : ∀ z, Tendsto (fun a => inner ℝ (V a) z) l (𝓝 (inner ℝ v z))) :
    Tendsto (fun a => toWeakSpace ℝ (X × X) (U a, V a)) l
      (𝓝 (toWeakSpace ℝ (X × X) (u, v))) := by
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto _
    (separatingDual_iff_injective.mp (inferInstance : SeparatingDual ℝ (X × X)))).mpr
  intro F
  change Tendsto (fun a => F (U a, V a)) l (𝓝 (F (u, v)))
  let F₁ : X →L[ℝ] ℝ := F.comp (ContinuousLinearMap.inl ℝ X X)
  let F₂ : X →L[ℝ] ℝ := F.comp (ContinuousLinearMap.inr ℝ X X)
  have hF₂ (w : X) : F₂ w = inner ℝ w ((_root_.InnerProductSpace.toDual ℝ X).symm F₂) := by
    rw [real_inner_comm, _root_.InnerProductSpace.toDual_symm_apply]
  have h₂ : Tendsto (fun a => F₂ (V a)) l (𝓝 (F₂ v)) := by
    simpa only [hF₂] using hV ((_root_.InnerProductSpace.toDual ℝ X).symm F₂)
  have hsplit (x y : X) : F (x, y) = F₁ x + F₂ y := by
    change F (x, y) = F (x, 0) + F (0, y)
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  simpa only [hsplit, Function.comp_apply] using ((F₁.continuous.tendsto u).comp hU).add h₂

theorem exists_ae_hasWeakPartialDeriv_of_norm_bounded
    [TopologicalSpace.SeparableSpace X]
    (k : Fin d) {U V : ℕ → X} {u : X} {C : ℝ}
    (hU : Tendsto U atTop (𝓝 u)) (hV : ∀ n, ‖V n‖ ≤ C)
    (hweak : ∀ n, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => V n (t, x)) (fun x => U n (t, x)) Ω) :
    ∃ v : X, ‖v‖ ≤ C ∧ ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => v (t, x)) (fun x => u (t, x)) Ω := by
  obtain ⟨σ, v, hσ, hlim⟩ :=
    DifferentialGeometry.Analysis.InnerProductSpace.exists_weakly_convergent_subsequence_of_norm_bounded V hV
  have hC : 0 ≤ C := (norm_nonneg (V 0)).trans (hV 0)
  have hvC : ‖v‖ ≤ C := by
    have hvv : inner ℝ v v ≤ C * ‖v‖ := le_of_tendsto (hlim v) (Eventually.of_forall fun n =>
      (real_inner_le_norm (V (σ n)) v).trans (mul_le_mul_of_nonneg_right (hV (σ n)) (norm_nonneg v)))
    rw [real_inner_self_eq_norm_sq] at hvv
    nlinarith [norm_nonneg v]
  refine ⟨v, hvC, ?_⟩
  apply ae_hasWeakPartialDeriv_of_tendsto_weak (by norm_num) k
    (tendsto_weak_prod_of_tendsto_inner (hU.comp hσ.tendsto_atTop) hlim)
  exact Eventually.of_forall fun n => hweak (σ n)

end DifferentialGeometry.Analysis.Sobolev.Euclidean

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "X" => Lp ℝ p (volume.restrict Ω)

theorem isClosed_setOf_hasWeakPartialDeriv (i : Fin d) :
    IsClosed {w : X × X | DeGiorgi.HasWeakPartialDeriv i w.2 w.1 Ω} := by
  apply isSeqClosed_iff_isClosed.mp
  intro w v hw hlim
  exact hasWeakPartialDeriv_of_tendsto_eLpNorm (Fact.out : 1 ≤ p) i
    (fun n => Lp.memLp (w n).1) (fun n => Lp.memLp (w n).2)
    (Lp.memLp v.1) (Lp.memLp v.2) hw
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (w n).1) v.1).mp
      ((continuous_fst.tendsto v).comp hlim))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (w n).2) v.2).mp
      ((continuous_snd.tendsto v).comp hlim))

theorem hasWeakPartialDeriv_of_tendsto_Lp
    (i : Fin d) {A : Type*} {l : Filter A} [NeBot l] {U V : A → X} {u v : X}
    (hU : Tendsto U l (𝓝 u)) (hV : Tendsto V l (𝓝 v))
    (hweak : ∀ᶠ a in l, DeGiorgi.HasWeakPartialDeriv i (V a) (U a) Ω) :
    DeGiorgi.HasWeakPartialDeriv i v u Ω :=
  (isClosed_setOf_hasWeakPartialDeriv i).mem_of_tendsto (hU.prodMk_nhds hV) hweak

private theorem mapsTo_of_continuousOn_of_ae_mem
    {A B : Type*} [TopologicalSpace A] [MeasurableSpace A] [TopologicalSpace B]
    {μ : Measure A} [μ.IsOpenPosMeasure] {s : Set A} {C : Set B} {f : A → B}
    (hC : IsClosed C) (hf : ContinuousOn f s) (hs : s ⊆ closure (interior s))
    (hae : ∀ᵐ t ∂μ.restrict s, f t ∈ C) : MapsTo f s C := by
  have hi : MapsTo f (interior s) C := by
    have hbad : IsOpen (interior s ∩ f ⁻¹' Cᶜ) := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      exact inter_mem (isOpen_interior.mem_nhds hx.1)
        ((hf.continuousAt (mem_of_superset (isOpen_interior.mem_nhds hx.1) interior_subset))
          (hC.isOpen_compl.mem_nhds hx.2))
    have hnull : μ (interior s ∩ f ⁻¹' Cᶜ) = 0 := by
      have h := ae_imp_of_ae_restrict hae
      have hh : ∀ᵐ x ∂μ, x ∉ interior s ∩ f ⁻¹' Cᶜ := by
        filter_upwards [h] with x hx
        exact fun hx' => hx'.2 (hx (interior_subset hx'.1))
      simpa only [ae_iff, not_not, ofPred_mem_eq] using hh
    have hempty := hbad.eq_empty_of_measure_zero hnull
    intro x hx
    by_contra hnot
    have : x ∈ interior s ∩ f ⁻¹' Cᶜ := ⟨hx, hnot⟩
    simp only [hempty, mem_empty_iff_false] at this
  intro x hx
  have : NeBot (𝓝[interior s] x) := mem_closure_iff_nhdsWithin_neBot.mp (hs hx)
  exact hC.mem_of_tendsto ((hf x hx).mono interior_subset)
    (by
      filter_upwards [self_mem_nhdsWithin (a := x) (s := interior s)] with y hy
      exact hi hy)

theorem hasWeakPartialDeriv_of_continuousOn_Lp
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    {μ : Measure A} [μ.IsOpenPosMeasure] {s : Set A}
    (hs : s ⊆ closure (interior s)) (i : Fin d) (U V : A → X)
    (hU : ContinuousOn U s) (hV : ContinuousOn V s)
    (hweak : ∀ᵐ t ∂μ.restrict s, DeGiorgi.HasWeakPartialDeriv i (V t) (U t) Ω) :
    ∀ t ∈ s, DeGiorgi.HasWeakPartialDeriv i (V t) (U t) Ω :=
  mapsTo_of_continuousOn_of_ae_mem (isClosed_setOf_hasWeakPartialDeriv i)
    (hU.prodMk hV) hs hweak

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialGraph.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/SteklovAverage.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private local instance : MeasurableSpace E := WithLp.measurableSpace 2 (Fin d → ℝ)

private theorem integral_translate_congr_ae
    {w f : E → ℝ} (h : w =ᵐ[volume] f) (v : E) (a b : ℝ) :
    (fun x => ∫ r in a..b, w (x + r • v)) =ᵐ[volume]
      fun x => ∫ r in a..b, f (x + r • v) := by
  have hq : MeasureTheory.QuasiMeasurePreserving (fun p : E × ℝ => p.1 + p.2 • v)
      (volume.prod (volume.restrict (uIoc a b))) volume := by
    apply MeasureTheory.QuasiMeasurePreserving.prod_of_left (measurable_fst.add (measurable_snd.smul_const v)).aemeasurable
    exact Eventually.of_forall fun r =>
      (measurePreserving_add_right volume (r • v)).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hq.ae_eq_comp h)] with x hx
  exact intervalIntegral.integral_congr_ae_restrict hx

private theorem integral_norm_mul_norm_le_lp_norm
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ) :
    (∫ t, ‖u t‖ * ‖v t‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
  let uN : Lp ℝ 2 μ := (Lp.memLp u).norm.toLp (fun t => ‖u t‖)
  let vN : Lp ℝ 2 μ := (Lp.memLp v).norm.toLp (fun t => ‖v t‖)
  have hpair : (∫ t, ‖u t‖ * ‖v t‖ ∂μ) = inner ℝ uN vN := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp u).norm.coeFn_toLp, (Lp.memLp v).norm.coeFn_toLp]
      with t hu hv
    simp only [Real.inner_apply]
    change ‖u t‖ * ‖v t‖ = uN t * vN t
    rw [show uN t = ‖u t‖ from hu, show vN t = ‖v t‖ from hv]
  have hun : ‖uN‖ = ‖u‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable u), Lp.norm_def]
  have hvn : ‖vN‖ = ‖v‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable v), Lp.norm_def]
  rw [hpair, ← hun, ← hvn]
  exact real_inner_le_norm _ _

private theorem integral_norm_mul_norm_le
    {f g : E → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, ‖f x‖ * ‖g x‖) ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have heq : (∫ x, ‖f x‖ * ‖g x‖) = ∫ x, ‖hf.toLp f x‖ * ‖hg.toLp g x‖ := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  rw [heq]
  simpa only [Lp.norm_toLp] using integral_norm_mul_norm_le_lp_norm (hf.toLp f) (hg.toLp g)

private theorem integrable_translate_mul_prod
    {w φ : E → ℝ} (hw : StronglyMeasurable w) (hφ : StronglyMeasurable φ)
    (hwL : MemLp w 2 volume) (hφL : MemLp φ 2 volume) (v : E) (a b : ℝ) :
    Integrable (fun p : ℝ × E => w (p.2 + p.1 • v) * φ p.2)
      ((volume.restrict (uIoc a b)).prod volume) := by
  let _ : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by simp [Real.volume_uIoc]⟩
  have hm : StronglyMeasurable (fun p : ℝ × E => w (p.2 + p.1 • v) * φ p.2) :=
    (hw.comp_measurable (measurable_snd.add (measurable_fst.smul_const v))).mul
      (hφ.comp_measurable measurable_snd)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall fun r =>
      (hwL.comp_measurePreserving (measurePreserving_add_right volume (r • v))).integrable_mul hφL
  · apply Integrable.mono' (integrable_const
      ((eLpNorm w 2 volume).toReal * (eLpNorm φ 2 volume).toReal))
      hm.norm.aestronglyMeasurable.integral_prod_right'
    refine Eventually.of_forall fun r => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    simp only [norm_mul]
    have hb := integral_norm_mul_norm_le
      (hwL.comp_measurePreserving (measurePreserving_add_right volume (r • v))) hφL
    have he := eLpNorm_comp_measurePreserving (p := 2) hwL.aestronglyMeasurable
      (measurePreserving_add_right volume (r • v))
    rw [he] at hb
    exact hb

private theorem integral_translate_mul_eq_mul_translate
    (w φ : E → ℝ) (v : E) :
    (∫ x, w (x + v) * φ x) = ∫ x, w x * φ (x - v) := by
  have heq : (fun x => w (x + v) * φ x) = fun x =>
      (fun y => w y * φ (y - v)) (x + v) := by
    funext x
    simp only [add_sub_cancel_right]
  rw [heq]
  exact integral_add_right_eq_self (μ := (volume : Measure E)) (fun y => w y * φ (y - v)) v

private theorem integral_fderiv_shift_eq_sub
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v : E) (h : ℝ) (x : E) :
    (∫ r in (0 : ℝ)..h, fderiv ℝ φ (x - r • v) v) = φ x - φ (x - h • v) := by
  have hd (r : ℝ) : HasDerivAt (fun r => φ (x - r • v))
      (-fderiv ℝ φ (x - r • v) v) r := by
    have hline : HasDerivAt (fun r : ℝ => x - r • v) (-v) r := by
      have hsmul : HasDerivAt (fun r : ℝ => r • v) v r := by
        simpa using (hasDerivAt_id r).smul_const v
      exact hsmul.const_sub x
    have hdφ : HasFDerivAt φ (fderiv ℝ φ (x - r • v)) (x - r • v) :=
      (hφ.differentiable (by simp) _).hasFDerivAt
    rw [← map_neg]
    exact hdφ.comp_hasDerivAt r hline
  have hi : IntervalIntegrable (fun r : ℝ => fderiv ℝ φ (x - r • v) v) volume 0 h :=
    (((hφ.continuous_fderiv (by simp)).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi.neg
  rw [intervalIntegral.integral_neg] at he
  simpa only [zero_smul, sub_zero] using (neg_eq_iff_eq_neg.mp he).trans (neg_sub _ _)

private theorem hasWeakPartialDeriv_steklovAverage_of_stronglyMeasurable
    {w : E → ℝ} (hw : StronglyMeasurable w) (hwL : MemLp w 2 volume)
    (k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    DeGiorgi.HasWeakPartialDeriv k (diffQuot k h w)
      (fun x => h⁻¹ * ∫ r in (0 : ℝ)..h, w (x + r • EuclideanSpace.single k 1)) univ := by
  intro φ hφ hφc _
  let v : E := EuclideanSpace.single k 1
  let Dφ : E → ℝ := fun x => fderiv ℝ φ x v
  have hDφ : Continuous Dφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφc : HasCompactSupport Dφ := hφc.fderiv_apply (𝕜 := ℝ) v
  have hDφL : MemLp Dφ 2 volume := hDφ.memLp_of_hasCompactSupport hDφc
  have hleft := integrable_translate_mul_prod hw hDφ.stronglyMeasurable hwL hDφL v 0 h
  have hright : Integrable (fun p : ℝ × E => w p.2 * Dφ (p.2 - p.1 • v))
      ((volume.restrict (uIoc (0 : ℝ) h)).prod volume) := by
    have hi := integrable_translate_mul_prod hDφ.stronglyMeasurable hw hDφL hwL (-v) 0 h
    simpa only [smul_neg, ← sub_eq_add_neg, mul_comm] using hi
  have hpair : (∫ x, (h⁻¹ * ∫ r in (0 : ℝ)..h, w (x + r • v)) * Dφ x) =
      ∫ x, w x * diffQuot k (-h) φ x := by
    calc
      _ = h⁻¹ * ∫ x, ∫ r in (0 : ℝ)..h, w (x + r • v) * Dφ x := by
        simp_rw [intervalIntegral.integral_mul_const]
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by ring
      _ = h⁻¹ * ∫ r in (0 : ℝ)..h, ∫ x, w (x + r • v) * Dφ x :=
        congrArg (fun y : ℝ => h⁻¹*y) (intervalIntegral_integral_swap hleft).symm
      _ = h⁻¹ * ∫ r in (0 : ℝ)..h, ∫ x, w x * Dφ (x - r • v) := by
        congr 1
        apply intervalIntegral.integral_congr
        intro r _
        exact integral_translate_mul_eq_mul_translate w Dφ (r • v)
      _ = h⁻¹ * ∫ x, ∫ r in (0 : ℝ)..h, w x * Dφ (x - r • v) :=
        congrArg (fun y : ℝ => h⁻¹*y) (intervalIntegral_integral_swap hright)
      _ = h⁻¹ * ∫ x, w x * (φ x - φ (x - h • v)) := by
        congr 1
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        dsimp only
        rw [intervalIntegral.integral_const_mul]
        exact congrArg (fun y => w x * y) (integral_fderiv_shift_eq_sub hφ v h x)
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        dsimp only
        rw [diffQuot_apply_of_ne k (neg_ne_zero.mpr hh)]
        dsimp only [v]
        rw [neg_smul, ← sub_eq_add_neg]
        field_simp
        ring
  have hIBP := integral_diffQuot_mul_eq_neg_integral_mul_diffQuot k hh hwL
    (hφ.continuous.memLp_of_hasCompactSupport hφc : MemLp φ 2 volume)
  simp only [Measure.restrict_univ]
  change (∫ x, (h⁻¹ * ∫ r in (0 : ℝ)..h, w (x + r • v)) * Dφ x) = _
  rw [hpair, hIBP, neg_neg]

theorem hasWeakPartialDeriv_integral_translate
    {w : E → ℝ} (hw : MemLp w 2 volume) (k : Fin d) (h : ℝ) :
    DeGiorgi.HasWeakPartialDeriv k (diffQuot k h w)
      (fun x => h⁻¹ * ∫ r in (0 : ℝ)..h, w (x + r • EuclideanSpace.single k 1)) univ := by
  by_cases hh : h = 0
  · intro φ _ _ _
    simp only [hh, inv_zero, zero_mul, diffQuot_zero_h, Pi.zero_apply, integral_zero, neg_zero]
  let f : Lp ℝ 2 volume := hw.toLp w
  have hf := hasWeakPartialDeriv_steklovAverage_of_stronglyMeasurable
    (Lp.stronglyMeasurable f) (Lp.memLp f) k hh
  have heq : (f : E → ℝ) =ᵐ[volume] w := hw.coeFn_toLp
  have hav := integral_translate_congr_ae heq (EuclideanSpace.single k 1) 0 h
  have hdq : diffQuot k h f =ᵐ[volume] diffQuot k h w := by
    have ht := (measurePreserving_add_right volume (h • EuclideanSpace.single k 1)).quasiMeasurePreserving.ae_eq_comp heq
    filter_upwards [heq, ht] with x hx htx
    dsimp only [Function.comp_def] at htx
    simp only [diffQuot_apply_of_ne k hh, htx, hx]
  intro φ hφ hφc hφs
  have hi := hf φ hφ hφc hφs
  simp only [Measure.restrict_univ] at hi ⊢
  have heleft : (∫ x, (h⁻¹ * ∫ r in (0 : ℝ)..h, f (x + r • EuclideanSpace.single k 1)) *
      fderiv ℝ φ x (EuclideanSpace.single k 1)) =
      ∫ x, (h⁻¹ * ∫ r in (0 : ℝ)..h, w (x + r • EuclideanSpace.single k 1)) *
        fderiv ℝ φ x (EuclideanSpace.single k 1) := by
    apply integral_congr_ae
    filter_upwards [hav] with x hx
    rw [hx]
  have heright : (∫ x, diffQuot k h f x * φ x) = ∫ x, diffQuot k h w x * φ x := by
    apply integral_congr_ae
    filter_upwards [hdq] with x hx
    rw [hx]
  exact heleft.symm.trans (hi.trans (congrArg Neg.neg heright))

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/SteklovAverage.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/SpatialSteklov.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.Lp

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "X" => Lp ℝ 2 (μ.prod (volume : Measure E))

private theorem measurePreserving_spatialTranslate (v : E) :
    MeasurePreserving (fun p : Z × E => (p.1, p.2 + v)) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_right volume v)

def spatialTranslate (v : E) (u : X) : X :=
  compMeasurePreserving _ (measurePreserving_spatialTranslate v) u

theorem coeFn_spatialTranslate (v : E) (u : X) :
    spatialTranslate v u =ᵐ[μ.prod volume] fun p => u (p.1, p.2 + v) :=
  coeFn_compMeasurePreserving u (measurePreserving_spatialTranslate v)

@[simp] theorem norm_spatialTranslate (v : E) (u : X) : ‖spatialTranslate v u‖ = ‖u‖ :=
  norm_compMeasurePreserving u _

@[simp] theorem spatialTranslate_zero (u : X) : spatialTranslate 0 u = u := by
  simp only [spatialTranslate, add_zero, Prod.mk.eta]
  exact compMeasurePreserving_id_apply u

def spatialSteklovAverage (v : E) (h : ℝ) (u : X) : X :=
  h⁻¹ • ∫ r in (0 : ℝ)..h, spatialTranslate (r • v) u

theorem norm_spatialSteklovAverage_le (v : E) (h : ℝ) (u : X) :
    ‖spatialSteklovAverage v h u‖ ≤ ‖u‖ := by
  by_cases hh : h = 0
  · simp [spatialSteklovAverage, hh]
  have hhabs : |h| ≠ 0 := abs_ne_zero.mpr hh
  calc
    ‖spatialSteklovAverage v h u‖ = |h|⁻¹ * ‖∫ r in (0 : ℝ)..h, spatialTranslate (r • v) u‖ := by
      rw [spatialSteklovAverage, norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |h|⁻¹ * (‖u‖ * |h|) := by
      gcongr
      simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
        (fun r _ => (norm_spatialTranslate (r • v) u).le)
    _ = ‖u‖ := by field_simp

end MeasureTheory.Lp

namespace MeasureTheory.Lp

variable {d : ℕ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "X" => Lp ℝ 2 (μ.prod (volume : Measure E))

theorem continuous_spatialTranslate (u : X) : Continuous (fun v : E => spatialTranslate v u) := by
  let g : C(E, C(ℝ × E, ℝ × E)) := (ContinuousMap.mk
    (fun p : E × (ℝ × E) => (p.2.1, p.2.2 + p.1))
    ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).add continuous_fst))).curry
  exact continuous_const.compMeasurePreservingLp g.continuous
    (fun v => measurePreserving_spatialTranslate v) (by norm_num)

theorem tendsto_spatialSteklovAverage (v : E) (u : X) :
    Tendsto (fun h => spatialSteklovAverage v h u) (𝓝[≠] 0) (𝓝 u) := by
  have hc : Continuous (fun r : ℝ => spatialTranslate (r • v) u) :=
    (continuous_spatialTranslate u).comp (continuous_id.smul continuous_const)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 0) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [zero_smul, spatialTranslate_zero, spatialSteklovAverage, zero_add,
    intervalIntegral.integral_same, sub_zero] using hd.tendsto_slope_zero

end MeasureTheory.Lp


namespace MeasureTheory.Lp

variable {d : ℕ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => ℝ × E
local notation "ν" => μ.prod (volume : Measure E)
local notation "X" => Lp ℝ 2 ν

private def setIntegralContinuousLinearMap (S : Set Y) (hS : MeasurableSet S)
    (hvol : ν S ≠ ∞) : X →L[ℝ] ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing ν 2 2 (indicatorConstLp 2 hS hvol (1 : ℝ))

omit [IsLocallyFiniteMeasure μ] in
private theorem setIntegralContinuousLinearMap_apply (S : Set Y) (hS : MeasurableSet S)
    (hvol : ν S ≠ ∞) (u : X) :
    setIntegralContinuousLinearMap S hS hvol u = ∫ t in S, u t ∂ν := by
  rw [setIntegralContinuousLinearMap, ContinuousLinearMap.lpPairing_eq_integral]
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hvol) (c := (1 : ℝ))] with t ht
  rw [ContinuousLinearMap.lsmul_apply, ht]
  by_cases htS : t ∈ S
  · simp only [indicator_of_mem htS, one_smul]
  · simp only [indicator_of_notMem htS, zero_smul]

omit [IsLocallyFiniteMeasure μ] in
private theorem setIntegral_norm_le_mul_norm (S : Set Y) (hS : MeasurableSet S)
    (hvol : ν S ≠ ∞) (u : X) :
    (∫ t in S, ‖u t‖ ∂ν) ≤ ‖setIntegralContinuousLinearMap S hS hvol‖ * ‖u‖ := by
  let v : X := (Lp.memLp u).norm.toLp (fun t => ‖u t‖)
  have hnorm : ‖v‖ = ‖u‖ := by
    rw [show v = (Lp.memLp u).norm.toLp (fun t => ‖u t‖) from rfl, Lp.norm_toLp,
      eLpNorm_norm _ (Lp.memLp u).aestronglyMeasurable]
    rfl
  have heq : (∫ t in S, ‖u t‖ ∂ν) = setIntegralContinuousLinearMap S hS hvol v := by
    rw [setIntegralContinuousLinearMap_apply]
    exact integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp (Lp.memLp u).norm).symm)
  rw [heq]
  calc
    _ ≤ ‖setIntegralContinuousLinearMap S hS hvol v‖ := le_abs_self _
    _ ≤ ‖setIntegralContinuousLinearMap S hS hvol‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [hnorm]

private theorem integrable_translate_prod (u : X)
    (v : E) (a b : ℝ) {S : Set Y} (hS : MeasurableSet S) (hvol : ν S < ∞) :
    Integrable (fun q : ℝ × Y => u (q.2.1, q.2.2 + q.1 • v))
      ((volume.restrict (Ioc a b)).prod ((ν).restrict S)) := by
  let : IsFiniteMeasure ((ν).restrict S) := ⟨by simpa using hvol⟩
  have hmeas : StronglyMeasurable (fun q : ℝ × Y => u (q.2.1, q.2.2 + q.1 • v)) :=
    (Lp.stronglyMeasurable u).comp_measurable ((measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_snd).add (measurable_fst.smul_const v)))
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall fun r =>
      (((Lp.memLp u).comp_measurePreserving ((MeasurePreserving.id μ).prod (measurePreserving_add_right volume (r • v)))).restrict S).integrable (by norm_num)
  · apply Integrable.mono' (integrable_const (‖setIntegralContinuousLinearMap S hS hvol.ne‖ * ‖u‖))
      hmeas.norm.aestronglyMeasurable.integral_prod_right'
    refine Eventually.of_forall fun r => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (μ := (ν).restrict S) fun t : Y => norm_nonneg (u (t.1, t.2 + r • v)))]
    have heq : (∫ t in S, ‖u (t.1, t.2 + r • v)‖ ∂ν) = ∫ t in S, ‖spatialTranslate (r • v) u t‖ ∂ν :=
      integral_congr_ae (ae_restrict_of_ae ((coeFn_spatialTranslate (r • v) u).fun_comp norm).symm)
    rw [heq]
    exact (setIntegral_norm_le_mul_norm S hS hvol.ne (spatialTranslate (r • v) u)).trans_eq
      (by rw [norm_spatialTranslate])

private theorem coeFn_setIntegral_translate (u : X)
    (v : E) (a b : ℝ) :
    ((∫ r in Ioc a b, spatialTranslate (r • v) u : X) : Y → ℝ) =ᵐ[ν]
      fun t => ∫ r in Ioc a b, u (t.1, t.2 + r • v) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro S hS hvol
    let : IsFiniteMeasure ((ν).restrict S) := ⟨by simpa using hvol⟩
    exact ((Lp.memLp _).restrict S).integrable (by norm_num)
  · intro S hS hvol
    exact (integrable_translate_prod u v a b hS hvol).integral_prod_right
  · intro S hS hvol
    have htranslate : IntegrableOn (fun r => spatialTranslate (r • v) u) (Ioc a b) :=
      ((continuous_spatialTranslate u).comp (continuous_id.smul continuous_const)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← setIntegralContinuousLinearMap_apply S hS hvol.ne]
    rw [← ContinuousLinearMap.integral_comp_comm _ htranslate]
    calc
      _ = ∫ r in Ioc a b, ∫ t in S, u (t.1, t.2 + r • v) ∂ν := by
        apply integral_congr_ae
        refine Eventually.of_forall fun r => ?_
        dsimp only
        rw [setIntegralContinuousLinearMap_apply]
        exact integral_congr_ae (ae_restrict_of_ae (coeFn_spatialTranslate (r • v) u))
      _ = _ := integral_integral_swap (integrable_translate_prod u v a b hS hvol)

private theorem coeFn_intervalIntegral_translate (u : X)
    (v : E) (a b : ℝ) :
    ((∫ r in a..b, spatialTranslate (r • v) u : X) : Y → ℝ) =ᵐ[ν]
      fun t => ∫ r in a..b, u (t.1, t.2 + r • v) := by
  simp only [intervalIntegral]
  exact (coeFn_sub _ _).trans
    ((coeFn_setIntegral_translate u v a b).sub (coeFn_setIntegral_translate u v b a))

theorem coeFn_spatialSteklovAverage (v : E) (h : ℝ) (u : X) :
    spatialSteklovAverage v h u =ᵐ[ν]
      fun z => h⁻¹ * ∫ r in (0 : ℝ)..h, u (z.1, z.2 + r • v) := by
  rw [spatialSteklovAverage]
  filter_upwards [coeFn_smul (h⁻¹) (∫ r in (0 : ℝ)..h, spatialTranslate (r • v) u),
    coeFn_intervalIntegral_translate u v 0 h] with z hsmul hint
  rw [hsmul, Pi.smul_apply, hint, smul_eq_mul]

end MeasureTheory.Lp
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/SpatialSteklov.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/DifferenceQuotientProductWeakLimit.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.Lp

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "X" => Lp ℝ 2 (μ.prod (volume : Measure E))

def spatialDiffQuot (k : Fin d) (h : ℝ) (u : X) : X :=
  h⁻¹ • (spatialTranslate (h • EuclideanSpace.single k 1) u - u)

theorem coeFn_spatialDiffQuot (k : Fin d) (h : ℝ) (u : X) :
    spatialDiffQuot k h u =ᵐ[μ.prod volume] fun p =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h (fun x => u (p.1, x)) p.2 := by
  by_cases hh : h = 0
  · subst h
    simp only [spatialDiffQuot, inv_zero, zero_smul,
      DifferentialGeometry.Analysis.Sobolev.diffQuot_zero_h, Pi.zero_apply]
    exact coeFn_zero _ _ _
  filter_upwards [coeFn_smul h⁻¹ (spatialTranslate (h • EuclideanSpace.single k 1) u - u),
    coeFn_sub (spatialTranslate (h • EuclideanSpace.single k 1) u) u,
    coeFn_spatialTranslate (h • EuclideanSpace.single k 1) u] with p hsmul hsub htrans
  change (h⁻¹ • (spatialTranslate (h • EuclideanSpace.single k 1) u - u) : X) p = _
  rw [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, htrans,
    DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne k hh, smul_eq_mul]
  ring

theorem norm_spatialDiffQuot_eq (k : Fin d) (h : ℝ) (u : X) :
    ‖spatialDiffQuot k h u‖ =
      (eLpNorm (fun p : Z × E =>
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (fun x => u (p.1, x)) p.2)
          2 (μ.prod volume)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_spatialDiffQuot k h u)]

theorem norm_spatialDiffQuot_le (k : Fin d) (h : ℝ) (u : X) {C : ℝ} (hC : 0 ≤ C)
    (hbound : eLpNorm (fun p : Z × E =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h (fun x => u (p.1, x)) p.2)
        2 (μ.prod volume) ≤ ENNReal.ofReal C) :
    ‖spatialDiffQuot k h u‖ ≤ C := by
  rw [norm_spatialDiffQuot_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hC)

end MeasureTheory.Lp


namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "X" => Lp ℝ 2 (μ.prod (volume : Measure E))

theorem ae_hasWeakPartialDeriv_spatialSteklovAverage (k : Fin d) (h : ℝ) (u : X) :
    ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => Lp.spatialDiffQuot k h u (t, x))
      (fun x => Lp.spatialSteklovAverage (EuclideanSpace.single k 1) h u (t, x)) univ := by
  filter_upwards [(Lp.memLp u).prodMk_left (by norm_num),
    Measure.ae_ae_of_ae_prod (Lp.coeFn_spatialDiffQuot k h u),
    Measure.ae_ae_of_ae_prod (Lp.coeFn_spatialSteklovAverage (EuclideanSpace.single k 1) h u)]
    with t ht hdiff hav
  have hweak := hasWeakPartialDeriv_integral_translate ht k h
  intro φ hφ hφc hφs
  have htest := hweak φ hφ hφc hφs
  simp only [Measure.restrict_univ] at htest ⊢
  have hl : (∫ x, Lp.spatialSteklovAverage (EuclideanSpace.single k 1) h u (t, x) *
        fderiv ℝ φ x (EuclideanSpace.single k 1)) =
      ∫ x, (h⁻¹ * ∫ r in (0 : ℝ)..h, u (t, x + r • EuclideanSpace.single k 1)) *
        fderiv ℝ φ x (EuclideanSpace.single k 1) := by
    apply integral_congr_ae
    filter_upwards [hav] with x hx
    rw [hx]
  have hr : (∫ x, Lp.spatialDiffQuot k h u (t, x) * φ x) =
      ∫ x, diffQuot k h (fun y => u (t, y)) x * φ x := by
    apply integral_congr_ae
    filter_upwards [hdiff] with x hx
    rw [hx]
  exact hl.trans (htest.trans (congrArg Neg.neg hr.symm))

private theorem positive_vanishing_steps {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ H : ℕ → ℝ, (∀ n, 0 < |H n| ∧ |H n| ≤ h₀) ∧
      Tendsto H atTop (𝓝[≠] 0) := by
  let H : ℕ → ℝ := fun n => h₀ / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < H n := div_pos hh₀ (by positivity)
  refine ⟨H, ?_, ?_⟩
  · intro n
    rw [abs_of_pos (hpos n)]
    refine ⟨hpos n, ?_⟩
    dsimp [H]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · have ht : Tendsto H atTop (𝓝 0) := by
      simpa only [H, div_eq_mul_inv, one_div, one_mul, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul h₀
    exact tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => (hpos n).ne'⟩

theorem exists_ae_hasWeakPartialDeriv_of_spatial_diffQuot_uniform_bound
    (u : X) (k : Fin d) {C h₀ : ℝ} (hC : 0 ≤ C) (hh₀ : 0 < h₀)
    (hbound : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (fun p : ℝ × E => diffQuot k h (fun x => u (p.1, x)) p.2)
        2 (μ.prod volume) ≤ ENNReal.ofReal C) :
    ∃ v : X, ‖v‖ ≤ C ∧ ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => v (t, x)) (fun x => u (t, x)) univ := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let _ : SecondCountableTopology X := Lp.SecondCountableTopology
  obtain ⟨H, hH, hHlim⟩ := positive_vanishing_steps hh₀
  let U : ℕ → X := fun n => Lp.spatialSteklovAverage (EuclideanSpace.single k 1) (H n) u
  let V : ℕ → X := fun n => Lp.spatialDiffQuot k (H n) u
  have hU : Tendsto U atTop (𝓝 u) :=
    (Lp.tendsto_spatialSteklovAverage (EuclideanSpace.single k 1) u).comp hHlim
  have hV (n : ℕ) : ‖V n‖ ≤ C :=
    Lp.norm_spatialDiffQuot_le k (H n) u hC (hbound (H n) (hH n).1 (hH n).2)
  have hw (n : ℕ) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => V n (t, x)) (fun x => U n (t, x)) univ :=
    ae_hasWeakPartialDeriv_spatialSteklovAverage k (H n) u
  have hcompact := fun (U V : ℕ → Lp ℝ 2 (μ.prod (volume.restrict (univ : Set E))))
    (u : Lp ℝ 2 (μ.prod (volume.restrict (univ : Set E)))) (C : ℝ) =>
      @Euclidean.exists_ae_hasWeakPartialDeriv_of_norm_bounded d ℝ _ μ univ inferInstance k U V u C
  rw [Measure.restrict_univ] at hcompact
  exact hcompact U V u C hU hV hw

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/DifferenceQuotientProductWeakLimit.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/DifferenceQuotientProductWeakLimitLocal.lean ======
section


noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "ν" => μ.prod (volume : Measure E)

private local instance : MeasurableSpace E := WithLp.measurableSpace 2 (Fin d → ℝ)

theorem exists_ae_hasWeakPartialDeriv_of_integral_sq_diffQuot_cutoff_le
    {η : E → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {Ω Ω' : Set E}, MeasurableSet Ω → IsOpen Ω' →
      (∀ x ∈ Ω', η x = 1) →
      ∀ {w : ℝ × E → ℝ}, MemLp w 2 (μ.prod (volume.restrict Ω)) →
      ∀ (k : Fin d) {C r : ℝ}, 0 < r → cthickening r (tsupport η) ⊆ Ω →
      (∀ h : ℝ, 0 < |h| → |h| ≤ r →
        (∫ t, ∫ x, (η x * diffQuot k h (fun y => w (t, y)) x)^2 ∂volume ∂μ) ≤ C) →
      ∃ v : Lp ℝ 2 (μ.prod (volume.restrict Ω')),
        ‖v‖ ≤ Real.sqrt C + L * (eLpNorm w 2 (μ.prod (volume.restrict Ω))).toReal ∧
        ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun x => v (t, x)) (fun x => w (t, x)) Ω' := by
  obtain ⟨L, hL, hcutoff⟩ := exists_cutoff_toLp_spatial_diffQuot_uniform_bound_on (μ := μ) hη hηc
  refine ⟨L, hL, ?_⟩
  intro Ω Ω' hΩ hΩ' hηone w hw k C r hr hroom hbound
  obtain ⟨u, hu, hub⟩ := hcutoff hΩ hw k hroom hbound
  have hconst : 0 ≤ Real.sqrt C + L * (eLpNorm w 2 (μ.prod (volume.restrict Ω))).toReal :=
    add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hL ENNReal.toReal_nonneg)
  obtain ⟨v, hv, hvweak⟩ := exists_ae_hasWeakPartialDeriv_of_spatial_diffQuot_uniform_bound
    u k hconst hr hub
  have hm : μ.prod (volume.restrict Ω') ≤ ν := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hvlocal : MemLp v 2 (μ.prod (volume.restrict Ω')) := (Lp.memLp v).mono_measure hm
  let vlocal : Lp ℝ 2 (μ.prod (volume.restrict Ω')) := hvlocal.toLp v
  have heq : (vlocal : ℝ × E → ℝ) =ᵐ[μ.prod (volume.restrict Ω')] (v : ℝ × E → ℝ) := hvlocal.coeFn_toLp
  have hvnorm : ‖vlocal‖ ≤ ‖v‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hm)
  refine ⟨vlocal, hvnorm.trans hv, ?_⟩
  filter_upwards [hvweak, Measure.ae_ae_of_ae_prod hu, Measure.ae_ae_of_ae_prod heq]
    with t ht htu htv
  have hweak := DeGiorgi.HasWeakPartialDeriv.restrict hΩ' (subset_univ Ω') ht
  intro φ hφ hφc hφs
  have hi := hweak φ hφ hφc hφs
  have hsource : (fun x => u (t, x)) =ᵐ[volume.restrict Ω'] fun x => w (t, x) := by
    filter_upwards [ae_restrict_of_ae htu, ae_restrict_mem hΩ'.measurableSet] with x hx hxΩ
    exact hx.trans (by rw [hηone x hxΩ, one_mul])
  have hl : (∫ x in Ω', u (t, x) * fderiv ℝ φ x (EuclideanSpace.single k 1)) =
      ∫ x in Ω', w (t, x) * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
    apply integral_congr_ae
    filter_upwards [hsource] with x hx
    rw [hx]
  have hrr : (∫ x in Ω', vlocal (t, x) * φ x) = ∫ x in Ω', v (t, x) * φ x := by
    apply integral_congr_ae
    filter_upwards [htv] with x hx
    rw [hx]
  exact hl.symm.trans (hi.trans (congrArg Neg.neg hrr.symm))

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/DifferenceQuotientProductWeakLimitLocal.lean ======
