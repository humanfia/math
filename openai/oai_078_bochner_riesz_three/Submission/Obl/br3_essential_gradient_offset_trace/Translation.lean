import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace Submission.Obl.br3_essential_gradient_offset_trace

local instance planeVolumeRightInvariant :
    Measure.IsAddRightInvariant (volume : Measure (ℝ × ℝ)) := by
  change Measure.IsAddRightInvariant ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

/-- Strong continuity of plane translations in integral norm. -/
theorem tendsto_integral_abs_translate {f : (ℝ × ℝ) → ℝ} (hf : Integrable f) :
    Tendsto (fun τ : ℝ × ℝ => ∫ q, |f (q + τ) - f q|)
      (𝓝 0) (𝓝 (0 : ℝ)) := by
  let hp : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  let F : Lp ℝ 1 volume := hp.toLp f
  let T : (ℝ × ℝ) → C(ℝ × ℝ, ℝ × ℝ) :=
    fun τ => ⟨fun q => q + τ, continuous_id.add continuous_const⟩
  have hT : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T (continuous_snd.add continuous_fst)
  have hmp (τ : ℝ × ℝ) : MeasurePreserving (T τ) volume volume :=
    measurePreserving_add_right volume τ
  have hc : Continuous (fun τ => Lp.compMeasurePreserving (T τ) (hmp τ) F) :=
    continuous_const.compMeasurePreservingLp hT hmp ENNReal.one_ne_top
  have hzero : Lp.compMeasurePreserving (T 0) (hmp 0) F = F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving F (hmp 0)] with q hq
    simpa [T] using hq
  have ht : Tendsto (fun τ => dist (Lp.compMeasurePreserving (T τ) (hmp τ) F) F)
      (𝓝 0) (𝓝 (0 : ℝ)) := by
    have hh := (hc.tendsto 0).dist
      (tendsto_const_nhds : Tendsto (fun _ : ℝ × ℝ => F) (𝓝 0) (𝓝 F))
    simpa only [hzero, dist_self] using hh
  have heq (τ : ℝ × ℝ) :
      dist (Lp.compMeasurePreserving (T τ) (hmp τ) F) F = ∫ q, |f (q + τ) - f q| := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving F (hmp τ), hp.coeFn_toLp,
      (hmp τ).quasiMeasurePreserving.ae_eq_comp hp.coeFn_toLp] with q h1 h2 h3
    have h13 : (Lp.compMeasurePreserving (T τ) (hmp τ) F) q = f (q + τ) := h1.trans h3
    rw [Real.dist_eq, h13, h2]
  simpa only [heq] using ht

/-- Bounded measurable fields are continuous under plane translation in
integral norm on every compact patch. -/
theorem tendsto_setIntegral_abs_translate {A : (ℝ × ℝ) → ℝ}
    (hA : Measurable A) {B : ℝ} (hAb : ∀ q, |A q| ≤ B)
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) :
    Tendsto (fun τ : ℝ × ℝ => ∫ q in Q, |A (q + τ) - A q|)
      (𝓝 0) (𝓝 (0 : ℝ)) := by
  classical
  obtain ⟨R, hQR⟩ := hQ.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let S : Set (ℝ × ℝ) := closedBall 0 (R + 1)
  let f : (ℝ × ℝ) → ℝ := S.indicator A
  have hSm : MeasurableSet S := measurableSet_closedBall
  haveI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isCompact_closedBall (0 : ℝ × ℝ) (R + 1)).measure_lt_top⟩
  have hAS : IntegrableOn A S := by
    apply (integrable_const B).mono' hA.aestronglyMeasurable
    exact Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using hAb q
  have hf : Integrable f := (integrable_indicator_iff hSm).mpr hAS
  have hglobal := tendsto_integral_abs_translate hf
  have herror (τ : ℝ × ℝ) : Integrable (fun q => |f (q + τ) - f q|) :=
    (((measurePreserving_add_right volume τ).integrable_comp_of_integrable hf).sub hf).abs
  have hbound (τ : ℝ × ℝ) (hτ : ‖τ‖ < 1) :
      (∫ q in Q, |A (q + τ) - A q|) ≤ ∫ q, |f (q + τ) - f q| := by
    have heq : (∫ q in Q, |A (q + τ) - A q|) =
        ∫ q in Q, |f (q + τ) - f q| := by
      apply setIntegral_congr_fun hQ.measurableSet
      intro q hq
      have hqnorm : ‖q‖ ≤ R := by simpa using hQR hq
      have hqS : q ∈ S := by
        change dist q 0 ≤ R + 1
        simpa only [dist_zero_right] using (show ‖q‖ ≤ R + 1 by linarith)
      have hqτS : q + τ ∈ S := by
        change dist (q + τ) 0 ≤ R + 1
        rw [dist_zero_right]
        exact (norm_add_le _ _).trans (by linarith)
      simp only [f, indicator_of_mem hqS, indicator_of_mem hqτS]
    rw [heq]
    exact setIntegral_le_integral (herror τ) (Eventually.of_forall fun q => abs_nonneg _)
  apply squeeze_zero' (Eventually.of_forall fun τ => integral_nonneg (fun q => abs_nonneg _))
    ?_ hglobal
  have hsmall : ∀ᶠ τ : ℝ × ℝ in 𝓝 0, ‖τ‖ < 1 := by
    have hn : Tendsto (fun τ : ℝ × ℝ => ‖τ‖) (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using continuous_norm.tendsto (0 : ℝ × ℝ)
    exact hn.eventually (gt_mem_nhds zero_lt_one)
  exact hsmall.mono fun τ hτ => hbound τ hτ

end Submission.Obl.br3_essential_gradient_offset_trace
