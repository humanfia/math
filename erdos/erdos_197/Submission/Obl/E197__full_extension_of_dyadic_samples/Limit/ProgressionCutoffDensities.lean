module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCutoffLimits
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Metrizable.Basic
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.DensityUniqueness
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionCutoffDensities.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Erdos197

theorem tendsto_sum_mul_realCutoff {Phase : Type*} [TopologicalSpace Phase]
    [MeasurableSpace Phase] (base : Measure (ℝ × Phase)) (scale : ℕ → ℝ)
    (sample : ℕ → ℤ → ℝ × Phase) (weight : ℕ → ℤ → ℝ) (density : ℝ × Phase → ℝ)
    (cutoff : ℝ) (hweak : ∀ test : ℝ × Phase → ℝ, Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry, weight index entry * test (sample index entry)) / scale index)
        atTop (𝓝 (∫ point, density point * test point ∂base))) :
    ∀ test : ℝ × Phase → ℝ, Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry, (weight index entry *
        realCutoff cutoff (sample index entry).1) * test (sample index entry)) / scale index)
        atTop (𝓝 (∫ point, (density point * realCutoff cutoff point.1) * test point ∂base)) := by
  intro test ht hcompact
  let multiplier := fun point : ℝ × Phase ↦ realCutoff cutoff point.1
  have hcontinuous : Continuous multiplier := (continuous_realCutoff cutoff).comp continuous_fst
  simpa only [Pi.mul_apply, mul_assoc] using
    hweak (multiplier * test) (hcontinuous.mul ht) hcompact.mul_left

theorem ae_eq_mul_realCutoff_of_tendsto_sum {Phase : Type*} [TopologicalSpace Phase]
    [MeasurableSpace Phase] [BorelSpace Phase] [T2Space Phase] [CompactSpace Phase]
    [PseudoMetrizableSpace Phase] [SecondCountableTopology Phase]
    (haar : Measure Phase) [IsFiniteMeasure haar] (scale : ℕ → ℝ)
    (sample : ℕ → ℤ → ℝ × Phase) (weight : ℕ → ℤ → ℝ)
    {density cutoffDensity : ℝ × Phase → ℝ} (cutoff : ℝ)
    (hdensity : Measurable density) (hcutoffDensity : Measurable cutoffDensity)
    (hbound : ∀ point, density point ∈ Icc 0 1)
    (hcutoffBound : ∀ point, cutoffDensity point ∈ Icc 0 1)
    (hweak : ∀ test : ℝ × Phase → ℝ, Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry, weight index entry * test (sample index entry)) / scale index)
        atTop (𝓝 (∫ point, density point * test point ∂(volume : Measure ℝ).prod haar)))
    (hweakCutoff : ∀ test : ℝ × Phase → ℝ, Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry, (weight index entry *
        realCutoff cutoff (sample index entry).1) * test (sample index entry)) / scale index)
        atTop (𝓝 (∫ point, cutoffDensity point * test point ∂(volume : Measure ℝ).prod haar))) :
    cutoffDensity =ᵐ[(volume : Measure ℝ).prod haar]
      (fun point ↦ density point * realCutoff cutoff point.1) := by
  refine ae_eq_of_integral_mul_eq_on_compactlySupported hcutoffDensity
    (hdensity.mul ((continuous_realCutoff cutoff).comp continuous_fst).measurable)
    hcutoffBound (fun point ↦ ?_) (fun test ht hc ↦ ?_)
  · obtain ⟨hlo, hhi⟩ := hbound point
    obtain ⟨hlo', hhi'⟩ := realCutoff_mem_Icc cutoff point.1
    exact ⟨mul_nonneg hlo hlo', (mul_le_of_le_one_right hlo hhi').trans hhi⟩
  · exact tendsto_nhds_unique (hweakCutoff test ht hc)
      (tendsto_sum_mul_realCutoff _ scale sample weight density cutoff hweak test ht hc)

theorem ae_eq_indicator_Ioc_of_tendsto_sum {Phase : Type*} [TopologicalSpace Phase]
    [MeasurableSpace Phase] [BorelSpace Phase] [T2Space Phase] [CompactSpace Phase]
    [PseudoMetrizableSpace Phase] [SecondCountableTopology Phase]
    (haar : Measure Phase) [IsFiniteMeasure haar] {scale : ℕ → ℝ}
    (sample : ℕ → ℤ → Phase) (weight : ℕ → ℤ → ℝ) {upper : ℝ}
    (hband : ∀ index entry, weight index entry ≠ 0 → (entry : ℝ) / scale index ∈ Ioc 0 upper)
    {density : ℝ × Phase → ℝ} (hdensity : Measurable density)
    (hbound : ∀ point, density point ∈ Icc 0 1)
    (hweak : ∀ test : ℝ × Phase → ℝ, Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry, weight index entry *
        test ((entry : ℝ) / scale index, sample index entry)) / scale index) atTop
        (𝓝 (∫ point, density point * test point ∂(volume : Measure ℝ).prod haar))) :
    let band := Ioc (0 : ℝ) upper ×ˢ (univ : Set Phase)
    density =ᵐ[(volume : Measure ℝ).prod haar] band.indicator density := by
  let base := (volume : Measure ℝ).prod haar
  let multiplier := fun point : ℝ × Phase ↦ min 1 (max 0 (max (-point.1) (point.1 - upper)))
  have hcontinuity : Continuous multiplier := by unfold multiplier; fun_prop
  have hzero {point : ℝ × Phase} (hpoint : point.1 ∈ Icc 0 upper) : multiplier point = 0 := by
    have hle : max (-point.1) (point.1 - upper) ≤ 0 :=
      max_le (neg_nonpos.mpr hpoint.1) (sub_nonpos.mpr hpoint.2)
    simp [multiplier, max_eq_left hle]
  have hpos {point : ℝ × Phase} (hpoint : point.1 ∉ Icc 0 upper) : 0 < multiplier point := by
    have hlt : 0 < max (-point.1) (point.1 - upper) := by
      simp only [mem_Icc, not_and_or, not_le] at hpoint
      rcases hpoint with hlt | hlt
      · exact (neg_pos.mpr hlt).trans_le (le_max_left _ _)
      · exact (sub_pos.mpr hlt).trans_le (le_max_right _ _)
    exact lt_min zero_lt_one (hlt.trans_le (le_max_right _ _))
  have hmul : (fun point ↦ density point * multiplier point) =ᵐ[base] (fun _ ↦ 0) := by
    refine ae_eq_of_integral_mul_eq_on_compactlySupported (hdensity.mul hcontinuity.measurable)
      measurable_const (fun point ↦ ?_) (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (fun test ht hc ↦ ?_)
    · exact ⟨mul_nonneg (hbound point).1 (le_min zero_le_one (le_max_left _ _)),
        (mul_le_of_le_one_right (hbound point).1 (min_le_left _ _)).trans (hbound point).2⟩
    · let test' := multiplier * test
      have hlimit := hweak test' (hcontinuity.mul ht) hc.mul_left
      have hsum (index : ℕ) :
          (∑' entry, weight index entry * test' ((entry : ℝ) / scale index, sample index entry)) /
            scale index = 0 := by
        have hterm (entry : ℤ) : weight index entry *
            test' ((entry : ℝ) / scale index, sample index entry) = 0 := by
          by_cases hw : weight index entry = 0
          · simp [hw]
          · have hb := hband index entry hw
            have hm : multiplier ((entry : ℝ) / scale index, sample index entry) = 0 :=
              hzero ⟨hb.1.le, hb.2⟩
            simp [test', Pi.mul_apply, hm]
        simp only [hterm, tsum_zero, zero_div]
      have heq : (∫ point, density point * (multiplier * test) point ∂base) = 0 :=
        tendsto_nhds_unique hlimit (tendsto_const_nhds.congr fun index ↦ (hsum index).symm)
      simpa only [Pi.mul_apply, mul_assoc, zero_mul, integral_zero] using heq
  have hnotZero : ∀ᵐ point ∂base, point.1 ≠ (0 : ℝ) := by
    apply ae_iff.mpr
    change base {point | ¬point.1 ≠ (0 : ℝ)} = 0
    rw [show {point : ℝ × Phase | ¬point.1 ≠ (0 : ℝ)} = {0} ×ˢ (univ : Set Phase) by ext; simp,
      Measure.prod_prod, measure_singleton, zero_mul]
  filter_upwards [hmul, hnotZero] with point hpoint hz
  by_cases hb : point.1 ∈ Ioc 0 upper
  · have hp : point ∈ Ioc (0 : ℝ) upper ×ˢ (univ : Set Phase) := ⟨hb, mem_univ _⟩
    exact (indicator_of_mem hp density).symm
  · have hnot : point.1 ∉ Icc 0 upper := fun hp ↦ hb ⟨lt_of_le_of_ne hp.1 hz.symm, hp.2⟩
    rw [indicator_of_notMem (fun (hp : point ∈ Ioc (0 : ℝ) upper ×ˢ (univ : Set Phase)) ↦ hb hp.1)]
    exact (mul_eq_zero.mp hpoint).resolve_right (hpos hnot).ne'

theorem tendsto_integral_mul_realCutoff {Phase : Type*} [MeasurableSpace Phase]
    (haar : Measure Phase) [IsFiniteMeasure haar] {upper : ℝ}
    (first middle last : ℝ × Phase → ℝ)
    (hmeas : ∀ weight ∈ ({first, middle, last} : Set (ℝ × Phase → ℝ)), Measurable weight)
    (hweight : ∀ weight ∈ ({first, middle, last} : Set (ℝ × Phase → ℝ)),
      ∀ point, weight point ∈ Icc 0 1)
    (hband : ∀ weight ∈ ({first, middle, last} : Set (ℝ × Phase → ℝ)),
      ∀ point, weight point ≠ 0 → point.1 ∈ Ioc 0 upper)
    {reflect : (ℝ × Phase) × (ℝ × Phase) → ℝ × Phase}
    (hreflect : AEMeasurable reflect (((volume : Measure ℝ).prod haar).prod ((volume : Measure ℝ).prod haar)))
    {cutoff : ℕ → ℝ} (hcutoffPos : ∀ cut, 0 < cutoff cut)
    (hcutoff : Tendsto cutoff atTop (𝓝 0)) :
    let base := (volume : Measure ℝ).prod haar
    let trim := fun (weight : ℝ × Phase → ℝ) cut (point : ℝ × Phase) ↦
      weight point * realCutoff (cutoff cut) point.1
    Tendsto (fun cut ↦ ∫ pair, trim first cut pair.1 * trim middle cut pair.2 *
      trim last cut (reflect pair) ∂base.prod base) atTop
      (𝓝 (∫ pair, first pair.1 * middle pair.2 * last (reflect pair) ∂base.prod base)) := by
  let base := (volume : Measure ℝ).prod haar
  let band := Ioc (0 : ℝ) upper ×ˢ (univ : Set Phase)
  let trim := fun (weight : ℝ × Phase → ℝ) cut (point : ℝ × Phase) ↦
    weight point * realCutoff (cutoff cut) point.1
  have hmeasBand : MeasurableSet band := measurableSet_Ioc.prod MeasurableSet.univ
  have hfinite : base band ≠ ∞ := by
    rw [show base band = volume (Ioc (0 : ℝ) upper) * haar univ from Measure.prod_prod _ _,
      Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hdom : Integrable ((band ×ˢ band).indicator (fun _ ↦ (1 : ℝ))) (base.prod base) := by
    refine IntegrableOn.integrable_indicator (integrableOn_const ?_ (by simp))
      (hmeasBand.prod hmeasBand)
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hfinite hfinite
  have htrimMeas {weight : ℝ × Phase → ℝ} (hw : Measurable weight) (cut : ℕ) :
      Measurable (trim weight cut) :=
    hw.mul ((continuous_realCutoff _).measurable.comp measurable_fst)
  have htrimBound {weight : ℝ × Phase → ℝ}
      (hw : weight ∈ ({first, middle, last} : Set (ℝ × Phase → ℝ))) (cut : ℕ) (point : ℝ × Phase) :
      trim weight cut point ∈ Icc 0 1 := by
    obtain ⟨hlo, hhi⟩ := hweight weight hw point
    obtain ⟨hlo', hhi'⟩ := realCutoff_mem_Icc (cutoff cut) point.1
    exact ⟨mul_nonneg hlo hlo', (mul_le_of_le_one_right hlo hhi').trans hhi⟩
  have htrimLimit {weight : ℝ × Phase → ℝ}
      (hw : weight ∈ ({first, middle, last} : Set (ℝ × Phase → ℝ))) (point : ℝ × Phase) :
      Tendsto (fun cut ↦ trim weight cut point) atTop (𝓝 (weight point)) := by
    apply tendsto_const_nhds.congr'
    by_cases hzero : weight point = 0
    · exact Eventually.of_forall fun cut ↦ by simp [trim, hzero]
    · filter_upwards [hcutoff.eventually (gt_mem_nhds (hband weight hw point hzero).1)] with cut hlt
      simp [trim, realCutoff_eq_one (hcutoffPos cut) hlt.le]
  change Tendsto (fun cut ↦ ∫ pair, trim first cut pair.1 * trim middle cut pair.2 *
    trim last cut (reflect pair) ∂base.prod base) atTop _
  refine tendsto_integral_of_dominated_convergence _ (fun cut ↦ ?_) hdom (fun cut ↦ ?_) ?_
  · exact ((((htrimMeas (hmeas first (by simp)) cut).comp measurable_fst).aemeasurable.mul
      ((htrimMeas (hmeas middle (by simp)) cut).comp measurable_snd).aemeasurable).mul
      ((htrimMeas (hmeas last (by simp)) cut).comp_aemeasurable hreflect)).aestronglyMeasurable
  · refine ae_of_all _ fun pair ↦ ?_
    by_cases hp : pair ∈ band ×ˢ band
    · have hfa := htrimBound (weight := first) (by simp) cut pair.1
      have hma := htrimBound (weight := middle) (by simp) cut pair.2
      have hla := htrimBound (weight := last) (by simp) cut (reflect pair)
      rw [indicator_of_mem hp, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hfa.1 hma.1) hla.1)]
      simpa only [one_mul, mul_one] using mul_le_mul (mul_le_mul hfa.2 hma.2 hma.1 zero_le_one)
        hla.2 hla.1 (by positivity : (0 : ℝ) ≤ 1 * 1)
    · rw [indicator_of_notMem hp]
      by_cases hfa : first pair.1 = 0
      · simp [trim, hfa]
      have hma : middle pair.2 = 0 := by
        by_contra hne
        exact hp ⟨⟨hband first (by simp) pair.1 hfa, mem_univ _⟩,
          ⟨hband middle (by simp) pair.2 hne, mem_univ _⟩⟩
      simp [trim, hma]
  · exact ae_of_all _ fun pair ↦ ((htrimLimit (weight := first) (by simp) pair.1).mul
      (htrimLimit (weight := middle) (by simp) pair.2)).mul
      (htrimLimit (weight := last) (by simp) (reflect pair))

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
