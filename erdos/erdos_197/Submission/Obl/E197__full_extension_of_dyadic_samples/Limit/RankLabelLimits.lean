import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.RankLimits
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PhaseEquidistribution
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.WeakMeasures
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCutoffDensities
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.DensityUniqueness
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Labels
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/RankLabelLimits.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
open Submission.Lib.RankedDilation (Model Label)

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory Set Function
open scoped CompactlySupported ENNReal Topology

namespace Erdos197

variable {enumeration : Bool → ℕ → ℕ}

theorem div_mem_Ioc_of_entryWeight_ne_zero (label : Label) (enumeration : Bool → ℕ → ℕ)
    {scale : ℝ} (hscale : 0 < scale) {entry : ℤ}
    (hentry : label.weight enumeration scale entry ≠ 0) :
    (entry : ℝ) / scale ∈ Ioc 0 (max 1 (label.realUpper : ℝ)) := by
  delta Label.weight at hentry
  split at hentry
  · rename_i hmem
    exact ⟨div_pos (by exact_mod_cast hmem.1) hscale,
      hmem.2.2.1.2.le.trans (le_max_right _ _)⟩
  · exact (hentry rfl).elim

private def enumeratedValue (enumeration : Bool → ℕ → ℕ) (entry : Bool × ℕ) :=
  enumeration entry.1 entry.2

private theorem sum_entryWeight_eq (hpartition : IsEnumerationPartition enumeration)
    {scale : ℝ} (hscale : 0 < scale) (frequency : PhaseProduct) (label : Label)
    (test : ℝ × PhaseProduct → ℝ) :
    (∑' value : ℤ, label.weight enumeration scale value *
      test (phaseSample scale frequency value)) =
      ∑' entry, label.window.indicator (fun point : RankedPhase PhaseProduct ↦ test point.1)
        (rankedPoint enumeration scale (fun value : ℕ ↦ value • frequency) entry) := by
  let embed (entry : Bool × ℕ) : ℤ := enumeratedValue enumeration entry
  have hinj : Injective embed := by
    intro first last heq
    apply hpartition.injective
    exact Int.ofNat.inj heq
  let summand (value : ℤ) :=
    label.weight enumeration scale value * test (phaseSample scale frequency value)
  have hsupp : support summand ⊆ range embed := by
    intro value hvalue
    have hweight : label.weight enumeration scale value ≠ 0 :=
      (mul_ne_zero_iff.mp hvalue).1
    delta Label.weight at hweight
    split at hweight
    · rename_i hmem
      obtain ⟨position, hposition⟩ := hmem.2.1
      exact ⟨(label.colour, position), by
        simp [embed, enumeratedValue, hposition, Int.toNat_of_nonneg hmem.1.le]⟩
    · exact (hweight rfl).elim
  change (∑' value, summand value) = _
  rw [← hinj.tsum_eq hsupp]
  apply tsum_congr
  intro entry
  change label.weight enumeration scale (enumeration entry.1 entry.2) *
    test (phaseSample scale frequency (enumeration entry.1 entry.2)) = _
  rw [entryWeight_eq_indicator_rankedPoint hpartition hscale (fun value ↦ value • frequency)
    label entry]
  by_cases hmem : rankedPoint enumeration scale (fun value : ℕ ↦ value • frequency) entry ∈
      label.window
  · rw [indicator_of_mem hmem, indicator_of_mem hmem, one_mul]
    simp only [rankedPoint, phaseSample, Int.cast_natCast, natCast_zsmul]
  · simp [indicator_of_notMem hmem]

theorem tendsto_sum_entryWeight_of_tendsto_rankedFiniteMeasure {model : Model}
    {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (hscale : ∀ index, 0 < model.scale index)
    (hlimit : Tendsto (fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index)
      (fun value ↦ value • model.frequency index)) atTop (𝓝 model.law.toFiniteMeasure))
    (label : Label)
    (hfrontier : (model.law : Measure (RankedPhase PhaseProduct)) (frontier label.window) = 0)
    (test : ℝ × PhaseProduct → ℝ) (htest : Continuous test)
    (hsupp : HasCompactSupport test) :
    Tendsto (fun index ↦ (∑' value : ℤ,
      label.weight (enumerations index) (model.scale index) value *
        test (phaseSample (model.scale index) (model.frequency index) value)) /
          model.scale index) atTop
        (𝓝 (∫ entry in label.window, Real.exp entry.1.1 * test entry.1 ∂(model.law : Measure _))) := by
  let w (point : ℝ × PhaseProduct) := Real.exp point.1
  have hw : Continuous w := Real.continuous_exp.comp continuous_fst
  have hwt : Continuous (w * test) := hw.mul htest
  have hcompact : HasCompactSupport (w * test) := hsupp.mul_left
  let weighted : C_c(ℝ × PhaseProduct, ℝ) := ⟨⟨w * test, hwt⟩, hcompact⟩
  let probe : BoundedContinuousFunction (RankedPhase PhaseProduct) ℝ :=
    weighted.toBoundedContinuousFunction.compContinuous ⟨Prod.fst, continuous_fst⟩
  have hweak := tendsto_setIntegral_of_null_frontier hlimit
    (measurableSet_window label) hfrontier probe
  convert hweak using 2 with index
  · rw [← integral_indicator (measurableSet_window label), integral_rankedFiniteMeasure,
      sum_entryWeight_eq (hpartition index) (hscale index), ← tsum_div_const]
    apply tsum_congr
    intro entry
    let enumeration := enumerations index
    let point := rankedPoint enumeration (model.scale index)
      (fun value : ℕ ↦ value • model.frequency index) entry
    change label.window.indicator (fun sample : RankedPhase PhaseProduct ↦ test sample.1) point /
      model.scale index =
        enumerationWeight (model.scale index) (enumeratedValue enumeration entry) *
          label.window.indicator (fun sample ↦ probe sample) point
    by_cases hmem : point ∈ label.window
    · rw [indicator_of_mem hmem, indicator_of_mem hmem]
      change test point.1 / model.scale index = Real.exp
        (-(enumeratedValue enumeration entry : ℝ) / model.scale index) / model.scale index *
          (Real.exp point.1.1 * test point.1)
      have hreal : point.1.1 = (enumeratedValue enumeration entry : ℝ) / model.scale index := by
        rfl
      rw [hreal, neg_div, Real.exp_neg, div_mul_eq_mul_div, ← mul_assoc,
        inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, mul_zero, zero_div]
  · rfl

theorem ae_eq_indicator_density_of_tendsto_rankedFiniteMeasure {model : Model}
    [IsProbabilityMeasure model.haar] {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (hscale : ∀ index, 0 < model.scale index)
    (hlimit : Tendsto (fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index)
      (fun value ↦ value • model.frequency index)) atTop (𝓝 model.law.toFiniteMeasure))
    (hmap : Measure.map Prod.fst (model.law : Measure (RankedPhase PhaseProduct)) =
      (ProbabilityTheory.expMeasure 1).prod model.haar)
    (label : Label)
    (hfrontier : (model.law : Measure (RankedPhase PhaseProduct)) (frontier label.window) = 0)
    {other : ℝ × PhaseProduct → ℝ} (hother : Measurable other)
    (hbound : ∀ point, other point ∈ Icc 0 1)
    (hweak : ∀ test : ℝ × PhaseProduct → ℝ, Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' value : ℤ,
        label.weight (enumerations index) (model.scale index) value *
          test (phaseSample (model.scale index) (model.frequency index) value)) /
            model.scale index) atTop
        (𝓝 (∫ point, other point * test point ∂(volume : Measure ℝ).prod model.haar))) :
    other =ᵐ[(volume : Measure ℝ).prod model.haar]
      fun point ↦ (Ioi (0 : ℝ)).indicator (fun _ ↦ label.density model point) point.1 := by
  let ambient := (volume : Measure ℝ).prod model.haar
  let positive := (volume.restrict (Ioi (0 : ℝ))).prod model.haar
  let exponential := (ProbabilityTheory.expMeasure 1).prod model.haar
  let law : Measure (RankedPhase PhaseProduct) := model.law
  let project := Measure.map Prod.fst (law.restrict label.window)
  have htestLimit :=
    tendsto_sum_entryWeight_of_tendsto_rankedFiniteMeasure hpartition hscale hlimit label hfrontier
  have hle : project ≤ exponential := map_fst_restrict_le hmap label
  let : IsFiniteMeasure project :=
    ((model.law : Measure (RankedPhase PhaseProduct)).restrict label.window).isFiniteMeasure_map _
  let : IsFiniteMeasure exponential := by
    rw [show exponential = _ from hmap.symm]
    exact (model.law : Measure (RankedPhase PhaseProduct)).isFiniteMeasure_map _
  have hpositive : positive = ambient.restrict (Ioi (0 : ℝ) ×ˢ univ) :=
    Measure.restrict_prod_eq_prod_univ _
  have hexponential : exponential = positive.withDensity
      (fun point ↦ ENNReal.ofReal (Real.exp (-point.1))) := by
    have hexp : ProbabilityTheory.expMeasure 1 = (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun point ↦ ENNReal.ofReal (Real.exp (-point))) := by
      simpa only [one_mul] using expMeasure_eq_withDensity 1
    unfold exponential positive
    rw [hexp, prod_withDensity_left (by fun_prop)]
  have hmeas : Measurable (label.density model) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hclipping : (fun point ↦ min 1 (label.density model point)) =ᵐ[positive]
      label.density model := by
    have hae : (fun point ↦ min 1 (label.density model point)) =ᵐ[exponential]
        label.density model := by
      filter_upwards [Measure.rnDeriv_le_one_of_le hle] with point hpoint
      exact min_eq_right (by
        change (project.rnDeriv exponential point).toReal ≤ 1
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top hpoint)
    rw [hexponential] at hae
    filter_upwards [(ae_withDensity_iff (by fun_prop)).mp hae] with point hpoint
    exact hpoint (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
  have hbridge (test : ℝ × PhaseProduct → ℝ) (htest : Continuous test) :
      (∫ entry in label.window, Real.exp entry.1.1 * test entry.1 ∂(model.law : Measure _)) =
        ∫ point, label.density model point * test point ∂positive := by
    let probe : ℝ × PhaseProduct → ℝ := fun point ↦ Real.exp point.1 * test point
    have hprobe : Continuous probe := (Real.continuous_exp.comp continuous_fst).mul htest
    change (∫ entry in label.window, probe entry.1 ∂law) = _
    rw [← integral_map measurable_fst.aemeasurable hprobe.aestronglyMeasurable]
    change (∫ point, probe point ∂project) = _
    rw [← integral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le hle)]
    change (∫ point, label.density model point * probe point ∂exponential) = _
    rw [hexponential, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1
    funext point
    rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos (-point.1)).le]
    simp only [probe, Real.exp_neg]
    rw [← mul_left_comm (Real.exp point.1) (label.density model point),
      ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  have hsupport : other =ᵐ[ambient] (Ioi (0 : ℝ) ×ˢ (univ : Set PhaseProduct)).indicator other := by
    have hband := ae_eq_indicator_Ioc_of_tendsto_sum model.haar
      (fun index value ↦ value • model.frequency index)
      (fun index ↦ label.weight (enumerations index) (model.scale index))
      (fun index _ ↦ div_mem_Ioc_of_entryWeight_ne_zero label (enumerations index) (hscale index))
      hother hbound (by simpa only [phaseSample] using hweak)
    filter_upwards [hband] with point hpoint
    by_cases hpos : 0 < point.1
    · have hmem : point ∈ Ioi (0 : ℝ) ×ˢ (univ : Set PhaseProduct) := ⟨hpos, mem_univ _⟩
      exact (indicator_of_mem hmem other).symm
    · rw [indicator_of_notMem (fun (hmem : point ∈ Ioi (0 : ℝ) ×ˢ (univ : Set PhaseProduct)) ↦ hpos hmem.1)]
      exact hpoint.trans (indicator_of_notMem (fun (hmem : point ∈ Ioc (0 : ℝ) (max 1 (label.realUpper : ℝ)) ×ˢ (univ : Set PhaseProduct)) ↦ hpos hmem.1.1) other)
  have hsame : other =ᵐ[positive] fun point ↦ min 1 (label.density model point) := by
    apply ae_eq_of_integral_mul_eq_on_compactlySupported hother (measurable_const.min hmeas) hbound
    · exact fun point ↦ ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩
    · intro test ht hc
      have heq := tendsto_nhds_unique (hweak test ht hc) (htestLimit test ht hc)
      have hrestrict : (∫ point, other point * test point ∂ambient) =
          ∫ point, other point * test point ∂positive := by
        rw [hpositive, ← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
        refine integral_congr_ae (hsupport.mono fun point hp ↦ ?_)
        simpa only [indicator_mul_left] using congrArg (· * test point) hp
      rw [← hrestrict, heq, hbridge test ht]
      exact integral_congr_ae (hclipping.symm.mono fun point hp ↦ congrArg (· * test point) hp)
  have hsame' := hsame.trans hclipping
  rw [Filter.EventuallyEq, hpositive,
    ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)] at hsame'
  filter_upwards [hsupport, hsame'] with point hpoint hp
  by_cases hpos : 0 < point.1
  · rw [indicator_of_mem (show point.1 ∈ Ioi (0 : ℝ) from hpos)]
    exact hp ⟨hpos, mem_univ _⟩
  · rw [indicator_of_notMem (show point.1 ∉ Ioi (0 : ℝ) from hpos)]
    exact hpoint.trans (indicator_of_notMem (fun (hmem : point ∈ Ioi (0 : ℝ) ×ˢ (univ : Set PhaseProduct)) ↦ hpos hmem.1) other)

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
