import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.WeakDensityLimits
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/PhaseLabelLimits.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Erdos197

private noncomputable def phaseSum {Phase : Type*} [MeasurableSpace Phase]
    (scale : ℝ) (sample : ℤ → Phase) (weight : ℤ → ℝ) : Measure (ℝ × Phase) :=
  ENNReal.ofReal scale⁻¹ • Measure.sum (fun entry ↦ ENNReal.ofReal (weight entry) •
    Measure.dirac ((entry : ℝ) / scale, sample entry))

private theorem finite_scaledInt_mem_compact {Phase : Type*} [TopologicalSpace Phase]
    {scale : ℝ} (hscale : 0 < scale) (sample : ℤ → Phase) {band : Set (ℝ × Phase)}
    (hband : IsCompact band) :
    {entry : ℤ | ((entry : ℝ) / scale, sample entry) ∈ band}.Finite := by
  have hproj := hband.image (continuous_fst : Continuous (Prod.fst : ℝ × Phase → ℝ))
  obtain ⟨lower, hlower⟩ := hproj.bddBelow
  obtain ⟨upper, hupper⟩ := hproj.bddAbove
  refine (finite_Icc ⌈lower * scale⌉ ⌊upper * scale⌋).subset fun entry hentry ↦ ?_
  have hmem : (entry : ℝ) / scale ∈ Prod.fst '' band :=
    ⟨((entry : ℝ) / scale, sample entry), hentry, rfl⟩
  exact ⟨Int.ceil_le.2 ((le_div_iff₀ hscale).1 (hlower hmem)),
    Int.le_floor.2 ((div_le_iff₀ hscale).1 (hupper hmem))⟩

private theorem phaseSum_isLocallyFiniteMeasure {Phase : Type*} [TopologicalSpace Phase]
    [CompactSpace Phase] [T2Space Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    {scale : ℝ} (hscale : 0 < scale) (sample : ℤ → Phase) (weight : ℤ → ℝ) :
    IsLocallyFiniteMeasure (phaseSum scale sample weight) := by
  classical
  have : IsFiniteMeasureOnCompacts (phaseSum scale sample weight) := by
    refine ⟨fun band hband ↦ ?_⟩
    have hfinite := finite_scaledInt_mem_compact hscale sample hband
    unfold phaseSum
    rw [Measure.smul_apply, Measure.sum_apply _ hband.isClosed.measurableSet]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    rw [tsum_eq_sum (s := hfinite.toFinset)]
    · refine ENNReal.sum_lt_top.2 fun entry hentry ↦ ?_
      have hmem : ((entry : ℝ) / scale, sample entry) ∈ band := hfinite.mem_toFinset.1 hentry
      rw [Measure.smul_apply, Measure.dirac_apply' _ hband.isClosed.measurableSet]
      simp [indicator_of_mem hmem, smul_eq_mul]
    · intro entry hentry
      have hnot : ((entry : ℝ) / scale, sample entry) ∉ band := fun hp ↦
        hentry (hfinite.mem_toFinset.2 hp)
      rw [Measure.smul_apply, Measure.dirac_apply' _ hband.isClosed.measurableSet]
      simp [indicator_of_notMem hnot]
  infer_instance

private theorem integral_phaseSum {Phase : Type*} [TopologicalSpace Phase]
    [MeasurableSpace Phase] [MeasurableSingletonClass Phase]
    {scale : ℝ} (hscale : 0 < scale) (sample : ℤ → Phase)
    {weight : ℤ → ℝ} (hweight : ∀ entry, 0 ≤ weight entry) {test : ℝ × Phase → ℝ}
    (hsupp : HasCompactSupport test) :
    ∫ point, test point ∂phaseSum scale sample weight =
      (∑' entry : ℤ, weight entry * test ((entry : ℝ) / scale, sample entry)) / scale := by
  have hfinite := finite_scaledInt_mem_compact hscale sample hsupp
  have hsummable : Summable (fun entry : ℤ ↦ (ENNReal.ofReal (weight entry)).toReal *
      ‖test ((entry : ℝ) / scale, sample entry)‖) := by
    apply summable_of_hasFiniteSupport
    refine hfinite.subset fun entry hentry ↦ ?_
    by_contra hnot
    have hz := image_eq_zero_of_notMem_tsupport hnot
    exact hentry (by simp [hz])
  rw [phaseSum, integral_smul_measure, integral_sum_dirac_eq_tsum
    (fun _ ↦ ENNReal.ofReal_ne_top) hsummable]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hscale.le),
    ENNReal.toReal_ofReal (hweight _), div_eq_mul_inv]
  exact mul_comm ..

theorem exists_subsequence_tendsto_integral_mul_of_tendsto_positive_sum
    {Label Phase : Type*} [Countable Label] [TopologicalSpace Phase]
    [CompactSpace Phase] [MetrizableSpace Phase]
    [MeasurableSpace Phase] [BorelSpace Phase] (haar : Measure Phase) [IsFiniteMeasure haar]
    (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index) (sample : ℕ → ℤ → Phase)
    (label : ℕ → Label → ℤ → ℝ)
    (hweight : ∀ index tag entry, label index tag entry ∈ Icc 0 1)
    (hband : ∀ tag, ∃ upper : ℝ, 0 < upper ∧ ∀ index entry, label index tag entry ≠ 0 →
      (entry : ℝ) / scale index ∈ Ioc 0 upper)
    (hambient : ∀ (test : ℝ × Phase → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, if 0 < entry then
        test ((entry : ℝ) / scale index, sample index entry) else 0) / scale index) atTop
        (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar))) :
    ∃ (subsequence : ℕ → ℕ) (density : Label → ℝ × Phase → ℝ),
      StrictMono subsequence ∧
      (∀ tag, Measurable (density tag) ∧ ∀ point, density tag point ∈ Icc 0 1) ∧
      (∀ tag (test : ℝ × Phase → ℝ), Continuous test → HasCompactSupport test →
        Tendsto (fun index ↦ let row := subsequence index
          (∑' entry : ℤ, label row tag entry * test ((entry : ℝ) / scale row, sample row entry)) /
            scale row) atTop
          (𝓝 (∫ point, density tag point * test point ∂(volume : Measure ℝ).prod haar))) := by
  classical
  let positive (entry : ℤ) : ℝ := if 0 < entry then 1 else 0
  let rows (index : ℕ) := phaseSum (scale index) (sample index) positive
  let tagged (index : ℕ) (tag : Label) := phaseSum (scale index) (sample index) (label index tag)
  let base := (volume.restrict (Ioi (0 : ℝ))).prod haar
  have hlocal (index : ℕ) : IsLocallyFiniteMeasure (rows index) :=
    phaseSum_isLocallyFiniteMeasure (hscale index) (sample index) positive
  choose upper _ hupper using hband
  have hle (index : ℕ) (tag : Label) : tagged index tag ≤ rows index := by
    unfold tagged rows phaseSum
    apply _root_.smul_le_smul_left
    refine Measure.le_iff.2 fun region hregion ↦ ?_
    simp only [Measure.sum_apply _ hregion, Measure.smul_apply, smul_eq_mul]
    refine ENNReal.tsum_le_tsum fun entry ↦ mul_le_mul' ?_ le_rfl
    apply ENNReal.ofReal_le_ofReal
    by_cases hp : 0 < entry
    · simpa [positive, hp] using (hweight index tag entry).2
    · have hz : label index tag entry = 0 := by
        by_contra hne
        have hcast : 0 < (entry : ℝ) :=
          (div_pos_iff_of_pos_right (hscale index)).1 (hupper tag index entry hne).1
        exact hp (by exact_mod_cast hcast)
      simp [positive, hp, hz]
  have hsupp (tag : Label) : ∃ band : Set (ℝ × Phase), IsCompact band ∧
      ∀ index, tagged index tag bandᶜ = 0 := by
    let band := Icc 0 (upper tag) ×ˢ (univ : Set Phase)
    have hcompact : IsCompact band := isCompact_Icc.prod isCompact_univ
    refine ⟨band, hcompact, fun index ↦ ?_⟩
    unfold tagged phaseSum
    rw [Measure.smul_apply, Measure.sum_apply _ hcompact.isClosed.measurableSet.compl]
    have hzero (entry : ℤ) : (ENNReal.ofReal (label index tag entry) •
        Measure.dirac ((entry : ℝ) / scale index, sample index entry)) bandᶜ = 0 := by
      by_cases hz : label index tag entry = 0
      · simp [hz]
      · have hm : ((entry : ℝ) / scale index, sample index entry) ∈ band :=
          ⟨Ioc_subset_Icc_self (hupper tag index entry hz), mem_univ _⟩
        rw [Measure.smul_apply, Measure.dirac_apply' _ hcompact.isClosed.measurableSet.compl]
        simp [hm]
    simp only [hzero, tsum_zero, smul_zero]
  have hweak (test : ℝ × Phase → ℝ) (htest : Continuous test) (hc : HasCompactSupport test) :
      Tendsto (fun index ↦ ∫ point, test point ∂rows index) atTop
        (𝓝 (∫ point, test point ∂base)) := by
    have hnonneg (entry : ℤ) : 0 ≤ positive entry := by
      unfold positive
      split <;> simp
    simp only [rows, integral_phaseSum (hscale _) (sample _) hnonneg hc]
    simpa only [positive, ite_mul, one_mul, zero_mul] using hambient test htest hc
  obtain ⟨subsequence, density, hmono, hdensity, hlim⟩ :=
    exists_subsequence_tendsto_integral_mul_of_le_of_isCompact rows base hlocal tagged hle hsupp
      hweak
  let positiveHalf : Set (ℝ × Phase) := Ioi (0 : ℝ) ×ˢ univ
  have hhalf : MeasurableSet positiveHalf := measurableSet_Ioi.prod MeasurableSet.univ
  refine ⟨subsequence, fun tag ↦ positiveHalf.indicator (density tag), hmono,
    fun tag ↦ ⟨(hdensity tag).1.indicator hhalf, ?_⟩, ?_⟩
  · intro point
    change positiveHalf.indicator (density tag) point ∈ Icc 0 1
    by_cases hp : point ∈ positiveHalf
    · rw [indicator_of_mem hp]
      exact (hdensity tag).2 point
    · simp [indicator_of_notMem hp]
  · intro tag test htest hc
    have htarget : (∫ point, positiveHalf.indicator (density tag) point * test point
        ∂(volume : Measure ℝ).prod haar) = ∫ point, density tag point * test point ∂base := by
      have hindicator : (fun point ↦ positiveHalf.indicator (density tag) point * test point) =
          positiveHalf.indicator (fun point ↦ density tag point * test point) := by
        funext point
        by_cases hp : point ∈ positiveHalf <;> simp [hp]
      simp only [hindicator, integral_indicator hhalf, base, Measure.restrict_prod_eq_prod_univ]
      rfl
    rw [htarget]
    simpa only [tagged, integral_phaseSum (hscale _) (sample _)
      (fun entry ↦ (hweight _ _ entry).1) hc] using hlim tag test htest

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
