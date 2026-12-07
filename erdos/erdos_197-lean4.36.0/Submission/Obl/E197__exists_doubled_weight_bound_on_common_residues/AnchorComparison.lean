import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Labels
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Doubling

/-! A pair of rank-ordered windows cannot both contain the midpoint and reflection of
a preceding anchor. Adapted from the supplied Erdos197 MovingAnchors, IndexOrder,
and PhaseEquidistribution files. -/

namespace Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

open Submission.Lib.RankedDilation
open MeasureTheory Set Filter Function ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section

theorem lt_index_of_progression_of_not_hasMonotoneThreeTermAP {enumeration : ℕ → ℕ}
    (havoid : ¬ HasMonotoneThreeTermAP enumeration) (hinjective : Function.Injective enumeration)
    {anchor middle reflected : ℕ} (hanchor : anchor < middle) (hne : middle ≠ reflected)
    (hprogression : enumeration anchor + enumeration reflected =
      enumeration middle + enumeration middle) : reflected < middle := by
  by_cases horder : reflected < middle
  · exact horder
  · have hmiddle : middle < reflected := Nat.lt_of_le_of_ne (Nat.le_of_not_lt horder) hne
    exact (havoid ⟨anchor, middle, reflected, hanchor, hmiddle,
      fun heq ↦ (Nat.ne_of_lt (Nat.lt_trans hanchor hmiddle)) (hinjective heq), hprogression⟩).elim

noncomputable def phaseSample (scale : ℝ) (frequency : Phase) (entry : ℤ) :
    ℝ × Phase :=
  ((entry : ℝ) / scale, entry • frequency)

theorem entryWeight_add_le_one_at_anchor_of_rankUpper_le_rankLower
    {enumeration : Bool → ℕ → ℕ} {colour : Bool}
    (hinjective : Function.Injective (enumeration colour))
    (havoid : ¬ HasMonotoneThreeTermAP (enumeration colour)) {scale : ℝ} (hscale : 0 ≤ scale)
    {first last : Label} (hfirst : first.colour = colour) (hlast : last.colour = colour)
    (hrank : (first.rankUpper : ℝ) ≤ last.rankLower)
    {anchorIndex sourceValue targetValue : ℕ}
    (hbefore : ∀ index ≤ anchorIndex, enumeration colour index < sourceValue)
    (hreflect : enumeration colour anchorIndex + targetValue = sourceValue + sourceValue) :
    first.weight enumeration scale (sourceValue : ℤ) +
      last.weight enumeration scale (targetValue : ℤ) ≤ 1 := by
  classical
  delta Label.weight
  simp only [hfirst, hlast, Int.toNat_natCast]
  split_ifs with hsource htarget htarget
  · obtain ⟨sourceIndex, hsourceIndex⟩ := hsource.2.1
    obtain ⟨targetIndex, htargetIndex⟩ := htarget.2.1
    have hsourceAfter : anchorIndex < sourceIndex := by
      by_contra hnot
      exact (ne_of_lt (hbefore sourceIndex (le_of_not_gt hnot))) hsourceIndex
    have hvalue : sourceValue < targetValue := by
      have hsmall := hbefore anchorIndex le_rfl
      omega
    have hne : sourceIndex ≠ targetIndex := by
      intro heq
      apply hvalue.ne
      rw [← hsourceIndex, ← htargetIndex, heq]
    have hindex := lt_index_of_progression_of_not_hasMonotoneThreeTermAP havoid hinjective
      hsourceAfter hne (by rwa [hsourceIndex, htargetIndex])
    have hle := monotone_rankAt (enumeration colour) hscale hindex.le
    have hsrank := hsource.2.2.2.2
    have htrank := htarget.2.2.2.1
    rw [← hsourceIndex, Function.leftInverse_invFun hinjective sourceIndex] at hsrank
    rw [← htargetIndex, Function.leftInverse_invFun hinjective targetIndex] at htrank
    exact ((hsrank.trans_le hrank).trans htrank).not_ge hle |>.elim
  · norm_num
  · norm_num
  · norm_num

theorem weighted_entryWeight_add_le_at_anchor_of_rankUpper_le_rankLower
    {enumeration : Bool → ℕ → ℕ} {colour : Bool}
    (hinjective : Function.Injective (enumeration colour))
    (havoid : ¬ HasMonotoneThreeTermAP (enumeration colour)) {scale : ℝ} (hscale : 0 < scale)
    {first last : Label} (hfirst : first.colour = colour) (hlast : last.colour = colour)
    (hrank : (first.rankUpper : ℝ) ≤ last.rankLower)
    {anchorIndex sourceValue targetValue : ℕ}
    (hbefore : ∀ index ≤ anchorIndex, enumeration colour index < sourceValue)
    (hreflect : enumeration colour anchorIndex + targetValue = sourceValue + sourceValue) :
    (enumerationWeight scale sourceValue * Real.exp (-(sourceValue : ℝ) / scale)) *
        first.weight enumeration scale (sourceValue : ℤ) +
      enumerationWeight scale targetValue * last.weight enumeration scale (targetValue : ℤ) ≤
      enumerationWeight scale targetValue := by
  have horder : (targetValue : ℝ) ≤ (sourceValue : ℝ) + sourceValue := by
    exact_mod_cast (show targetValue ≤ sourceValue + sourceValue from by omega)
  have hweight : enumerationWeight scale sourceValue * Real.exp (-(sourceValue : ℝ) / scale) ≤
      enumerationWeight scale targetValue := by
    rw [enumerationWeight, enumerationWeight, div_mul_eq_mul_div, ← Real.exp_add, ← add_div,
      ← neg_add]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg horder) hscale.le)) hscale.le
  have hcount := entryWeight_add_le_one_at_anchor_of_rankUpper_le_rankLower hinjective havoid
    hscale.le hfirst hlast hrank hbefore hreflect
  calc
    _ ≤ enumerationWeight scale targetValue *
        first.weight enumeration scale (sourceValue : ℤ) +
        enumerationWeight scale targetValue *
          last.weight enumeration scale (targetValue : ℤ) :=
      add_le_add (mul_le_mul_of_nonneg_right hweight (entryWeight_mem_Icc first _ _ _).1) le_rfl
    _ ≤ enumerationWeight scale targetValue * 1 := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hcount (div_nonneg (Real.exp_pos _).le hscale.le)
    _ = _ := mul_one _

private noncomputable def parityEquiv (anchor : ℤ) : ℤ ≃ {value : ℤ // (value + anchor) % 2 = 0} :=
  Equiv.ofBijective (fun value ↦ ⟨2 * value - anchor, by omega⟩) ⟨by
    intro first last heq
    have hval := congrArg Subtype.val heq
    dsimp only at hval
    omega, by
    intro value
    have hmod := value.property
    refine ⟨(value.val + anchor) / 2, Subtype.ext ?_⟩
    dsimp only
    omega⟩

private def enumerationValue (enumeration : Bool → ℕ → ℕ) (entry : Bool × ℕ) : ℕ :=
  enumeration entry.1 entry.2

private theorem tsum_enumerationValue {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) (term : ℤ → ℝ≥0∞)
    (hnonpos : ∀ value ≤ 0, term value = 0) :
    (∑' value, term value) = ∑' entry : Bool × ℕ, term (enumerationValue enumeration entry) := by
  let embed (entry : Bool × ℕ) : ℤ := enumerationValue enumeration entry
  have hinject : Injective embed := fun _ _ heq ↦ hpartition.injective (Int.ofNat.inj heq)
  have hsupport : support term ⊆ range embed := by
    intro value hvalue
    have hpos : 0 < value := lt_of_not_ge fun hle ↦ hvalue (hnonpos value hle)
    obtain ⟨entry, hentry⟩ := hpartition.equiv.surjective (value.toNat - 1)
    have hval := hpartition.equiv_add_one entry
    rw [hentry] at hval
    refine ⟨entry, ?_⟩
    change (enumeration entry.1 entry.2 : ℤ) = value
    omega
  exact (hinject.tsum_eq hsupport).symm

private theorem weight_nonneg {scale : ℝ} (hscale : 0 < scale) (value : ℕ) :
    0 ≤ enumerationWeight scale value := div_nonneg (Real.exp_pos _).le hscale.le

private theorem lintegral_rankedFiniteMeasure_eq_tsum {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {scale : ℝ} (hscale : 0 < scale)
    (frequency : Phase) (test : Entry → ℝ≥0∞) :
    (∫⁻ entry, test entry ∂(rankedFiniteMeasure hpartition hscale
      (fun value ↦ value • frequency) : Measure _)) =
      ∑' entry : Bool × ℕ,
        ENNReal.ofReal (enumerationWeight scale (enumeration entry.1 entry.2)) *
        test (rankedPoint enumeration scale (fun value ↦ value • frequency) entry) := by
  rw [rankedFiniteMeasure_eq_sum hpartition hscale (fun value ↦ value • frequency)]
  simp only [lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]

private noncomputable def integerWeight (scale : ℝ) (value : ℤ) : ℝ≥0∞ :=
  if 0 < value then ENNReal.ofReal (enumerationWeight scale value.toNat) else 0

private theorem lintegral_ranked_fst_eq_tsum {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {scale : ℝ} (hscale : 0 < scale)
    (frequency : Phase) (test : (ℝ × Phase) → ℝ≥0∞) :
    (∫⁻ entry : Entry, test entry.1 ∂FiniteMeasure.toMeasure
      (rankedFiniteMeasure hpartition hscale (fun value ↦ value • frequency))) =
      ∑' value : ℤ, integerWeight scale value * test (phaseSample scale frequency value) := by
  rw [lintegral_rankedFiniteMeasure_eq_tsum,
    tsum_enumerationValue hpartition _ (fun value hvalue ↦ by
      simp [integerWeight, not_lt.mpr hvalue])]
  apply tsum_congr
  intro entry
  have hpos : 0 < (enumerationValue enumeration entry : ℤ) := by
    exact_mod_cast hpartition.pos entry
  rw [integerWeight, ite_eq_left hpos]
  simp [enumerationValue, rankedPoint, phaseSample, natCast_zsmul]

private theorem lintegral_ranked_label_eq_tsum {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {scale : ℝ} (hscale : 0 < scale)
    (frequency : Phase) (label : Label) (test : (ℝ × Phase) → ℝ≥0∞) :
    (∫⁻ entry in label.window, test entry.1
      ∂(rankedFiniteMeasure hpartition hscale (fun value ↦ value • frequency) : Measure _)) =
      ∑' value : ℤ, integerWeight scale value *
        ENNReal.ofReal (label.weight enumeration scale value) *
          test (phaseSample scale frequency value) := by
  rw [← lintegral_indicator (measurableSet_window label), lintegral_rankedFiniteMeasure_eq_tsum,
    tsum_enumerationValue hpartition _ (fun value hvalue ↦ by
      simp [integerWeight, not_lt.mpr hvalue])]
  apply tsum_congr
  intro entry
  have hpos : 0 < (enumerationValue enumeration entry : ℤ) := by
    exact_mod_cast hpartition.pos entry
  rw [integerWeight, ite_eq_left hpos]
  simp only [enumerationValue,
    entryWeight_eq_indicator_rankedPoint hpartition hscale
      (fun value ↦ value • frequency) label entry, Int.toNat_natCast]
  by_cases hmem : rankedPoint enumeration scale (fun value ↦ value • frequency) entry ∈ label.window
  · rw [indicator_of_mem hmem, indicator_of_mem hmem, ENNReal.ofReal_one, mul_one]
    simp [rankedPoint, phaseSample, natCast_zsmul]
  · simp only [indicator_of_notMem hmem, ENNReal.ofReal_zero, mul_zero, zero_mul]

private theorem tsum_anchor_parity (anchor : ℤ) (term : ℤ → ℝ≥0∞) :
    (∑' value : ℤ, if (value + anchor) % 2 = 0 then term value else 0) =
      ∑' source : ℤ, term (2 * source - anchor) := by
  calc
    _ = ∑' value : ℤ, {value : ℤ | (value + anchor) % 2 = 0}.indicator term value := by
      simp only [indicator_apply, mem_ofPred_eq]
    _ = ∑' value : {value : ℤ // (value + anchor) % 2 = 0}, term value.val :=
      (tsum_subtype {value : ℤ | (value + anchor) % 2 = 0} term).symm
    _ = _ := ((parityEquiv anchor).tsum_eq fun value ↦ term value.val).symm

private noncomputable def anchorMap (scale : ℝ) (frequency : Phase) (anchor : ℕ)
    (point : ℝ × Phase) : ℝ × Phase :=
  (2 * point.1 - (anchor : ℝ) / scale, 2 • point.2 - anchor • frequency)

private theorem continuous_anchorMap (scale : ℝ) (frequency : Phase) (anchor : ℕ) :
    Continuous (anchorMap scale frequency anchor) :=
  ((continuous_const.mul continuous_fst).sub continuous_const).prodMk
    (((continuous_nsmul 2).comp continuous_snd).sub continuous_const)

private theorem anchorMap_phaseSample (scale : ℝ) (frequency : Phase) (anchor : ℕ)
    (value : ℤ) : anchorMap scale frequency anchor (phaseSample scale frequency value) =
      phaseSample scale frequency (2 * value - anchor) := by
  apply Prod.ext
  · simp [anchorMap, phaseSample, sub_div, mul_div_assoc]
  · change (2 : ℕ) • (value • frequency) - anchor • frequency =
      (2 * value - (anchor : ℤ)) • frequency
    rw [sub_zsmul, mul_zsmul, natCast_zsmul, sub_eq_add_neg]
    rfl

private theorem anchorParityTest_phaseSample {coordinate : ℕ} {frequency : Phase}
    (hfrequency : frequency coordinate = halfPhase) (anchor : ℕ) (scale : ℝ) (value : ℤ) :
    (anchorParityTest coordinate (anchor • frequency) (phaseSample scale frequency value) :
      ℝ≥0∞) = if (value + anchor) % 2 = 0 then 1 else 0 := by
  have hcoord : ((phaseSample scale frequency value).2 + anchor • frequency) coordinate =
      (value + anchor : ℤ) • halfPhase := by
    simp [phaseSample, add_zsmul, natCast_zsmul, hfrequency]
  have hsmul : (value + (anchor : ℤ)) • halfPhase = ((value + anchor) % 2) • halfPhase := by
    have hsplit : value + (anchor : ℤ) = (value + anchor) / 2 * 2 + (value + anchor) % 2 := by
      omega
    conv_lhs => rw [hsplit]
    rw [add_zsmul, mul_zsmul, show (2 : ℤ) • halfPhase = 0 from two_nsmul_halfPhase,
      zsmul_zero, zero_add]
  change (evenPhaseTest coordinate ((phaseSample scale frequency value).2 +
      anchor • frequency) : ℝ≥0∞) = _
  split_ifs with hparity
  · rw [evenPhaseTest_apply_of_coord_zero (by rw [hcoord, hsmul, hparity, zero_zsmul])]
    rfl
  · have hodd : (value + (anchor : ℤ)) % 2 = 1 := by omega
    rw [evenPhaseTest_apply_of_coord_half (by rw [hcoord, hsmul, hodd, one_zsmul])]
    rfl

private theorem expBaseTest_phaseSample {scale : ℝ} (hscale : 0 < scale)
    (frequency : Phase) {value : ℤ} (hvalue : 0 ≤ value) :
    (expBaseTest (phaseSample scale frequency value) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-(value : ℝ) / scale)) := by
  have hnonneg : 0 ≤ (value : ℝ) / scale := div_nonneg (by exact_mod_cast hvalue) hscale.le
  rw [expBaseTest_coe]
  change ENNReal.ofReal (Real.exp (-max ((value : ℝ) / scale) 0)) = _
  rw [max_eq_left hnonneg, neg_div]

private theorem prefix_lt_of_entryWeight_ne_zero {enumeration : Bool → ℕ → ℕ}
    {colour : Bool} {anchorIndex : ℕ} {label : Label} {scale : ℝ} (hscale : 0 < scale)
    {value : ℤ} (hweight : label.weight enumeration scale value ≠ 0)
    (hlarge : ∀ index ≤ anchorIndex, (enumeration colour index : ℝ) ≤ label.realLower * scale) :
    0 < value ∧ ∀ index ≤ anchorIndex, enumeration colour index < value.toNat := by
  delta Label.weight at hweight
  split at hweight
  · rename_i hmem
    refine ⟨hmem.1, fun index hindex ↦ ?_⟩
    have hlt := (lt_div_iff₀ hscale).mp hmem.2.2.1.1
    have hlt' := (hlarge index hindex).trans_lt hlt
    rw [← Int.toNat_of_nonneg hmem.1.le] at hlt'
    exact_mod_cast hlt'
  · exact (hweight rfl).elim

private theorem weighted_row_coefficient_le {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {colour : Bool}
    (havoid : ¬ HasMonotoneThreeTermAP (enumeration colour)) {scale : ℝ} (hscale : 0 < scale)
    (frequency : Phase) {first last : Label} (hfirst : first.colour = colour)
    (hlast : last.colour = colour) (hrank : (first.rankUpper : ℝ) ≤ last.rankLower)
    (anchorIndex : ℕ)
    (hlarge : ∀ index ≤ anchorIndex, (enumeration colour index : ℝ) ≤ first.realLower * scale)
    (value : ℤ) :
    let target := 2 * value - enumeration colour anchorIndex
    integerWeight scale value * ENNReal.ofReal (first.weight enumeration scale value) *
        (expBaseTest (phaseSample scale frequency value) : ℝ≥0∞) +
      integerWeight scale target * ENNReal.ofReal (last.weight enumeration scale target) ≤
        integerWeight scale target := by
  dsimp only
  by_cases hweight : first.weight enumeration scale value = 0
  · simp only [hweight, ENNReal.ofReal_zero, mul_zero, zero_mul, zero_add]
    exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (entryWeight_mem_Icc last _ _ _).2)
  · obtain ⟨hpos, hprefix⟩ := prefix_lt_of_entryWeight_ne_zero hscale hweight hlarge
    let target := 2 * value - (enumeration colour anchorIndex : ℤ)
    have hlt := hprefix anchorIndex le_rfl
    have htpos : 0 < target := by dsimp [target]; omega
    have hreflect : enumeration colour anchorIndex + target.toNat = value.toNat + value.toNat :=
      by dsimp [target]; omega
    change integerWeight scale value * _ * _ + integerWeight scale target *
      ENNReal.ofReal (last.weight enumeration scale target) ≤ integerWeight scale target
    rw [integerWeight, ite_eq_left hpos, integerWeight, ite_eq_left htpos,
      expBaseTest_phaseSample hscale frequency hpos.le]
    rw [← Int.toNat_of_nonneg hpos.le, ← Int.toNat_of_nonneg htpos.le]
    simp only [Int.toNat_natCast, Int.cast_natCast]
    rw [mul_right_comm, ← ENNReal.ofReal_mul (weight_nonneg hscale _),
      ← ENNReal.ofReal_mul (mul_nonneg (weight_nonneg hscale _) (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (weight_nonneg hscale _), ← ENNReal.ofReal_add]
    · exact ENNReal.ofReal_le_ofReal
        (weighted_entryWeight_add_le_at_anchor_of_rankUpper_le_rankLower
          (hpartition.1 colour) havoid hscale hfirst hlast hrank hprefix hreflect)
    · exact mul_nonneg (mul_nonneg (weight_nonneg hscale _) (Real.exp_pos _).le)
        (entryWeight_mem_Icc first _ _ _).1
    · exact mul_nonneg (weight_nonneg hscale _) (entryWeight_mem_Icc last _ _ _).1

private theorem lintegral_map_fst_withDensity
    (row : Measure Entry) {weight test : (ℝ × Phase) → ℝ≥0∞}
    (hw : Measurable weight) (ht : Measurable test) :
    (∫⁻ point, test point ∂(Measure.map Prod.fst row).withDensity weight) =
      ∫⁻ entry, weight entry.1 * test entry.1 ∂row := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hw ht,
    lintegral_map (hw.mul ht) measurable_fst]
  rfl

private theorem map_rankLabel_withDensity_add_le_at_anchor {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {colour : Bool}
    (havoid : ¬ HasMonotoneThreeTermAP (enumeration colour)) {scale : ℝ} (hscale : 0 < scale)
    (frequency : Phase) {coordinate : ℕ} (hfrequency : frequency coordinate = halfPhase)
    {first last : Label} (hfirst : first.colour = colour) (hlast : last.colour = colour)
    (hrank : (first.rankUpper : ℝ) ≤ last.rankLower) (anchorIndex : ℕ)
    (hlarge : ∀ index ≤ anchorIndex, (enumeration colour index : ℝ) ≤ first.realLower * scale) :
    let anchor := enumeration colour anchorIndex
    let row := FiniteMeasure.toMeasure
      (rankedFiniteMeasure hpartition hscale (fun value ↦ value • frequency))
    let source := Measure.map Prod.fst (row.restrict first.window)
    let target := Measure.map Prod.fst (row.restrict last.window)
    let base := Measure.map Prod.fst row
    let parity := fun point ↦ (anchorParityTest coordinate (anchor • frequency) point : ℝ≥0∞)
    Measure.map (anchorMap scale frequency anchor) (source.withDensity
      (fun point ↦ (expBaseTest point : ℝ≥0∞))) + target.withDensity parity ≤
        base.withDensity parity := by
  dsimp only
  let anchor := enumeration colour anchorIndex
  let affine := anchorMap scale frequency anchor
  let parity := anchorParityTest coordinate (anchor • frequency)
  let weight := (fun point ↦ (expBaseTest point : ℝ≥0∞))
  let atom := phaseSample scale frequency
  let coeff := integerWeight scale
  let labelCoeff := fun label : Label ↦ fun value : ℤ ↦
    ENNReal.ofReal (label.weight enumeration scale value)
  let row := FiniteMeasure.toMeasure
    (rankedFiniteMeasure hpartition hscale (fun value ↦ value • frequency))
  refine Measure.le_iff.mpr fun region hregion ↦ ?_
  let test : (ℝ × Phase) → ℝ≥0∞ := region.indicator 1
  have htest : Measurable test := measurable_one.indicator hregion
  have haffine := (continuous_anchorMap scale frequency anchor).measurable
  have hp : Measurable fun point ↦ (parity point : ℝ≥0∞) := parity.measurable_coe_ennreal_comp
  have hw : Measurable weight := expBaseTest.measurable_coe_ennreal_comp
  rw [add_apply, ← lintegral_indicator_one hregion, ← lintegral_indicator_one hregion,
    ← lintegral_indicator_one hregion]
  change (∫⁻ point, test point ∂Measure.map affine
      ((Measure.map Prod.fst ((row : Measure _).restrict first.window)).withDensity weight)) +
    (∫⁻ point, test point ∂(Measure.map Prod.fst ((row : Measure _).restrict last.window)).withDensity
        (fun point ↦ (parity point : ℝ≥0∞))) ≤
    ∫⁻ point, test point ∂(Measure.map Prod.fst (row : Measure _)).withDensity
      (fun point ↦ (parity point : ℝ≥0∞))
  rw [lintegral_map htest haffine,
    lintegral_map_fst_withDensity _ hw (show Measurable (fun point ↦ test (affine point)) from
      htest.comp haffine),
    lintegral_ranked_label_eq_tsum hpartition hscale frequency first
      (fun point ↦ weight point * test (affine point)),
    lintegral_map_fst_withDensity _ hp htest, lintegral_ranked_label_eq_tsum hpartition hscale
      frequency last (fun point ↦ (parity point : ℝ≥0∞) * test point),
    lintegral_map_fst_withDensity _ hp htest,
    lintegral_ranked_fst_eq_tsum hpartition hscale frequency
      (fun point ↦ (parity point : ℝ≥0∞) * test point)]
  change (∑' value : ℤ, coeff value * labelCoeff first value *
      (weight (atom value) * test (affine (atom value)))) +
    (∑' value : ℤ, coeff value * labelCoeff last value *
      ((parity (atom value) : ℝ≥0∞) * test (atom value))) ≤
    ∑' value : ℤ, coeff value * ((parity (atom value) : ℝ≥0∞) * test (atom value))
  have hreindex (mass : ℤ → ℝ≥0∞) :
      (∑' value : ℤ, mass value * ((parity (atom value) : ℝ≥0∞) * test (atom value))) =
        ∑' source : ℤ, mass (2 * source - anchor) * test (atom (2 * source - anchor)) := by
    simp only [parity, atom, anchorParityTest_phaseSample hfrequency]
    rw [← tsum_anchor_parity (anchor : ℤ) (fun value ↦
      mass value * test (phaseSample scale frequency value))]
    apply tsum_congr
    intro value
    split_ifs <;> simp
  rw [hreindex (fun value ↦ coeff value * labelCoeff last value), hreindex coeff,
    ← tsum_add]
  apply tsum_le_tsum
  intro value
  dsimp only
  rw [show affine (atom value) = atom (2 * value - anchor) from
    anchorMap_phaseSample scale frequency anchor value, ← mul_assoc, ← add_mul]
  gcongr
  exact weighted_row_coefficient_le hpartition havoid hscale frequency
    hfirst hlast hrank anchorIndex hlarge value

noncomputable def labelMarginal (model : Model) (label : Label) :
    FiniteMeasure (ℝ × Phase) :=
  (model.law.toFiniteMeasure.restrict label.window).map Prod.fst

private theorem eventually_eq_coord_of_tendsto {frequency : ℕ → Phase}
    {coordinate : ℕ} (hfrequency : ∀ index, frequency index coordinate = halfPhase)
    {anchor : ℕ → ℕ} {phase : Phase}
    (hanchor : Tendsto (fun index ↦ anchor index • frequency index) atTop (𝓝 phase)) :
    ∀ᶠ index in atTop, (anchor index • frequency index) coordinate = phase coordinate := by
  let points : Set (AddCircle (1 : ℝ)) := {0, halfPhase}
  have hclosed : IsClosed points := by
    simpa only [points, singleton_union] using
      (isClosed_singleton (x := (0 : AddCircle (1 : ℝ)))).union
        (isClosed_singleton (x := halfPhase))
  have ht : Tendsto (fun index ↦ (anchor index • frequency index) coordinate) atTop
      (𝓝 (phase coordinate)) := ((continuous_apply coordinate).tendsto phase).comp hanchor
  have hmem : ∀ index, (anchor index • frequency index) coordinate ∈ points := by
    intro index
    rw [Pi.smul_apply, hfrequency index, nsmul_halfPhase]
    split_ifs <;> simp [points]
  have hp := hclosed.mem_of_tendsto ht (.of_forall hmem)
  have hcases (index : ℕ) : (anchor index • frequency index) coordinate = 0 ∨
      (anchor index • frequency index) coordinate = halfPhase := by
    simpa only [points, mem_insert_iff, mem_singleton_iff] using hmem index
  rcases (show phase coordinate = 0 ∨ phase coordinate = halfPhase by
    simpa only [points, mem_insert_iff, mem_singleton_iff] using hp) with hz | hh
  · have hn : {halfPhase}ᶜ ∈ 𝓝 (phase coordinate) :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simpa [hz, eq_comm] using halfPhase_ne_zero)
    filter_upwards [ht.eventually_mem hn] with index hindex
    exact ((hcases index).resolve_right hindex).trans hz.symm
  · have hn : {0}ᶜ ∈ 𝓝 (phase coordinate) :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simpa [hh] using halfPhase_ne_zero)
    filter_upwards [ht.eventually_mem hn] with index hindex
    exact ((hcases index).resolve_left hindex).trans hh.symm

theorem map_labelMarginal_withDensity_add_le_at_anchor
    {model : Model} {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (hscale : ∀ index, 0 < model.scale index) {colour : Bool}
    (havoid : ∀ index, ¬ HasMonotoneThreeTermAP (enumerations index colour))
    (hfrequency : ∀ index, model.frequency index (model.ordinaryCoordinate 1) = halfPhase)
    (hrows : Tendsto (fun j ↦ rankedFiniteMeasure (hpartition j) (hscale j)
      (fun value ↦ value • model.frequency j)) atTop (𝓝 model.law.toFiniteMeasure))
    {first last : Label} (hfirst : first.colour = colour) (hlast : last.colour = colour)
    (hrank : (first.rankUpper : ℝ) ≤ last.rankLower) (hpos : 0 < first.realLower)
    (hfrontierFirst : (model.law : Measure Entry) (frontier first.window) = 0)
    (hfrontierLast : (model.law : Measure Entry) (frontier last.window) = 0)
    (anchorIndex : ℕ → ℕ) {phase : Phase}
    (hanchor : Tendsto (fun index ↦
      enumerations index colour (anchorIndex index) • model.frequency index) atTop (𝓝 phase))
    (hprefix : Tendsto (fun index ↦
      (((Finset.range (anchorIndex index + 1)).sup (enumerations index colour) : ℕ) : ℝ) /
        model.scale index) atTop (𝓝 0)) :
    let parity := anchorParityTest (model.ordinaryCoordinate 1) phase
    FiniteMeasure.toMeasure ((weightedFinite (labelMarginal model first) expBaseTest).map
      (anchorAffine phase)) + FiniteMeasure.toMeasure (weightedFinite (labelMarginal model last)
      parity) ≤ FiniteMeasure.toMeasure (weightedFinite (model.law.toFiniteMeasure.map Prod.fst)
      parity) := by
  dsimp only
  let anchor := fun index ↦ enumerations index colour (anchorIndex index)
  let coordinate := model.ordinaryCoordinate 1
  let parity := anchorParityTest coordinate phase
  let row := fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index)
    (fun value ↦ value • model.frequency index)
  let project := fun (law : FiniteMeasure Entry) ↦ law.map Prod.fst
  let source := fun index ↦ (weightedFinite (project ((row index).restrict first.window)) expBaseTest).map
    (anchorMap (model.scale index) (model.frequency index) (anchor index))
  let target := fun index ↦ weightedFinite (project ((row index).restrict last.window)) parity
  let base := fun index ↦ weightedFinite (project (row index)) parity
  have hparity : ∀ᶠ index in atTop,
      anchorParityTest coordinate (anchor index • model.frequency index) = parity := by
    filter_upwards [eventually_eq_coord_of_tendsto hfrequency hanchor] with index hindex
    apply BoundedContinuousFunction.ext
    intro point
    change (dist ((point.2 + anchor index • model.frequency index) coordinate) halfPhase /
      dist 0 halfPhase).toNNReal =
      (dist ((point.2 + phase) coordinate) halfPhase / dist 0 halfPhase).toNNReal
    rw [Pi.add_apply, Pi.add_apply, hindex]
  have hrestrict (label : Label)
      (hnull : (model.law : Measure Entry) (frontier label.window) = 0) :
      Tendsto (fun index ↦ project ((row index).restrict label.window)) atTop
        (𝓝 (labelMarginal model label)) := by
    apply FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ _ continuous_fst
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro test
    exact tendsto_setIntegral_of_null_frontier hrows (measurableSet_window label)
      hnull test
  have hreal : Tendsto (fun index ↦ (anchor index : ℝ) / model.scale index) atTop (𝓝 0) := by
    refine squeeze_zero (fun index ↦ div_nonneg (by positivity) (hscale index).le) ?_ hprefix
    intro index
    apply div_le_div_of_nonneg_right _ (hscale index).le
    exact_mod_cast Finset.le_sup (f := enumerations index colour)
      (Finset.mem_range.mpr (Nat.lt_succ_self (anchorIndex index)))
  have hshift : Tendsto (fun index ↦ (-((anchor index : ℝ) / model.scale index),
      -(anchor index • model.frequency index))) atTop (𝓝 (0, -phase)) := by
    simpa only [neg_zero] using hreal.neg.prodMk_nhds hanchor.neg
  have hsource : Tendsto source atTop
      (𝓝 ((weightedFinite (labelMarginal model first) expBaseTest).map (anchorAffine phase))) := by
    change Tendsto (fun index ↦ (weightedFinite (project ((row index).restrict first.window))
      expBaseTest).map (fun point ↦ (2 * point.1 - (anchor index : ℝ) / model.scale index,
        2 • point.2 - anchor index • model.frequency index))) atTop
      (𝓝 ((weightedFinite (labelMarginal model first) expBaseTest).map
        (fun point ↦ (2 * point.1, 2 • point.2 - phase))))
    have hm := finiteMeasure_map_add (tendsto_withDensity (hrestrict first hfrontierFirst)
      expBaseTest) hshift continuous_doublePoint
    simpa only [doublePoint, Prod.mk_add_mk,
      ← sub_eq_add_neg, add_zero] using hm
  have htarget := tendsto_withDensity (hrestrict last hfrontierLast) parity
  have hbase := tendsto_withDensity
    (FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hrows continuous_fst) parity
  have hratio := hprefix.eventually_lt_const (show (0 : ℝ) < first.realLower by exact_mod_cast hpos)
  have hrow : ∀ᶠ index in atTop, FiniteMeasure.toMeasure (source index) +
      FiniteMeasure.toMeasure (target index) ≤ FiniteMeasure.toMeasure (base index) := by
    filter_upwards [hratio, hparity] with index hlarge hindex
    change FiniteMeasure.toMeasure (source index) + FiniteMeasure.toMeasure
      (weightedFinite (project ((row index).restrict last.window)) parity) ≤
        FiniteMeasure.toMeasure (weightedFinite (project (row index)) parity)
    rw [← hindex]
    have hbound : ∀ position ≤ anchorIndex index,
        (enumerations index colour position : ℝ) ≤ first.realLower * model.scale index := by
      intro position hposition
      have hle := Finset.le_sup (f := enumerations index colour)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hposition))
      exact (by exact_mod_cast hle : (enumerations index colour position : ℝ) ≤ _).trans
        ((div_lt_iff₀ (hscale index)).mp hlarge).le
    simpa only [source, project, row, anchor, FiniteMeasure.toMeasure_map,
      toMeasure_withDensity, FiniteMeasure.restrict_measure_eq] using
      map_rankLabel_withDensity_add_le_at_anchor (hpartition index) (havoid index) (hscale index)
        (model.frequency index) (hfrequency index) hfirst hlast hrank (anchorIndex index) hbound
  apply measure_le_of_integral_le_of_hasCompactSupport
  intro test htest hcompact hnonneg
  let probe : (ℝ × Phase) →ᵇ ℝ := ofCompactSupport test htest hcompact
  change (∫ point, probe point ∂_) ≤ ∫ point, probe point ∂_
  rw [integral_add_measure (probe.integrable _) (probe.integrable _)]
  refine le_of_tendsto_of_tendsto
    ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hsource probe).add
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp htarget probe))
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hbase probe) ?_
  filter_upwards [hrow] with index hle
  rw [← integral_add_measure (probe.integrable _) (probe.integrable _)]
  exact integral_mono_measure hle (.of_forall hnonneg) (probe.integrable _)

theorem ae_density_add_le_one_at_anchor {model : Model}
    (hmass : model.haar univ = 1) (hclosed : IsClosed (model.group : Set Phase))
    (hgroup : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hroots : ∀ (character : ℕ →₀ ℤ) (order : ℕ), 0 < order → ∃ root : ℕ →₀ ℤ,
      ∀ point ∈ model.group, order • characterValue root point = characterValue character point)
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar) (phase : Phase) (first last : Label)
    (hmap : Measure.map (anchorAffine phase) ((expMeasure 1).prod model.haar |>.withDensity
      (fun point ↦ (expBaseTest point : ℝ≥0∞))) =
      ((expMeasure 1).prod model.haar).withDensity
        (fun point ↦ (anchorParityTest (model.ordinaryCoordinate 1) phase point : ℝ≥0∞)))
    (hbound :
      let parity := anchorParityTest (model.ordinaryCoordinate 1) phase
      FiniteMeasure.toMeasure ((weightedFinite (labelMarginal model first) expBaseTest).map
        (anchorAffine phase)) + FiniteMeasure.toMeasure (weightedFinite (labelMarginal model last)
        parity) ≤ FiniteMeasure.toMeasure (weightedFinite (model.law.toFiniteMeasure.map Prod.fst)
        parity)) :
    ∀ᵐ point ∂(expMeasure 1).prod model.haar,
      first.density model point + last.density model (anchorAffine phase point) ≤ 1 := by
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let base := (expMeasure 1).prod model.haar
  let affine := anchorAffine phase
  let weight := fun point ↦ (expBaseTest point : ℝ≥0∞)
  let parity := fun point ↦ (anchorParityTest (model.ordinaryCoordinate 1) phase point : ℝ≥0∞)
  let rn := fun label : Label ↦ (labelMarginal model label : Measure _).rnDeriv base
  have hrn (label : Label) : Measurable (rn label) := Measure.measurable_rnDeriv _ _
  have hweight : Measurable weight := expBaseTest.measurable_coe_ennreal_comp
  have hcont := continuous_anchorAffine phase
  have hlabel (label : Label) : base.withDensity (rn label) =
      (labelMarginal model label : Measure _) :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le
      (map_fst_restrict_le hbase label))
  have hdom := hbound
  dsimp only at hdom
  simp only [FiniteMeasure.toMeasure_map, toMeasure_withDensity,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hbase] at hdom
  change Measure.map affine ((labelMarginal model first : Measure _).withDensity weight) +
    (labelMarginal model last : Measure _).withDensity parity ≤ base.withDensity parity at hdom
  change Measure.map affine (base.withDensity weight) = base.withDensity parity at hmap
  have htarget : (labelMarginal model last : Measure _).withDensity parity =
      (base.withDensity parity).withDensity (rn last) := by
    have hparity : Measurable parity := (anchorParityTest _ _).measurable_coe_ennreal_comp
    rw [← hlabel, ← withDensity_mul _ (hrn last) hparity,
      ← withDensity_mul _ hparity (hrn last), mul_comm]
  rw [← hlabel first, ← withDensity_mul _ (hrn first) hweight, mul_comm,
    withDensity_mul _ hweight (hrn first), htarget, ← hmap,
    Submission.Lib.NormalizedDilation.withDensity_map_eq _ hcont.measurable (hrn last),
    ← Measure.map_add _ _ hcont.measurable, ← withDensity_add_right _
      ((hrn last).comp hcont.measurable)] at hdom
  let support := (univ : Set ℝ) ×ˢ (model.group : Set Phase)
  have hs : MeasurableSet support := MeasurableSet.univ.prod hclosed.measurableSet
  have hsupport : ∀ᵐ point ∂base, point ∈ support :=
    (Measure.ae_prod_iff_ae_ae hs).mpr (.of_forall fun _ ↦
      hgroup.mono (fun _ hp ↦ ⟨mem_univ _, hp⟩))
  have hphase := injOn_two_nsmul_of_coordinate_roots model.group (fun coordinate ↦ by
    obtain ⟨root, hroot⟩ := hroots (Finsupp.single coordinate (1 : ℤ)) 2 (by norm_num)
    refine ⟨root, fun phase hphase ↦ ?_⟩
    simpa only [characterValue_single, one_zsmul] using hroot phase hphase)
  have hinj : InjOn affine support := by
    intro first hfirst last hlast heq
    apply Prod.ext
    · have hreal : 2 * first.1 = 2 * last.1 := congrArg Prod.fst heq
      linarith
    · have htwo : (2 : ℕ) • first.2 - phase =
          (2 : ℕ) • last.2 - phase := congrArg Prod.snd heq
      exact hphase hfirst.2 hlast.2 (sub_left_injective htwo)
  let weighted := base.withDensity weight
  let density := rn first + rn last ∘ affine
  have hdensity : Measurable density := (hrn first).add ((hrn last).comp hcont.measurable)
  have hsWeighted : ∀ᵐ point ∂weighted, point ∈ support :=
    Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous base weight) hsupport
  have hle : weighted.withDensity density ≤ weighted :=
    le_of_map_le_of_injOn hs hcont hinj
      (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous weighted density)
        hsWeighted) hsWeighted hdom
  have : IsFiniteMeasure weighted := by
    refine isFiniteMeasure_withDensity (ne_of_lt ?_)
    exact expBaseTest.lintegral_lt_top_of_nnreal base
  have hae : ∀ᵐ point ∂base, density point ≤ 1 := by
    have h := (Measure.rnDeriv_withDensity weighted hdensity).symm.trans_le
      (Measure.rnDeriv_le_one_of_le hle)
    change density ≤ᵐ[base.withDensity weight] (1 : (ℝ × Phase) → ℝ≥0∞) at h
    rw [Filter.EventuallyLE, ae_withDensity_iff hweight] at h
    filter_upwards [h] with point hp
    apply hp
    change (expBaseTest point : ℝ≥0∞) ≠ 0
    rw [expBaseTest_coe]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  filter_upwards [hae] with point hp
  change (rn first point).toReal + (rn last (affine point)).toReal ≤ 1
  change rn first point + rn last (affine point) ≤ 1 at hp
  have hsum : rn first point + rn last (affine point) ≠ ∞ :=
    ((lt_of_le_of_lt hp ENNReal.one_lt_top)).ne
  rw [← ENNReal.toReal_add (ENNReal.add_ne_top.mp hsum).1 (ENNReal.add_ne_top.mp hsum).2,
    ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hp

end
end Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
