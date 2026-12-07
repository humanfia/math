import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Empirical
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.CountableCharacterGroup
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Exponential
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ExponentialRiemannSum
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Labels
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/RankLimits.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
open Submission.Lib.RankedDilation (rankAt)

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Erdos197

def HasRankedArrayLimit {Phase : Type*} [TopologicalSpace Phase] [MeasurableSpace Phase]
    (enumerations : ℕ → Bool → ℕ → ℕ) (scale : ℕ → ℝ) (phase : ℕ → ℕ → Phase)
    (law : ProbabilityMeasure (RankedPhase Phase)) : Prop :=
  ∀ test : BoundedContinuousFunction (RankedPhase Phase) ℝ,
    Tendsto (fun index ↦ (∑' entry : Bool × ℕ,
      let enumeration := enumerations index entry.1
      let value := enumeration entry.2
      let point := (value : ℝ) / scale index
      Real.exp (-point) * test ((point, phase index value), entry.1,
        rankAt enumeration (scale index) entry.2)) / scale index) atTop
      (𝓝 (∫ entry, test entry ∂(law : Measure (RankedPhase Phase))))

noncomputable def rankedColourMarginal {Phase : Type*} [MeasurableSpace Phase]
    (law : Measure (RankedPhase Phase)) (colour : Bool) : Measure ℝ :=
  Measure.map (fun entry ↦ entry.2.2) (law.restrict {entry | entry.2.1 = colour})

private theorem enumerationWeight_pos {scale : ℝ} (hscale : 0 < scale) (value : ℕ) :
    0 < enumerationWeight scale value := div_pos (Real.exp_pos _) hscale

private theorem enumerationWeight_le {scale : ℝ} (hscale : 0 < scale) (value : ℕ) :
    enumerationWeight scale value ≤ scale⁻¹ := by
  rw [enumerationWeight, ← one_div]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
      hscale.le)) hscale.le

private theorem enumerationWeight_succ (scale : ℝ) (position : ℕ) :
    enumerationWeight scale (position + 1) =
      enumerationWeight scale 1 * Real.exp (-scale⁻¹) ^ position := by
  simp only [enumerationWeight, Nat.cast_add, Nat.cast_one, ← Real.exp_nat_mul, div_eq_mul_inv]
  rw [mul_right_comm, ← Real.exp_add]
  congr 2
  ring

private theorem summable_enumerationWeight {scale : ℝ} (hscale : 0 < scale) :
    Summable (fun position : ℕ ↦ enumerationWeight scale (position + 1)) := by
  have hratio : Real.exp (-scale⁻¹) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hscale))
  have heq : (fun position : ℕ ↦ enumerationWeight scale (position + 1)) =
      (fun position : ℕ ↦ enumerationWeight scale 1 * Real.exp (-scale⁻¹) ^ position) :=
    funext (enumerationWeight_succ scale)
  rw [heq]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le hratio).mul_left _

private noncomputable def enumerationTotal (scale : ℝ) : ℝ :=
  ∑' position : ℕ, enumerationWeight scale (position + 1)

private theorem enumerationTotal_eq {scale : ℝ} (hscale : 0 < scale) :
    enumerationTotal scale = scale⁻¹ / (Real.exp scale⁻¹ - 1) := by
  have hratio : Real.exp (-scale⁻¹) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hscale))
  unfold enumerationTotal
  rw [tsum_congr (enumerationWeight_succ scale), tsum_mul_left,
    tsum_geometric_of_lt_one (Real.exp_pos _).le hratio]
  have hexp : 1 < Real.exp scale⁻¹ := Real.one_lt_exp_iff.mpr (by positivity)
  rw [enumerationWeight, Nat.cast_one, neg_div, one_div, Real.exp_neg]
  field_simp [ne_of_gt hexp, ne_of_gt (Real.exp_pos scale⁻¹), ne_of_gt hscale,
    sub_ne_zero.mpr (ne_of_gt hexp)]

private theorem enumerationTotal_bounds {scale : ℝ} (hscale : 0 < scale) :
    Real.exp (-scale⁻¹) ≤ enumerationTotal scale ∧ enumerationTotal scale ≤ 1 := by
  have hexp : 1 < Real.exp scale⁻¹ := Real.one_lt_exp_iff.mpr (by positivity)
  rw [enumerationTotal_eq hscale]
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr hexp)).mpr
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith [Real.add_one_le_exp (-scale⁻¹)]
  · apply (div_le_iff₀ (sub_pos.mpr hexp)).mpr
    linarith [Real.add_one_le_exp scale⁻¹]

private theorem tendsto_enumerationTotal {scale : ℕ → ℝ} (hscale : ∀ index, 0 < scale index)
    (hdiverge : Tendsto scale atTop atTop) :
    Tendsto (fun index ↦ enumerationTotal (scale index)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun index ↦ (scale index)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdiverge
  have hlow : Tendsto (fun index ↦ Real.exp (-(scale index)⁻¹)) atTop (𝓝 1) := by
    simpa only [neg_zero, Real.exp_zero, Function.comp_def] using
      (Real.continuous_exp.tendsto _).comp hzero.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun index ↦ (enumerationTotal_bounds (hscale index)).1)
    (fun index ↦ (enumerationTotal_bounds (hscale index)).2)

private theorem tsum_partitionWeight {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) (scale : ℝ) :
    (∑' entry : Bool × ℕ, enumerationWeight scale (enumeration entry.1 entry.2)) =
      enumerationTotal scale := by
  simpa only [hpartition.equiv_add_one, enumerationTotal] using
    hpartition.equiv.tsum_eq (fun position ↦ enumerationWeight scale (position + 1))

private theorem sum_colourWeight_le {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {scale : ℝ} (hscale : 0 < scale)
    (colour : Bool) (count : ℕ) :
    ∑ position ∈ Finset.range count, enumerationWeight scale (enumeration colour position) ≤ 1 := by
  let embed : ℕ ↪ Bool × ℕ := ⟨Prod.mk colour, fun _ _ heq ↦ congrArg Prod.snd heq⟩
  let weight (entry : Bool × ℕ) := enumerationWeight scale (enumeration entry.1 entry.2)
  have hsum : Summable weight := summable_partitionWeight hpartition hscale
  calc
    _ = ∑ entry ∈ (Finset.range count).map embed, weight entry := by rw [Finset.sum_map]; rfl
    _ ≤ ∑' entry, weight entry := hsum.sum_le_tsum _ (fun _ _ ↦ (enumerationWeight_pos hscale _).le)
    _ = enumerationTotal scale := tsum_partitionWeight hpartition scale
    _ ≤ 1 := (enumerationTotal_bounds hscale).2

private theorem summable_colourWeight {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {scale : ℝ} (hscale : 0 < scale)
    (colour : Bool) :
    Summable (fun position ↦ enumerationWeight scale (enumeration colour position)) :=
  summable_of_sum_range_le (fun _ ↦ (enumerationWeight_pos hscale _).le)
    (sum_colourWeight_le hpartition hscale colour)

private theorem colourWeight_mem_Icc {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {scale : ℝ} (hscale : 0 < scale)
    (colour : Bool) :
    (∑' position, enumerationWeight scale (enumeration colour position)) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact tsum_nonneg fun position ↦ (enumerationWeight_pos hscale _).le
  · exact (summable_colourWeight hpartition hscale colour).tsum_le_of_sum_range_le
      (sum_colourWeight_le hpartition hscale colour)

private theorem enumerationRank_eq_sum (enumeration : ℕ → ℕ) (scale : ℝ) (position : ℕ) :
    rankAt enumeration scale position =
      ∑ earlier ∈ Finset.range position, enumerationWeight scale (enumeration earlier) := by
  simp only [rankAt, Finset.sum_div, enumerationWeight]

private theorem enumerationRank_mem_Icc {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {scale : ℝ} (hscale : 0 < scale)
    (colour : Bool) (position : ℕ) :
    rankAt (enumeration colour) scale position ∈ Icc (0 : ℝ) 1 := by
  rw [enumerationRank_eq_sum]
  exact ⟨Finset.sum_nonneg (fun _ _ ↦ (enumerationWeight_pos hscale _).le),
    ((summable_colourWeight hpartition hscale colour).sum_le_tsum _
      (fun _ _ ↦ (enumerationWeight_pos hscale _).le)).trans
        (colourWeight_mem_Icc hpartition hscale colour).2⟩

theorem hasRankedArrayLimit_iff_tendsto_rankedFiniteMeasure {Phase : Type*}
    [TopologicalSpace Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    [MeasurableSingletonClass Phase]
    {enumerations : ℕ → Bool → ℕ → ℕ} {scale : ℕ → ℝ} {phase : ℕ → ℕ → Phase}
    {law : ProbabilityMeasure (RankedPhase Phase)}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (hscale : ∀ index, 0 < scale index) :
    HasRankedArrayLimit enumerations scale phase law ↔
      Tendsto (fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index) (phase index))
        atTop (𝓝 law.toFiniteMeasure) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [HasRankedArrayLimit, integral_rankedFiniteMeasure, rankedPoint, enumerationWeight,
    neg_div, div_mul_eq_mul_div, tsum_div_const,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]

private noncomputable def rankedDeficit {Phase : Type*} [MeasurableSpace Phase]
    (scale : ℝ) (phase : ℕ → Phase) : Measure (RankedPhase Phase) :=
  ENNReal.ofReal (1 - enumerationTotal scale) • Measure.dirac ((0, phase 0), false, 0)

private noncomputable def rankedEmpirical {Phase : Type*} [MeasurableSpace Phase]
    {enumeration : Bool → ℕ → ℕ} (hpartition : IsEnumerationPartition enumeration)
    {scale : ℝ} (hscale : 0 < scale) (phase : ℕ → Phase) :
    ProbabilityMeasure (RankedPhase Phase) := by
  refine ⟨rankedAtomic enumeration scale phase + rankedDeficit scale phase, ⟨?_⟩⟩
  simp only [rankedAtomic, rankedDeficit, Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ,
    Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (enumerationWeight_pos hscale _).le)
    (summable_partitionWeight hpartition hscale), tsum_partitionWeight hpartition,
    ← ENNReal.ofReal_add ((Real.exp_pos _).le.trans (enumerationTotal_bounds hscale).1)
      (sub_nonneg.mpr (enumerationTotal_bounds hscale).2), add_sub_cancel, ENNReal.ofReal_one]

private theorem integral_rankedEmpirical {Phase : Type*} [TopologicalSpace Phase]
    [MeasurableSpace Phase] [BorelSpace Phase] [T2Space Phase] [SecondCountableTopology Phase]
    {enumeration : Bool → ℕ → ℕ} (hpartition : IsEnumerationPartition enumeration)
    {scale : ℝ} (hscale : 0 < scale) (phase : ℕ → Phase)
    (test : BoundedContinuousFunction (RankedPhase Phase) ℝ) :
    (∫ point, test point ∂(rankedEmpirical hpartition hscale phase : Measure (RankedPhase Phase))) =
      (∑' entry : Bool × ℕ, enumerationWeight scale (enumeration entry.1 entry.2) *
        test (rankedPoint enumeration scale phase entry)) +
        (1 - enumerationTotal scale) * test ((0, phase 0), false, 0) := by
  have htest : Integrable test (rankedEmpirical hpartition hscale phase :
      Measure (RankedPhase Phase)) := test.integrable (rankedEmpirical hpartition hscale phase)
  change Integrable test (rankedAtomic enumeration scale phase + rankedDeficit scale phase) at htest
  change (∫ point, test point ∂(rankedAtomic enumeration scale phase +
    rankedDeficit scale phase)) = _
  obtain ⟨hatomic, hdeficit⟩ := integrable_add_measure.mp htest
  rw [integral_add_measure hatomic hdeficit, integral_rankedAtomic enumeration hscale,
    rankedDeficit, integral_smul_measure, integral_dirac]
  simp only [ENNReal.toReal_ofReal (sub_nonneg.mpr (enumerationTotal_bounds hscale).2), smul_eq_mul]

private theorem rankedEmpirical_compl_le {Phase : Type*} [MeasurableSpace Phase]
    {enumeration : Bool → ℕ → ℕ} (hpartition : IsEnumerationPartition enumeration)
    {scale : ℝ} (hscale : 0 < scale) (phase : ℕ → Phase) {bound : ℝ} (hbound : 0 ≤ bound) :
    (rankedEmpirical hpartition hscale phase : Measure (RankedPhase Phase))
      (((Icc 0 bound ×ˢ (univ : Set Phase)) ×ˢ (univ : Set Bool) ×ˢ Icc 0 1)ᶜ) ≤
      ENNReal.ofReal (2 * Real.exp (-bound / 2)) := by
  let band : Set (RankedPhase Phase) := (Icc 0 bound ×ˢ univ) ×ˢ univ ×ˢ Icc 0 1
  have hband : MeasurableSet band :=
    (measurableSet_Icc.prod MeasurableSet.univ).prod (MeasurableSet.univ.prod measurableSet_Icc)
  have hzero : (((0, phase 0), false, 0) : RankedPhase Phase) ∈ band := by simp [band, hbound]
  change (rankedAtomic enumeration scale phase + rankedDeficit scale phase) bandᶜ ≤ _
  rw [Measure.add_apply, rankedDeficit, Measure.smul_apply, Measure.dirac_apply' _ hband.compl]
  simp only [indicator_of_notMem (notMem_compl_iff.mpr hzero), smul_eq_mul, mul_zero, add_zero,
    rankedAtomic, Measure.sum_apply _ hband.compl]
  have hdouble : 0 < 2 * scale := by positivity
  have hsum := (summable_partitionWeight hpartition hdouble).mul_left (2 * Real.exp (-bound / 2))
  refine (ENNReal.tsum_le_tsum (g := fun entry : Bool × ℕ ↦
    ENNReal.ofReal (2 * Real.exp (-bound / 2) *
      enumerationWeight (2 * scale) (enumeration entry.1 entry.2))) ?_).trans ?_
  · intro entry
    rw [Measure.smul_apply, Measure.dirac_apply' _ hband.compl, smul_eq_mul]
    by_cases hmem : rankedPoint enumeration scale phase entry ∈ band
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hmem), mul_zero]
      exact zero_le
    · rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
      apply ENNReal.ofReal_le_ofReal
      have hpoint : bound < (enumeration entry.1 entry.2 : ℝ) / scale := by
        have hnonneg : 0 ≤ (enumeration entry.1 entry.2 : ℝ) / scale := by positivity
        by_contra! hle
        exact hmem ⟨⟨⟨hnonneg, hle⟩, mem_univ _⟩, mem_univ _,
          enumerationRank_mem_Icc hpartition hscale entry.1 entry.2⟩
      have heq : (2 * Real.exp (-bound / 2)) *
          (Real.exp (-(enumeration entry.1 entry.2 : ℝ) / (2 * scale)) / (2 * scale)) =
          Real.exp (-bound / 2 + -(enumeration entry.1 entry.2 : ℝ) / (2 * scale)) / scale := by
        rw [Real.exp_add]
        ring
      simp only [enumerationWeight]
      rw [heq]
      apply div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hscale.le
      rw [show -(enumeration entry.1 entry.2 : ℝ) / (2 * scale) =
        (-(enumeration entry.1 entry.2 : ℝ) / scale) / 2 by ring]
      rw [neg_div] at *
      linarith only [hpoint]
  · have hnonneg (entry : Bool × ℕ) : 0 ≤ 2 * Real.exp (-bound / 2) *
        enumerationWeight (2 * scale) (enumeration entry.1 entry.2) :=
      mul_nonneg (by positivity) (enumerationWeight_pos hdouble _).le
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum,
      tsum_mul_left, tsum_partitionWeight hpartition]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
      (enumerationTotal_bounds hdouble).2)

private theorem isTightMeasureSet_rankedEmpirical {Phase : Type*} [TopologicalSpace Phase]
    [CompactSpace Phase] [MeasurableSpace Phase] {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index)) {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (phase : ℕ → ℕ → Phase) :
    IsTightMeasureSet (range fun index ↦
      (rankedEmpirical (hpartition index) (hscale index) (phase index) :
        Measure (RankedPhase Phase))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro error herror
  by_cases htop : error = ⊤
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ htop ▸ le_top⟩
  have hpos := ENNReal.toReal_pos (ne_of_gt herror) htop
  obtain ⟨logBound, hlogBound⟩ := eventually_atBot.mp
    (Real.tendsto_exp_atBot.eventually (gt_mem_nhds (half_pos hpos)))
  let bound := max 0 (-2 * logBound)
  have hnneg : 0 ≤ bound := le_max_left _ _
  have hle : -bound / 2 ≤ logBound := by
    have := le_max_right 0 (-2 * logBound)
    dsimp [bound]
    linarith
  refine ⟨(Icc 0 bound ×ˢ univ) ×ˢ univ ×ˢ Icc 0 1,
    (isCompact_Icc.prod isCompact_univ).prod (isCompact_univ.prod isCompact_Icc), ?_⟩
  rintro _ ⟨index, rfl⟩
  refine (rankedEmpirical_compl_le (hpartition index) (hscale index) (phase index) hnneg).trans ?_
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal (by linarith [hlogBound _ hle])

private theorem tendsto_rankedFiniteMeasure_of_tendsto_rankedEmpirical {Phase : Type*}
    [TopologicalSpace Phase] [MeasurableSpace Phase] [BorelSpace Phase] [T2Space Phase]
    [SecondCountableTopology Phase] {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index)) {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    {phase : ℕ → ℕ → Phase} {law : ProbabilityMeasure (RankedPhase Phase)}
    (hweak : Tendsto (fun index ↦ rankedEmpirical (hpartition index) (hscale index) (phase index))
      atTop (𝓝 law)) :
    Tendsto (fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index) (phase index))
      atTop (𝓝 law.toFiniteMeasure) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro test
  simp only [integral_rankedFiniteMeasure,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak test
  simp only [integral_rankedEmpirical] at htest
  have hdeficit : Tendsto (fun index ↦ 1 - enumerationTotal (scale index)) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_enumerationTotal hscale hdiverge).const_sub (1 : ℝ)
  have hcorrection : Tendsto (fun index ↦
      (1 - enumerationTotal (scale index)) * test ((0, phase index 0), false, 0)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun index ↦ ?_)
    · simpa only [zero_mul] using hdeficit.mul_const ‖test‖
    · rw [norm_mul, Real.norm_eq_abs (1 - _),
        abs_of_nonneg (sub_nonneg.mpr (enumerationTotal_bounds (hscale index)).2)]
      exact mul_le_mul_of_nonneg_left (test.norm_coe_le_norm _) (by
        exact sub_nonneg.mpr (enumerationTotal_bounds (hscale index)).2)
  have hsample := htest.sub hcorrection
  simp only [add_sub_cancel_right, sub_zero] at hsample
  exact hsample

theorem exists_subsequence_tendsto_rankedFiniteMeasure {Phase : Type*} [TopologicalSpace Phase]
    [CompactSpace Phase] [MetrizableSpace Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    (enumerations : ℕ → Bool → ℕ → ℕ)
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    (phase : ℕ → ℕ → Phase) :
    ∃ (subsequence : ℕ → ℕ) (law : ProbabilityMeasure (RankedPhase Phase)),
      StrictMono subsequence ∧
      Tendsto (fun index ↦ rankedFiniteMeasure (hpartition (subsequence index))
        (hscale (subsequence index)) (phase (subsequence index))) atTop
        (𝓝 law.toFiniteMeasure) := by
  let row (index : ℕ) := rankedEmpirical (hpartition index) (hscale index) (phase index)
  have htight := isTightMeasureSet_rankedEmpirical hpartition hscale phase
  have hset : {((law : ProbabilityMeasure (RankedPhase Phase)) : Measure (RankedPhase Phase)) |
      law ∈ range row} = range (fun index ↦ (row index : Measure (RankedPhase Phase))) := by
    ext measure
    constructor
    · rintro ⟨_, ⟨index, rfl⟩, rfl⟩
      exact ⟨index, rfl⟩
    · rintro ⟨index, rfl⟩
      exact ⟨row index, mem_range_self index, rfl⟩
  have hcompact := isCompact_closure_of_isTightMeasureSet (hset.symm ▸ htight)
  obtain ⟨law, -, subsequence, hsub, hweak⟩ :=
    hcompact.tendsto_subseq (fun index ↦ subset_closure (mem_range_self index))
  exact ⟨subsequence, law, hsub, tendsto_rankedFiniteMeasure_of_tendsto_rankedEmpirical
    (fun index ↦ hpartition (subsequence index)) (fun index ↦ hscale (subsequence index))
    (hdiverge.comp hsub.tendsto_atTop) hweak⟩

private theorem tsum_pos_int_eq_tsum_nat_succ (summand : ℤ → ℝ) :
    (∑' entry : ℤ, if 0 < entry then summand entry else 0) =
      ∑' entry : ℕ, summand (entry + 1) := by
  let positive := Ioi (0 : ℤ)
  let equiv : ℕ ≃ positive := Equiv.ofBijective
    (fun entry : ℕ ↦ ⟨(entry : ℤ) + 1, by change 0 < (entry : ℤ) + 1; omega⟩) (by
      constructor
      · intro first last hsame
        have heq := congrArg Subtype.val hsame
        change (first : ℤ) + 1 = (last : ℤ) + 1 at heq
        omega
      · intro ⟨entry, hentry⟩
        change 0 < entry at hentry
        refine ⟨(entry - 1).toNat, Subtype.ext ?_⟩
        change ((entry - 1).toNat : ℤ) + 1 = entry
        omega)
  rw [← show (∑' entry : positive, summand entry) =
      (∑' entry : ℤ, if 0 < entry then summand entry else 0) by
        simpa only [positive, indicator_apply, mem_Ioi] using tsum_subtype positive summand]
  exact (equiv.tsum_eq (fun entry : positive ↦ summand entry)).symm

theorem map_fst_eq_prod_expMeasure_of_tendsto_rankedFiniteMeasure {Phase : Type*}
    [TopologicalSpace Phase] [CompactSpace Phase] [MetrizableSpace Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    {scale : ℕ → ℝ} (hscale : ∀ index, 0 < scale index) {phase : ℕ → ℤ → Phase}
    {law : ProbabilityMeasure (RankedPhase Phase)}
    (hlimit : Tendsto (fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index)
      (fun value ↦ phase index value)) atTop (𝓝 law.toFiniteMeasure))
    (haar : Measure Phase) [IsProbabilityMeasure haar]
    (hambient : ∀ (test : ℝ × Phase → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, if 0 < entry then
        test ((entry : ℝ) / scale index, phase index entry) else 0) / scale index) atTop
        (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar))) :
    Measure.map Prod.fst (law : Measure (RankedPhase Phase)) =
      (ProbabilityTheory.expMeasure 1).prod haar := by
  let : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro test
  let lifted : BoundedContinuousFunction (RankedPhase Phase) ℝ :=
    test.toBoundedContinuousFunction.compContinuous ⟨Prod.fst, continuous_fst⟩
  let weighted : ℝ × Phase → ℝ := fun point ↦ Real.exp (-point.1) * test point
  have hdensity : Measurable (fun point : ℝ ↦ ENNReal.ofReal (Real.exp (-point))) :=
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hweight : Continuous (fun point : ℝ × Phase ↦ Real.exp (-point.1)) :=
    Real.continuous_exp.comp continuous_fst.neg
  have hbase := hambient weighted (hweight.mul test.continuous) test.hasCompactSupport.mul_left
  have hranked := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlimit lifted
  have hrow (index : ℕ) : (∫ point, lifted point ∂(rankedFiniteMeasure (hpartition index)
      (hscale index) (fun value ↦ phase index value) : Measure (RankedPhase Phase))) =
      (∑' entry : ℤ, if 0 < entry then
        weighted ((entry : ℝ) / scale index, phase index entry) else 0) / scale index := by
    simp only [lifted, BoundedContinuousFunction.compContinuous_apply,
      CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply, ContinuousMap.coe_mk]
    rw [integral_rankedFiniteMeasure_fst, tsum_pos_int_eq_tsum_nat_succ, ← tsum_div_const]
    apply tsum_congr
    intro entry
    simp only [weighted, enumerationWeight, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Nat.cast_add, Nat.cast_one, neg_div, div_mul_eq_mul_div]
  have hmap : AEStronglyMeasurable (fun point ↦ test point)
      (Measure.map Prod.fst (law : Measure (RankedPhase Phase))) :=
    test.continuous.aestronglyMeasurable
  have hweighted : (∫ point, test point ∂(ProbabilityTheory.expMeasure 1).prod haar) =
      ∫ point, weighted point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar := by
    have hexp : ProbabilityTheory.expMeasure 1 = (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun point ↦ ENNReal.ofReal (Real.exp (-point))) := by
      simpa only [one_mul] using expMeasure_eq_withDensity 1
    have hdensityProd : Measurable (fun point : ℝ × Phase ↦
        ENNReal.ofReal (Real.exp (-point.1))) := hdensity.comp measurable_fst
    rw [hexp, prod_withDensity_left hdensity,
      integral_withDensity_eq_integral_toReal_smul hdensityProd
        (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)) (fun point ↦ test point)]
    simp only [weighted, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  rw [integral_map measurable_fst.aemeasurable hmap, hweighted]
  exact tendsto_nhds_unique (hranked.congr hrow) hbase

private noncomputable def colourRankTest {Phase : Type*} [TopologicalSpace Phase]
    (colour : Bool) (test : BoundedContinuousFunction ℝ ℝ) :
    BoundedContinuousFunction (RankedPhase Phase) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun point ↦ if point.2.1 = colour then test point.2.2 else 0)
    (by
      have hc : Continuous (fun tag : Bool ↦ if tag = colour then (1 : ℝ) else 0) :=
        continuous_of_discreteTopology
      convert (hc.comp continuous_snd.fst).mul (test.continuous.comp continuous_snd.snd) using 1
      ext point
      split <;> simp_all) ‖test‖ (by
        intro point
        split
        · exact test.norm_coe_le_norm _
        · simp)

private theorem integral_rankedColourMarginal {Phase : Type*} [MeasurableSpace Phase]
    [TopologicalSpace Phase] (law : Measure (RankedPhase Phase)) (colour : Bool)
    (test : BoundedContinuousFunction ℝ ℝ) :
    (∫ rank, test rank ∂rankedColourMarginal law colour) =
      ∫ point, colourRankTest colour test point ∂law := by
  let band : Set (RankedPhase Phase) := {point | point.2.1 = colour}
  have hband : MeasurableSet band :=
    (measurableSet_singleton colour).preimage (measurable_fst.comp measurable_snd)
  have hrank : Measurable (fun point : RankedPhase Phase ↦ point.2.2) :=
    measurable_snd.comp measurable_snd
  rw [rankedColourMarginal, integral_map hrank.aemeasurable
    test.continuous.aestronglyMeasurable, ← integral_indicator hband]
  apply integral_congr_ae
  filter_upwards with point
  by_cases hcolour : point ∈ band
  · rw [indicator_of_mem hcolour]
    exact (ite_eq_left (show point.2.1 = colour from hcolour)).symm
  · rw [indicator_of_notMem hcolour]
    exact (ite_eq_right (show point.2.1 ≠ colour from hcolour)).symm

private theorem tendsto_colourRankSum {Phase : Type*} [TopologicalSpace Phase]
    [MeasurableSpace Phase] [BorelSpace Phase] [MeasurableSingletonClass Phase]
    {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    {scale : ℕ → ℝ} (hscale : ∀ index, 0 < scale index) {phase : ℕ → ℕ → Phase}
    {law : ProbabilityMeasure (RankedPhase Phase)}
    (hlimit : Tendsto (fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index)
      (phase index)) atTop (𝓝 law.toFiniteMeasure)) (colour : Bool)
    (test : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun index ↦ ∑' position : ℕ,
      enumerationWeight (scale index) (enumerations index colour position) *
        test (rankAt (enumerations index colour) (scale index) position)) atTop
      (𝓝 (∫ rank, test rank ∂rankedColourMarginal (law : Measure (RankedPhase Phase)) colour)) := by
  let band : Set (Bool × ℕ) := {entry | entry.1 = colour}
  let equiv : ℕ ≃ band :=
    { toFun := fun position ↦ ⟨(colour, position), rfl⟩
      invFun := fun entry ↦ entry.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨entry, hentry⟩ ↦ Subtype.ext (Prod.ext hentry.symm rfl) }
  rw [integral_rankedColourMarginal]
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
  refine (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlimit
    (colourRankTest colour test)).congr fun index ↦ ?_
  rw [integral_rankedFiniteMeasure]
  let summand (entry : Bool × ℕ) :=
    enumerationWeight (scale index) (enumerations index entry.1 entry.2) *
      test (rankAt (enumerations index entry.1) (scale index) entry.2)
  have hequiv : (∑' position : ℕ, summand (colour, position)) =
      ∑' entry : band, summand entry := equiv.tsum_eq (fun entry : band ↦ summand entry)
  rw [hequiv, tsum_subtype]
  apply tsum_congr
  intro entry
  change enumerationWeight (scale index) (enumerations index entry.1 entry.2) *
    (if entry.1 = colour then
      test (rankAt (enumerations index entry.1) (scale index) entry.2) else 0) =
    band.indicator summand entry
  by_cases hcolour : entry ∈ band
  · rw [ite_eq_left (show entry.1 = colour from hcolour), indicator_of_mem hcolour]
  · rw [ite_eq_right (show entry.1 ≠ colour from hcolour), mul_zero,
      indicator_of_notMem hcolour]

theorem rankedColourMarginal_eq_restrict_of_tendsto_rankedFiniteMeasure {Phase : Type*}
    [TopologicalSpace Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    [MeasurableSingletonClass Phase] {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index)) {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    {phase : ℕ → ℕ → Phase} {law : ProbabilityMeasure (RankedPhase Phase)}
    (hlimit : Tendsto (fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index)
      (phase index)) atTop (𝓝 law.toFiniteMeasure)) (colour : Bool) :
    ∃ mass ∈ Icc (0 : ℝ) 1,
      rankedColourMarginal (law : Measure (RankedPhase Phase)) colour =
        volume.restrict (Icc 0 mass) := by
  let marginal := rankedColourMarginal (law : Measure (RankedPhase Phase)) colour
  let : IsFiniteMeasure marginal := Measure.isFiniteMeasure_map _ _
  let mass := marginal.real univ
  let weight (index position : ℕ) :=
    enumerationWeight (scale index) (enumerations index colour position)
  have hmass : Tendsto (fun index ↦ ∑' position, weight index position) atTop (𝓝 mass) := by
    simpa [weight, mass, marginal] using
      tendsto_colourRankSum hpartition hscale hlimit colour (BoundedContinuousFunction.const ℝ 1)
  have hmem : mass ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hmass (Eventually.of_forall fun index ↦
      colourWeight_mem_Icc (hpartition index) (hscale index) colour)
  refine ⟨mass, hmem, ?_⟩
  let : IsFiniteMeasure (volume.restrict (Icc 0 mass)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro test
  let bounded := test.toBoundedContinuousFunction
  let rankSum (index : ℕ) := ∑' position, weight index position *
    test (rankAt (enumerations index colour) (scale index) position)
  have hank : Tendsto rankSum atTop (𝓝 (∫ rank, test rank ∂marginal)) :=
    tendsto_colourRankSum hpartition hscale hlimit colour bounded
  have hprimitive : Continuous (fun upper : ℝ ↦ ∫ point in (0 : ℝ)..upper, test point) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ test.continuous.intervalIntegrable _ _) 0
  have hint := hprimitive.continuousAt.tendsto.comp hmass
  have herr : Tendsto (fun index ↦ rankSum index -
      ∫ point in (0 : ℝ)..(∑' position, weight index position), test point) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro error herror
    obtain ⟨mesh, hmesh, htest⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous test.continuous.continuousOn) (error / 2)
      (half_pos herror)
    have hmeshLimit : Tendsto (fun index ↦ (scale index)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hdiverge
    filter_upwards [hmeshLimit.eventually (gt_mem_nhds hmesh)] with index hindex
    rw [dist_zero_right]
    refine lt_of_le_of_lt ?_ (half_lt_self herror)
    simpa only [rankSum, weight, bounded, enumerationRank_eq_sum,
      CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply] using
      intervalIntegral.norm_tsum_mul_sub_integral_le
      (fun position ↦ (enumerationWeight_pos (hscale index) _).le)
      (summable_colourWeight (hpartition index) (hscale index) colour)
      (colourWeight_mem_Icc (hpartition index) (hscale index) colour).2 bounded
      (fun position ↦ (enumerationWeight_le (hscale index) _).trans_lt hindex) htest
  have hRankIntegral := tendsto_nhds_unique (hank.sub hint) herr
  rw [← sub_eq_zero, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hmem.1]
  exact hRankIntegral

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
