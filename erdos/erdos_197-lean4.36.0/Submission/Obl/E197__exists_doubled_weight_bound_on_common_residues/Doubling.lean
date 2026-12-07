import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.WeakMeasures
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Empirical
import Submission.Lib.NormalizedDilation.Projection

/-! Parity and the change of base measure under an affine doubling map. Adapted from the
supplied Erdos197 PhaseDoubling and CountableCharacterGroup files. -/

namespace Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

open Submission.Lib.RankedDilation
open MeasureTheory Set Filter Function ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section

theorem characterValue_single (coordinate : ℕ) (coefficient : ℤ) (phase : Phase) :
    characterValue (Finsupp.single coordinate coefficient) phase = coefficient • phase coordinate :=
  Finsupp.sum_single_index (h := fun index (weight : ℤ) ↦ weight • phase index) (zero_zsmul _)

theorem characterValue_zsmul (character : ℕ →₀ ℤ) (entry : ℤ) (frequency : Phase) :
    characterValue character (entry • frequency) = entry • characterValue character frequency := by
  simp only [characterValue, Finsupp.sum, Finset.smul_sum, Pi.smul_apply]
  exact Finset.sum_congr rfl fun coordinate _ ↦ smul_comm (character coordinate) entry _

private noncomputable def evenIndexEquiv : ℕ ≃ {index : ℕ // (index + 1) % 2 = 0} :=
  Equiv.ofBijective (fun index ↦ ⟨2 * index + 1, by omega⟩) ⟨by
    intro first last heq
    have hval := congrArg Subtype.val heq
    dsimp only at hval
    omega, by
    intro index
    have hmod := index.property
    refine ⟨index.val / 2, Subtype.ext ?_⟩
    dsimp only
    omega⟩

private theorem evenIndexEquiv_add_one (index : ℕ) :
    (evenIndexEquiv index).val + 1 = 2 * (index + 1) := by
  change 2 * index + 1 + 1 = _
  omega

theorem tsum_positive_even (test : ℕ → ℝ) :
    (∑' index : ℕ, if (index + 1) % 2 = 0 then test (index + 1) else 0) =
      ∑' index : ℕ, test (2 * (index + 1)) := by
  let even : Set ℕ := {index | (index + 1) % 2 = 0}
  calc
    _ = ∑' index : ℕ, even.indicator (fun entry ↦ test (entry + 1)) index := by
      apply tsum_congr
      intro index
      rw [Set.indicator_apply]
      rfl
    _ = _ := by
      rw [← tsum_subtype]
      change (∑' index : {index : ℕ // (index + 1) % 2 = 0}, test (index.val + 1)) = _
      simpa only [evenIndexEquiv_add_one] using
        (evenIndexEquiv.tsum_eq fun index ↦ test (index.val + 1)).symm

theorem injOn_two_nsmul_of_coordinate_roots (group : AddSubgroup Phase)
    (hroot : ∀ coordinate : ℕ, ∃ root : ℕ →₀ ℤ,
      ∀ phase ∈ group, (2 : ℕ) • characterValue root phase = phase coordinate) :
    InjOn (fun phase : Phase ↦ (2 : ℕ) • phase) group := by
  intro left hleft right hright heq
  change (2 : ℕ) • left = (2 : ℕ) • right at heq
  have hzero : (2 : ℕ) • (left - right) = 0 := by rw [nsmul_sub, heq, sub_self]
  funext coordinate
  obtain ⟨root, hroot⟩ := hroot coordinate
  have hcoord := hroot (left - right) (group.sub_mem hleft hright)
  have hchar := characterValue_zsmul root (2 : ℤ) (left - right)
  change characterValue root ((↑(2 : ℕ) : ℤ) • (left - right)) =
    (↑(2 : ℕ) : ℤ) • characterValue root (left - right) at hchar
  rw [natCast_zsmul, hzero, natCast_zsmul, hcoord] at hchar
  apply sub_eq_zero.mp
  simpa [characterValue] using hchar.symm

noncomputable def halfPhase : AddCircle (1 : ℝ) := ↑(1 / 2 : ℝ)

theorem halfPhase_ne_zero : halfPhase ≠ 0 := by
  unfold halfPhase
  intro hzero
  rw [AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨multiple, hmultiple⟩ := hzero
  rw [zsmul_eq_mul, mul_one] at hmultiple
  have hcast : (0 : ℝ) < multiple ∧ (multiple : ℝ) < 1 := by constructor <;> linarith
  have hstrict : 0 < multiple ∧ multiple < 1 := by exact_mod_cast hcast
  omega

theorem two_nsmul_halfPhase : (2 : ℕ) • halfPhase = 0 := by
  change (2 : ℕ) • ((↑(1 / 2 : ℝ)) : AddCircle (1 : ℝ)) = 0
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  convert AddCircle.coe_period (p := (1 : ℝ)) using 2
  norm_num

theorem nsmul_halfPhase (entry : ℕ) :
    entry • halfPhase = if entry % 2 = 0 then 0 else halfPhase := by
  have hentry : entry = 2 * (entry / 2) + entry % 2 := by omega
  have hmul : (2 * (entry / 2)) • halfPhase = 0 := by
    rw [mul_nsmul, two_nsmul_halfPhase, nsmul_zero]
  conv_lhs => rw [hentry, add_nsmul, hmul, zero_add]
  split_ifs with heven
  · rw [heven, zero_nsmul]
  · have hodd : entry % 2 = 1 := by omega
    rw [hodd, one_nsmul]

noncomputable def evenPhaseTest (coordinate : ℕ) : Phase →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun phase ↦ (dist (phase coordinate) halfPhase / dist 0 halfPhase).toNNReal,
      continuous_real_toNNReal.comp (((continuous_apply coordinate).dist continuous_const).div_const
        _)⟩

theorem evenPhaseTest_apply_of_coord_zero {coordinate : ℕ} {phase : Phase}
    (hphase : phase coordinate = 0) : evenPhaseTest coordinate phase = 1 := by
  change (dist (phase coordinate) halfPhase / dist 0 halfPhase).toNNReal = 1
  rw [hphase, div_self (dist_ne_zero.mpr halfPhase_ne_zero.symm), Real.toNNReal_one]

theorem evenPhaseTest_apply_of_coord_half {coordinate : ℕ} {phase : Phase}
    (hphase : phase coordinate = halfPhase) : evenPhaseTest coordinate phase = 0 := by
  change (dist (phase coordinate) halfPhase / dist 0 halfPhase).toNNReal = 0
  rw [hphase, dist_self, zero_div, Real.toNNReal_zero]

private noncomputable def expCutoff : ℝ →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun point ↦ (Real.exp (-max point 0)).toNNReal, by fun_prop⟩ 1 (by
      intro left right
      have hbound (point : ℝ) : Real.exp (-max point 0) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))
      change dist ((Real.exp (-max left 0)).toNNReal : ℝ)
        ((Real.exp (-max right 0)).toNNReal : ℝ) ≤ 1
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal _ (Real.exp_pos _).le,
        Real.dist_eq, abs_le]
      constructor <;> linarith [hbound left, hbound right, Real.exp_pos (-max left 0),
        Real.exp_pos (-max right 0)])

private theorem expCutoff_apply (point : ℝ) : (expCutoff point : ℝ) = Real.exp (-max point 0) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

def doublePoint (point : ℝ × Phase) : ℝ × Phase :=
  (2 * point.1, (2 : ℕ) • point.2)

theorem continuous_doublePoint : Continuous doublePoint := by
  unfold doublePoint
  exact (continuous_const.mul continuous_fst).prodMk
    ((continuous_nsmul 2).comp continuous_snd)

private theorem evenPhaseTest_nsmul {coordinate : ℕ} {frequency : Phase}
    (hfrequency : frequency coordinate = halfPhase) (entry : ℕ) :
    (evenPhaseTest coordinate (entry • frequency) : ℝ) = if entry % 2 = 0 then 1 else 0 := by
  have hcoord : (entry • frequency) coordinate = if entry % 2 = 0 then 0 else halfPhase := by
    rw [Pi.smul_apply, hfrequency, nsmul_halfPhase]
  split_ifs at hcoord ⊢
  · rw [evenPhaseTest_apply_of_coord_zero hcoord, NNReal.coe_one]
  · rw [evenPhaseTest_apply_of_coord_half hcoord, NNReal.coe_zero]

private theorem integral_weighted_double_row {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {scale : ℝ} (hscale : 0 < scale)
    (frequency : Phase) {coordinate : ℕ} (hfrequency : frequency coordinate = halfPhase)
    (test : (ℝ × Phase) →ᵇ ℝ) :
    let row := (rankedFiniteMeasure hpartition hscale
      (fun entry ↦ entry • frequency) : Measure Entry)
    (∫ entry, (expCutoff entry.1.1 : ℝ) * test (doublePoint entry.1) ∂row) =
      ∫ entry, (evenPhaseTest coordinate entry.1.2 : ℝ) * test entry.1 ∂row := by
  dsimp only
  rw [integral_rankedFiniteMeasure_fst hpartition hscale (fun entry ↦ entry • frequency)
      (fun point ↦ (expCutoff point.1 : ℝ) * test (doublePoint point)),
    integral_rankedFiniteMeasure_fst hpartition hscale (fun entry ↦ entry • frequency)
      (fun point ↦ (evenPhaseTest coordinate point.2 : ℝ) * test point)]
  simp only [evenPhaseTest_nsmul hfrequency, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [tsum_positive_even (fun entry ↦
    enumerationWeight scale entry * test ((entry : ℝ) / scale, entry • frequency))]
  apply tsum_congr
  intro index
  let entry : ℕ := index + 1
  have hcoord : doublePoint ((entry : ℝ) / scale, entry • frequency) =
      (((2 * entry : ℕ) : ℝ) / scale, (2 * entry) • frequency) := by
    simp only [doublePoint, Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc, mul_nsmul]
    rw [smul_comm]
  change enumerationWeight scale entry *
    ((expCutoff ((entry : ℝ) / scale) : ℝ) * test (doublePoint (_, _))) = _
  rw [hcoord, expCutoff_apply, max_eq_left (div_nonneg (by positivity) hscale.le)]
  simp only [enumerationWeight, ← mul_assoc, div_mul_eq_mul_div, ← Real.exp_add,
    Nat.cast_mul, Nat.cast_ofNat]
  congr 3
  ring

noncomputable def expBaseTest : (ℝ × Phase) →ᵇ ℝ≥0 :=
  expCutoff.compContinuous ⟨Prod.fst, continuous_fst⟩

theorem expBaseTest_coe (point : ℝ × Phase) :
    (expBaseTest point : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-max point.1 0)) := by
  change (expCutoff point.1 : ℝ≥0∞) = _
  rw [← ENNReal.ofReal_coe_nnreal, expCutoff_apply]

private noncomputable def evenBaseTest (coordinate : ℕ) : (ℝ × Phase) →ᵇ ℝ≥0 :=
  (evenPhaseTest coordinate).compContinuous ⟨Prod.snd, continuous_snd⟩

private theorem integral_weighted_map_fst
    (law : FiniteMeasure Entry) (density : (ℝ × Phase) →ᵇ ℝ≥0)
    {test : (ℝ × Phase) → ℝ} (htest : Continuous test) :
    (∫ point, test point ∂(weightedFinite (law.map Prod.fst) density : Measure _)) =
      ∫ entry : Entry, (density entry.1 : ℝ) * test entry.1
        ∂(law : Measure _) := by
  rw [toMeasure_withDensity, integral_withDensity_eq_integral_toReal_smul
    density.measurable_coe_ennreal_comp (Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)]
  simp only [ENNReal.coe_toReal, smul_eq_mul, FiniteMeasure.toMeasure_map]
  exact integral_map measurable_fst.aemeasurable
    ((NNReal.continuous_coe.comp density.continuous).mul htest).aestronglyMeasurable

private theorem map_weighted_double_row {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {scale : ℝ} (hscale : 0 < scale)
    (frequency : Phase) {coordinate : ℕ} (hfrequency : frequency coordinate = halfPhase) :
    let row := (rankedFiniteMeasure hpartition hscale (fun entry ↦ entry • frequency)).map Prod.fst
    (weightedFinite row expBaseTest).map doublePoint = weightedFinite row (evenBaseTest coordinate) := by
  dsimp only
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro test
  rw [FiniteMeasure.toMeasure_map, integral_map continuous_doublePoint.measurable.aemeasurable
    test.continuous.aestronglyMeasurable]
  rw [integral_weighted_map_fst _ expBaseTest (test := fun point ↦ test (doublePoint point))
      (test.continuous.comp continuous_doublePoint),
    integral_weighted_map_fst _ (evenBaseTest coordinate) test.continuous]
  exact integral_weighted_double_row hpartition hscale frequency hfrequency test

private theorem map_weighted_double_limit {model : Model}
    {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (hscale : ∀ index, 0 < model.scale index)
    (hfrequency : ∀ index, model.frequency index (model.ordinaryCoordinate 1) = halfPhase)
    (hweak : Tendsto (fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index)
      (fun value ↦ value • model.frequency index)) atTop (𝓝 model.law.toFiniteMeasure)) :
    let law := model.law.toFiniteMeasure.map Prod.fst
    (weightedFinite law expBaseTest).map doublePoint =
      weightedFinite law (evenBaseTest (model.ordinaryCoordinate 1)) := by
  have hrow := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak continuous_fst
  have hleft := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_withDensity hrow expBaseTest) continuous_doublePoint
  have hright := tendsto_withDensity hrow (evenBaseTest (model.ordinaryCoordinate 1))
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright (.of_forall fun index ↦
    map_weighted_double_row (hpartition index) (hscale index) (model.frequency index)
      (hfrequency index))

theorem frequency_ordinaryCoordinate_one {model : Model}
    (hordinary : ∀ index modulus : ℕ,
      model.frequency index (model.ordinaryCoordinate modulus) =
        ((1 / ((modulus : ℝ) + 1) : ℝ) : AddCircle (1 : ℝ))) (index : ℕ) :
    model.frequency index (model.ordinaryCoordinate 1) = halfPhase := by
  simpa only [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, halfPhase] using
    hordinary index 1

noncomputable def anchorParityTest (coordinate : ℕ) (shift : Phase) :
    (ℝ × Phase) →ᵇ ℝ≥0 :=
  (evenPhaseTest coordinate).compContinuous ⟨fun point ↦ point.2 + shift,
    continuous_snd.add continuous_const⟩

def anchorAffine (phase : Phase) (point : ℝ × Phase) : ℝ × Phase :=
  (2 * point.1, 2 • point.2 - phase)

theorem continuous_anchorAffine (phase : Phase) : Continuous (anchorAffine phase) :=
  (continuous_const.mul continuous_fst).prodMk
    (((continuous_nsmul 2).comp continuous_snd).sub continuous_const)

theorem map_weighted_base_eq_withDensity_anchorParity {model : Model}
    {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (hscale : ∀ index, 0 < model.scale index)
    (hfrequency : ∀ index, model.frequency index (model.ordinaryCoordinate 1) = halfPhase)
    (hmass : model.haar univ = 1)
    (hhaar : ∀ point ∈ model.group, Measure.map (fun value ↦ point + value) model.haar = model.haar)
    (hweak : Tendsto (fun index ↦ rankedFiniteMeasure (hpartition index) (hscale index)
      (fun value ↦ value • model.frequency index)) atTop (𝓝 model.law.toFiniteMeasure))
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar) {phase : Phase} (hphase : phase ∈ model.group) :
    let base := (expMeasure 1).prod model.haar
    Measure.map (anchorAffine phase) (base.withDensity (fun point ↦ (expBaseTest point : ℝ≥0∞))) =
      base.withDensity (fun point ↦ (anchorParityTest (model.ordinaryCoordinate 1) phase point :
        ℝ≥0∞)) := by
  let base := (expMeasure 1).prod model.haar
  let translate := fun point : ℝ × Phase ↦ (point.1, -phase + point.2)
  have ht : Measurable translate := measurable_fst.prodMk <|
    (measurable_const_add _).comp measurable_snd
  have hmap : anchorAffine phase = translate ∘ doublePoint := by
    funext point
    change (2 * point.1, 2 • point.2 - phase) = (2 * point.1, -phase + 2 • point.2)
    rw [sub_eq_add_neg, add_comm ((2 : ℕ) • point.2)]
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have htranslate : Measure.map translate base = base := by
    change Measure.map (Prod.map id (fun value ↦ -phase + value)) base = base
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_add _), Measure.map_id,
      hhaar (-phase) (model.group.neg_mem hphase)]
  have hdouble := congrArg FiniteMeasure.toMeasure
    (map_weighted_double_limit hpartition hscale hfrequency hweak)
  simp only [FiniteMeasure.toMeasure_map, toMeasure_withDensity,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hbase] at hdouble
  dsimp only
  rw [hmap, ← Measure.map_map ht continuous_doublePoint.measurable, hdouble]
  let parity := anchorParityTest (model.ordinaryCoordinate 1) phase
  have heq : (fun point ↦ (evenBaseTest (model.ordinaryCoordinate 1) point : ℝ≥0∞)) =
      (fun point ↦ (parity point : ℝ≥0∞)) ∘ translate := by
    funext point
    change (evenPhaseTest (model.ordinaryCoordinate 1) point.2 : ℝ≥0∞) =
      (evenPhaseTest (model.ordinaryCoordinate 1) (-phase + point.2 + phase) : ℝ≥0∞)
    rw [show -phase + point.2 + phase = point.2 by abel]
  rw [heq, ← Submission.Lib.NormalizedDilation.withDensity_map_eq _ ht parity.measurable_coe_ennreal_comp, htranslate]

theorem quasiMeasurePreserving_anchorAffine {model : Model} {phase : Phase}
    (hmap : Measure.map (anchorAffine phase) (((expMeasure 1).prod model.haar).withDensity
      (fun point ↦ (expBaseTest point : ℝ≥0∞))) =
        ((expMeasure 1).prod model.haar).withDensity
          (fun point ↦ (anchorParityTest (model.ordinaryCoordinate 1) phase point : ℝ≥0∞))) :
    QuasiMeasurePreserving (anchorAffine phase)
      ((expMeasure 1).prod model.haar) ((expMeasure 1).prod model.haar) := by
  let base := (expMeasure 1).prod model.haar
  let weight := fun point ↦ (expBaseTest point : ℝ≥0∞)
  have hweight : base ≪ base.withDensity weight :=
    withDensity_absolutelyContinuous' expBaseTest.measurable_coe_ennreal_comp.aemeasurable
      (.of_forall fun point ↦ by
        change (expBaseTest point : ℝ≥0∞) ≠ 0
        rw [expBaseTest_coe]
        exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hm := (continuous_anchorAffine phase).measurable
  exact ⟨hm.aemeasurable, (hweight.map hm).trans (hmap ▸ withDensity_absolutelyContinuous _ _)⟩

end
end Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
