import Submission.Lib.RankedDilation

/-! Finite-measure weak convergence for the weighted affine comparison. Adapted from the
supplied Erdos197 MeasureTheory files FiniteMeasure, FiniteMeasureProd, WeakRestriction,
Map and Regular. -/

namespace Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

open Submission.Lib.RankedDilation
open MeasureTheory Set Filter Function ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section

section
open MeasureTheory.FiniteMeasure

variable {Space : Type*} [TopologicalSpace Space] [MeasurableSpace Space]

def weightedFinite (measure : FiniteMeasure Space) (density : Space →ᵇ ℝ≥0) :
    FiniteMeasure Space :=
  ⟨(measure : Measure Space).withDensity (fun point ↦ density point),
    isFiniteMeasure_withDensity (density.lintegral_lt_top_of_nnreal _).ne⟩

theorem toMeasure_withDensity (measure : FiniteMeasure Space) (density : Space →ᵇ ℝ≥0) :
    (weightedFinite measure density : Measure Space) =
      (measure : Measure Space).withDensity (fun point ↦ density point) := by
  rw [weightedFinite, toMeasure_mk]

variable [OpensMeasurableSpace Space]

theorem coe_withDensity_apply (measure : FiniteMeasure Space) {region : Set Space}
    (hregion : MeasurableSet region) (density : Space →ᵇ ℝ≥0) :
    (weightedFinite measure density region : ℝ) =
      ∫ point in region, (density point : ℝ) ∂(measure : Measure Space) := by
  have hdensity : Measurable (fun point ↦ (density point : ℝ)) :=
    NNReal.continuous_coe.measurable.comp density.continuous.measurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)
    hdensity.aestronglyMeasurable]
  simp only [ENNReal.ofReal_coe_nnreal]
  rw [← withDensity_apply _ hregion, ← toMeasure_withDensity measure density,
    ← ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]

theorem tendsto_withDensity {Index : Type*} {rows : Index → FiniteMeasure Space}
    {limit : FiniteMeasure Space} {filter : Filter Index} (hlimit : Tendsto rows filter (𝓝 limit))
    (density : Space →ᵇ ℝ≥0) :
    Tendsto (fun index ↦ weightedFinite (rows index) density) filter
      (𝓝 (weightedFinite limit density)) := by
  apply tendsto_iff_forall_lintegral_tendsto.mpr
  intro probe
  simpa only [toMeasure_withDensity, lintegral_withDensity_eq_lintegral_mul₀
    density.measurable_coe_ennreal_comp.aemeasurable probe.measurable_coe_ennreal_comp.aemeasurable,
    Pi.mul_apply, mul_apply, ENNReal.coe_mul] using
    tendsto_iff_forall_lintegral_tendsto.mp hlimit (density * probe)
end

section
open MeasureTheory.FiniteMeasure

variable {Space Index : Type*} [TopologicalSpace Space] [MeasurableSpace Space]
  [OpensMeasurableSpace Space]
  {rows : Index → FiniteMeasure Space} {limit : FiniteMeasure Space} {filter : Filter Index}
  {region : Set Space}

theorem tendsto_apply_of_null_frontier [HasOuterApproxClosed Space]
    (hlimit : Tendsto rows filter (𝓝 limit))
    (hfrontier : (limit : Measure Space) (frontier region) = 0) :
    Tendsto (fun index ↦ rows index region) filter (𝓝 (limit region)) := by
  classical
  rcases isEmpty_or_nonempty Space with hempty | hnonempty
  · simpa [eq_empty_of_isEmpty region, coeFn_def] using
      (tendsto_const_nhds : Tendsto (fun _ : Index ↦ (0 : ℝ≥0)) filter (𝓝 0))
  · by_cases hzero : limit = 0
    · subst limit
      have hmass := hlimit.mass
      simp only [zero_mass, FunLike.coe_zero, Pi.zero_apply] at hmass ⊢
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmass
        (fun _ ↦ zero_le) (fun _ ↦ apply_le_mass _ _)
    · have hnormalized := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
        (tendsto_normalize_of_tendsto hlimit hzero) (E := region) (by
          rw [← ENNReal.coe_eq_zero, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
            toMeasure_normalize_eq_of_ne_zero _ hzero, smul_apply, hfrontier, smul_zero])
      simpa only [← self_eq_mass_mul_normalize] using hlimit.mass.mul hnormalized

theorem tendsto_setIntegral_of_null_frontier [HasOuterApproxClosed Space]
    (hlimit : Tendsto rows filter (𝓝 limit))
    (hregion : MeasurableSet region) (hfrontier : (limit : Measure Space) (frontier region) = 0)
    (test : Space →ᵇ ℝ) :
    Tendsto (fun index ↦ ∫ point in region, test point ∂(rows index : Measure Space)) filter
      (𝓝 (∫ point in region, test point ∂(limit : Measure Space))) := by
  have hpart (probe : Space →ᵇ ℝ≥0) :
      Tendsto (fun index ↦ ∫ point in region, (probe point : ℝ) ∂(rows index : Measure Space))
        filter (𝓝 (∫ point in region, (probe point : ℝ) ∂(limit : Measure Space))) := by
    simp_rw [← coe_withDensity_apply _ hregion]
    exact (NNReal.continuous_coe.tendsto _).comp
      (tendsto_apply_of_null_frontier (tendsto_withDensity hlimit probe) (by
        rw [toMeasure_withDensity]
        exact withDensity_absolutelyContinuous _ _ hfrontier))
  simp_rw [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub]
  exact (hpart test.nnrealPart).sub (hpart (-test).nnrealPart)
end

section
open MeasureTheory.FiniteMeasure

variable {X Y : Type*} [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]

theorem normalize_prod_of_ne_zero {left : FiniteMeasure X} {right : FiniteMeasure Y}
    (hleft : left ≠ 0) (hright : right ≠ 0) :
    (left.prod right).normalize = left.normalize.prod right.normalize := by
  have hprod : left.prod right ≠ 0 := by
    rw [← mass_ne_zero_iff, mass_prod]
    exact mul_ne_zero ((mass_ne_zero_iff _).2 hleft) ((mass_ne_zero_iff _).2 hright)
  apply Subtype.ext
  rw [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.val_eq_to_measure,
    ProbabilityMeasure.toMeasure_prod, toMeasure_normalize_eq_of_ne_zero _ hprod,
    toMeasure_normalize_eq_of_ne_zero _ hleft, toMeasure_normalize_eq_of_ne_zero _ hright,
    toMeasure_prod, mass_prod, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    mul_inv, mul_comm]
end

theorem finiteMeasure_prod {Index X Y : Type*} [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology X]
    [SecondCountableTopology Y] [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y] {filter : Filter Index}
    {leftSeq : Index → FiniteMeasure X} {rightSeq : Index → FiniteMeasure Y}
    {left : FiniteMeasure X} {right : FiniteMeasure Y}
    (hleft : Tendsto leftSeq filter (𝓝 left)) (hright : Tendsto rightSeq filter (𝓝 right)) :
    Tendsto (fun index ↦ (leftSeq index).prod (rightSeq index)) filter (𝓝 (left.prod right)) := by
  have hmass : Tendsto (fun index ↦ ((leftSeq index).prod (rightSeq index)).mass) filter
      (𝓝 (left.prod right).mass) := by
    simpa only [FiniteMeasure.mass_prod] using hleft.mass.mul hright.mass
  by_cases hleftZero : left = 0
  · rw [hleftZero, FiniteMeasure.zero_prod] at hmass ⊢
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hmass
  by_cases hrightZero : right = 0
  · rw [hrightZero, FiniteMeasure.prod_zero] at hmass ⊢
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hmass
  have hnonzeroLeft : ∀ᶠ index in filter, leftSeq index ≠ 0 := by
    filter_upwards [hleft.mass.eventually
      (lt_mem_nhds (pos_iff_ne_zero.mpr ((left.mass_ne_zero_iff).2 hleftZero)))] with index hi
    exact (FiniteMeasure.mass_ne_zero_iff _).1 hi.ne'
  have hnonzeroRight : ∀ᶠ index in filter, rightSeq index ≠ 0 := by
    filter_upwards [hright.mass.eventually
      (lt_mem_nhds (pos_iff_ne_zero.mpr ((right.mass_ne_zero_iff).2 hrightZero)))] with index hi
    exact (FiniteMeasure.mass_ne_zero_iff _).1 hi.ne'
  apply FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass _ hmass
  rw [normalize_prod_of_ne_zero hleftZero hrightZero]
  refine ((ProbabilityMeasure.continuous_prod.tendsto _).comp
    ((FiniteMeasure.tendsto_normalize_of_tendsto hleft hleftZero).prodMk_nhds
      (FiniteMeasure.tendsto_normalize_of_tendsto hright hrightZero))).congr' ?_
  filter_upwards [hnonzeroLeft, hnonzeroRight] with index hl hr
  exact (normalize_prod_of_ne_zero hl hr).symm

theorem finiteMeasure_map_add {Index Source Target : Type*} [Nonempty Source]
    [MeasurableSpace Source] [MeasurableSpace Target] [TopologicalSpace Source]
    [TopologicalSpace Target] [SecondCountableTopology Source] [SecondCountableTopology Target]
    [PseudoMetrizableSpace Source] [PseudoMetrizableSpace Target] [OpensMeasurableSpace Source]
    [BorelSpace Target] [Add Target] [ContinuousAdd Target] {filter : Filter Index}
    {rows : Index → FiniteMeasure Source} {law : FiniteMeasure Source}
    (hrows : Tendsto rows filter (𝓝 law)) {shift : Index → Target} {target : Target}
    (hshift : Tendsto shift filter (𝓝 target)) {map : Source → Target} (hmap : Continuous map) :
    Tendsto (fun index ↦ (rows index).map (fun point ↦ map point + shift index)) filter
      (𝓝 (law.map fun point ↦ map point + target)) := by
  let : Nonempty Target := ⟨target⟩
  let act : Source × Target → Target := fun pair ↦ map pair.1 + pair.2
  let mass : Target → FiniteMeasure Target := fun point ↦ (diracProba point).toFiniteMeasure
  have hact : Continuous act := (hmap.comp continuous_fst).add continuous_snd
  have hmass : Continuous mass :=
    ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_diracProba
  have hproduct := finiteMeasure_prod hrows ((hmass.tendsto target).comp hshift)
  have hpush := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hproduct hact
  have hmap_prod (measure : FiniteMeasure Source) (point : Target) :
      (measure.prod (mass point)).map act = measure.map (fun value ↦ map value + point) := by
    apply Subtype.ext
    change Measure.map act ((measure : Measure Source).prod (Measure.dirac point)) =
      Measure.map (fun value ↦ map value + point) (measure : Measure Source)
    rw [Measure.prod_dirac, Measure.map_map hact.measurable measurable_prodMk_right]
    rfl
  simpa only [hmap_prod, Function.comp_def] using hpush

theorem le_of_map_le_of_injOn {Space Target : Type*}
    [TopologicalSpace Space] [PolishSpace Space] [MeasurableSpace Space] [BorelSpace Space]
    [TopologicalSpace Target] [T2Space Target] [MeasurableSpace Target] [BorelSpace Target]
    {support : Set Space} (hsupport : MeasurableSet support) {map : Space → Target}
    (hmap : Continuous map) (hinj : InjOn map support) {left right : Measure Space}
    (hleft : ∀ᵐ point ∂left, point ∈ support) (hright : ∀ᵐ point ∂right, point ∈ support)
    (hle : Measure.map map left ≤ Measure.map map right) : left ≤ right := by
  refine Measure.le_iff.mpr fun region hregion ↦ ?_
  let image := map '' (region ∩ support)
  have himage : MeasurableSet image := (hregion.inter hsupport).image_of_continuousOn_injOn
    hmap.continuousOn (hinj.mono inter_subset_right)
  have heq {measure : Measure Space} (hmem : ∀ᵐ point ∂measure, point ∈ support) :
      map ⁻¹' image =ᵐ[measure] region := by
    filter_upwards [hmem] with point hpoint
    refine ⟨?_, fun hp ↦ ⟨point, ⟨hp, hpoint⟩, rfl⟩⟩
    rintro ⟨other, ⟨hother, hotherSupport⟩, heq⟩
    rwa [← hinj hotherSupport hpoint heq]
  have hregionLe := Measure.le_iff.mp hle image himage
  rwa [Measure.map_apply hmap.measurable himage, Measure.map_apply hmap.measurable himage,
    measure_congr (heq hleft), measure_congr (heq hright)] at hregionLe

theorem measure_le_of_integral_le_of_hasCompactSupport {Space : Type*}
    [TopologicalSpace Space] [MetrizableSpace Space] [LocallyCompactSpace Space]
    [SecondCountableTopology Space] [MeasurableSpace Space] [BorelSpace Space]
    {measure base : Measure Space} [IsLocallyFiniteMeasure measure] [IsLocallyFiniteMeasure base]
    (hle : ∀ test : Space → ℝ, Continuous test → HasCompactSupport test →
      (∀ point, 0 ≤ test point) → ∫ point, test point ∂measure ≤ ∫ point, test point ∂base) :
    measure ≤ base := by
  refine Measure.le_iff.2 fun region hregion ↦ ?_
  rw [hregion.measure_eq_iSup_isCompact measure, region.measure_eq_iInf_isOpen base]
  refine iSup_le fun band ↦ iSup_le fun hsubset ↦ iSup_le fun hband ↦
    le_iInf fun cover ↦ le_iInf fun hcover ↦ le_iInf fun hopen ↦ ?_
  obtain ⟨test, hone, hsupp, hsupport, hbdd⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hband hopen (hsubset.trans hcover)
  have hnonneg : ∀ point, 0 ≤ test point := fun point ↦ (hbdd point).1
  calc
    measure band ≤ ENNReal.ofReal (∫ point, test point ∂measure) :=
      (test.continuous.integrable_of_hasCompactSupport hsupp).measure_le_integral
        (Filter.Eventually.of_forall hnonneg) (fun point hp ↦ (hone hp).ge)
    _ ≤ ENNReal.ofReal (∫ point, test point ∂base) :=
      ENNReal.ofReal_le_ofReal (hle test test.continuous hsupp hnonneg)
    _ ≤ base cover := by
      apply integral_le_measure (fun point _ ↦ (hbdd point).2)
      intro point hp
      exact (image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hsupport h))).le

end
end Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
