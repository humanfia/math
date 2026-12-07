-- Adapted from: here:o008
import Submission.Lib.RankedDilation

/-!
# Factorial residue cells

Adapted to the frozen model from the supplied `OrdinaryResidues.lean`,
`OrdinaryResidueDensity.lean`, `Topology/Instances/AddCircle/ZMod.lean`,
`Topology/Algebra/CountableCharacterGroup.lean`, and
`Analysis/MeasureTheory/Measure/{Map,Haar/Unique,PartitionDensity}.lean`.
-/

open Filter Set MeasureTheory
open scoped Topology ENNReal
open Submission.Lib.RankedDilation

namespace Submission.Lib.OrdinaryResidueCells
noncomputable section

section
open ZMod
variable {lower upper modulus : ℕ} [NeZero lower] [NeZero upper] [NeZero modulus]

theorem mem_range_toAddCircle_iff {point : UnitAddCircle} :
    point ∈ (toAddCircle : ZMod modulus →+ UnitAddCircle).range ↔ modulus • point = 0 := by
  constructor
  · rintro ⟨value, rfl⟩
    rw [← map_nsmul, nsmul_eq_mul, natCast_self, zero_mul, map_zero]
  · refine QuotientAddGroup.induction_on point fun lift ↦ ?_
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    rintro ⟨numerator, hnumerator⟩
    refine ⟨(numerator : ZMod modulus), ?_⟩
    rw [toAddCircle_intCast]
    congr 1
    apply (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne modulus))).mpr
    simpa only [zsmul_eq_mul, mul_one, nsmul_eq_mul, mul_comm] using hnumerator

theorem toAddCircle_castHom (hdiv : lower ∣ upper) (value : ZMod upper) :
    toAddCircle (castHom hdiv (ZMod lower) value) = (upper / lower) • toAddCircle value := by
  obtain ⟨lift, rfl⟩ := intCast_surjective value
  rw [map_intCast, toAddCircle_intCast, toAddCircle_intCast, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have hfactor : ((upper / lower : ℕ) : ℝ) * (lower : ℝ) = upper := by
    exact_mod_cast Nat.div_mul_cancel hdiv
  congr 1
  rw [← mul_div_assoc]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne lower))
    (Nat.cast_ne_zero.mpr (NeZero.ne upper))).mpr
  rw [mul_comm ((upper / lower : ℕ) : ℝ) (lift : ℝ), mul_assoc, hfactor]
end

theorem characterValue_add (first last : ℕ →₀ ℤ) (phase : Phase) :
    characterValue (first + last) phase = characterValue first phase + characterValue last phase :=
  Finsupp.sum_add_index' (h := fun index (coefficient : ℤ) ↦ coefficient • phase index)
    (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _)

theorem characterValue_single (coordinate : ℕ) (coefficient : ℤ) (phase : Phase) :
    characterValue (Finsupp.single coordinate coefficient) phase = coefficient • phase coordinate :=
  Finsupp.sum_single_index (h := fun index (weight : ℤ) ↦ weight • phase index) (zero_zsmul _)

theorem measurePreserving_subtype_coe_comap_of_ae_mem {Space : Type*} [MeasurableSpace Space]
    {measure : Measure Space} {support : Set Space} (hmeas : MeasurableSet support)
    (hsupport : ∀ᵐ point ∂measure, point ∈ support) :
    MeasurePreserving ((↑) : support → Space) (measure.comap ((↑) : support → Space)) measure := by
  exact ⟨(MeasurableEmbedding.subtype_coe hmeas).measurable,
    (map_comap_subtype_coe hmeas measure).trans (Measure.restrict_eq_self_of_ae_mem hsupport)⟩
theorem isAddHaarMeasure_comap_subgroupCoe {Group : Type*} [AddGroup Group]
    [TopologicalSpace Group] [IsTopologicalAddGroup Group] [CompactSpace Group]
    [MeasurableSpace Group] [BorelSpace Group] (group : AddSubgroup Group)
    (hclosed : IsClosed (group : Set Group)) (measure : Measure Group)
    [IsProbabilityMeasure measure]
    (hsupport : ∀ᵐ point ∂measure, point ∈ group)
    (hadd : ∀ point ∈ group, Measure.map (fun value ↦ point + value) measure = measure) :
    (measure.comap ((↑) : group → Group)).IsAddHaarMeasure := by
  let subgroupMeasure := measure.comap ((↑) : group → Group)
  have hcoe : MeasurableEmbedding ((↑) : group → Group) :=
    MeasurableEmbedding.subtype_coe hclosed.measurableSet
  have hpres : MeasurePreserving ((↑) : group → Group) subgroupMeasure measure :=
    measurePreserving_subtype_coe_comap_of_ae_mem hclosed.measurableSet hsupport
  have hmass : subgroupMeasure univ = 1 := by
    simpa only [preimage_univ, measure_univ] using
      hpres.measure_preimage MeasurableSet.univ.nullMeasurableSet
  let : IsProbabilityMeasure subgroupMeasure := ⟨hmass⟩
  let : CompactSpace group := isCompact_iff_compactSpace.mp hclosed.isCompact
  let : subgroupMeasure.IsAddLeftInvariant := ⟨fun shift ↦ by
    apply hcoe.map_injective
    rw [Measure.map_map hcoe.measurable (measurable_const_add shift), hpres.map_eq]
    change Measure.map ((fun point : Group ↦ (shift : Group) + point) ∘
      ((↑) : group → Group)) subgroupMeasure = measure
    rw [← Measure.map_map (measurable_const_add (shift : Group)) hcoe.measurable, hpres.map_eq]
    exact hadd shift shift.property⟩
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior subgroupMeasure univ
    isCompact_univ (by simp) (by simp [hmass]) (measure_ne_top _ _)

theorem ae_condExp_indicator_eq_measure_fiber_inter_div {Sample Code : Type*}
    [m : MeasurableSpace Sample] (measure : Measure Sample) [IsFiniteMeasure measure]
    [Countable Code] (label : Sample → Code) (hle : (⊤ : MeasurableSpace Code).comap label ≤ m)
    {support : Set Sample} (hsupport : MeasurableSet support) :
    ∀ᵐ point ∂measure,
      measure[support.indicator (fun _ ↦ (1 : ℝ)) | (⊤ : MeasurableSpace Code).comap label] point =
        (measure ((label ⁻¹' {label point}) ∩ support)).toReal /
          (measure (label ⁻¹' {label point})).toReal := by
  have hnull : ∀ᵐ point ∂measure, ∀ code, measure (label ⁻¹' {code}) = 0 →
      point ∉ label ⁻¹' {code} := by
    refine ae_all_iff.2 fun code ↦ ?_
    by_cases hzero : measure (label ⁻¹' {code}) = 0
    · exact (measure_eq_zero_iff_ae_notMem.1 hzero).mono fun _ hpoint _ ↦ hpoint
    · exact Eventually.of_forall fun _ h ↦ (hzero h).elim
  let partition := (⊤ : MeasurableSpace Code).comap label
  let conditional := measure[support.indicator (fun _ ↦ (1 : ℝ)) | partition]
  have hmeas : Measurable[partition] conditional := stronglyMeasurable_condExp.measurable
  filter_upwards [hnull] with point hpoint
  let cell := label ⁻¹' {label point}
  have hcell : MeasurableSet[partition] cell := ⟨_, MeasurableSpace.measurableSet_top, rfl⟩
  have hconst : EqOn conditional (fun _ ↦ conditional point) cell := by
    obtain ⟨codes, _, hcodes⟩ := MeasurableSpace.measurableSet_comap.1
      (hmeas (measurableSet_singleton (conditional point)))
    have hmem : label point ∈ codes := by
      change point ∈ label ⁻¹' codes
      rw [hcodes]
      exact mem_singleton _
    intro other hother
    have heq : label other = label point := hother
    have hmem' : other ∈ label ⁻¹' codes := by
      change label other ∈ codes
      rwa [heq]
    rw [hcodes] at hmem'
    exact hmem'
  have hne : (measure cell).toReal ≠ 0 := ENNReal.toReal_ne_zero.2
    ⟨fun hz ↦ hpoint (label point) hz (mem_singleton _), measure_ne_top measure cell⟩
  change conditional point = (measure (cell ∩ support)).toReal / (measure cell).toReal
  apply (eq_div_iff hne).2
  calc
    conditional point * (measure cell).toReal = ∫ other in cell, conditional other ∂measure := by
      rw [setIntegral_congr_fun (hle cell hcell) hconst, setIntegral_const, smul_eq_mul,
        measureReal_def, mul_comm]
    _ = (measure (cell ∩ support)).toReal := by
      have hint : Integrable (support.indicator (fun _ ↦ (1 : ℝ))) measure :=
        (integrable_const _).indicator hsupport
      rw [setIntegral_condExp hle hint hcell, setIntegral_indicator hsupport, setIntegral_const,
        smul_eq_mul, mul_one, measureReal_def]

theorem ae_tendsto_measure_fiber_inter_div_of_measurableSet_generateFrom {Sample : Type*}
    [m : MeasurableSpace Sample] (measure : Measure Sample) [IsFiniteMeasure measure]
    {Label : ℕ → Type*} [∀ level, Countable (Label level)]
    (label : ∀ level, Sample → Label level)
    (hmeasurable : ∀ level code, MeasurableSet (label level ⁻¹' {code}))
    (hrefines : ∀ ⦃lower upper⦄, lower ≤ upper → ∀ ⦃first second⦄,
      label upper first = label upper second → label lower first = label lower second)
    {support : Set Sample}
    (hsupport : MeasurableSet[MeasurableSpace.generateFrom
      {cell : Set Sample | ∃ level code, cell = label level ⁻¹' {code}}] support) :
    ∀ᵐ point ∂measure.restrict support,
      Filter.Tendsto (fun level ↦
        (measure ((label level ⁻¹' {label level point}) ∩ support)).toReal /
          (measure (label level ⁻¹' {label level point})).toReal)
        Filter.atTop (nhds (1 : ℝ)) := by
  let filtration : Filtration ℕ m := {
    seq := fun level ↦ (⊤ : MeasurableSpace (Label level)).comap (label level)
    mono' := by
      rintro lower upper hlevel cell ⟨codes, _, rfl⟩
      refine ⟨label upper '' (label lower ⁻¹' codes), MeasurableSpace.measurableSet_top, ?_⟩
      ext point
      constructor
      · rintro ⟨other, hother, hsame⟩
        change label lower point ∈ codes
        rw [← hrefines hlevel hsame]
        exact hother
      · intro hpoint
        exact ⟨point, hpoint, rfl⟩
    le' := fun level ↦ by
      let : MeasurableSpace (Label level) := ⊤
      exact (measurable_to_countable' (hmeasurable level)).comap_le }
  let cells : Set (Set Sample) := {cell | ∃ level code, cell = label level ⁻¹' {code}}
  have hsup : (⨆ level, filtration level) = MeasurableSpace.generateFrom cells := by
    refine le_antisymm (iSup_le fun level ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · let : MeasurableSpace Sample := MeasurableSpace.generateFrom cells
      let : MeasurableSpace (Label level) := ⊤
      have hfiber (code : Label level) :
          MeasurableSet[MeasurableSpace.generateFrom cells] (label level ⁻¹' {code}) :=
        MeasurableSpace.measurableSet_generateFrom ⟨level, code, rfl⟩
      exact (measurable_to_countable' hfiber).comap_le
    · rintro _ ⟨level, code, rfl⟩
      exact le_iSup filtration level _ ⟨{code}, MeasurableSpace.measurableSet_top, rfl⟩
  have hsupportSup : MeasurableSet[⨆ level, filtration level] support := by
    rw [hsup]
    exact hsupport
  have hsupportAmbient : MeasurableSet support := (iSup_le filtration.le) _ hsupportSup
  let indicator := support.indicator (fun _ ↦ (1 : ℝ))
  have hint : Integrable indicator measure := (integrable_const _).indicator hsupportAmbient
  have hmeas : StronglyMeasurable[⨆ level, filtration level] indicator :=
    stronglyMeasurable_const.indicator hsupportSup
  have haverages := ae_all_iff.2 fun level ↦
    ae_condExp_indicator_eq_measure_fiber_inter_div measure (label level) (filtration.le level)
      hsupportAmbient
  filter_upwards [ae_restrict_of_ae (hint.tendsto_ae_condExp hmeas),
    ae_restrict_of_ae haverages, ae_restrict_mem hsupportAmbient] with point hlimit havg hpoint
  rw [show indicator point = 1 from indicator_of_mem hpoint _] at hlimit
  exact hlimit.congr havg

theorem exists_ordinaryResidueProjections
    {model : Model} {enumeration : Bool → ℕ → ℕ}
    (hmodel : model.Realizes enumeration) :
    ∃ residue : ∀ modulus : ℕ, model.group →+ ZMod (modulus + 1),
      (∀ modulus point, ZMod.toAddCircle (residue modulus point) =
        (point : Phase) (model.ordinaryCoordinate modulus)) ∧
      (∀ modulus, Function.Surjective (residue modulus)) ∧
      ∀ lower upper (hdiv : lower + 1 ∣ upper + 1) point,
        ZMod.castHom hdiv (ZMod (lower + 1)) (residue upper point) = residue lower point := by
  obtain ⟨-, -, -, hshift, -, -, -, hlimit, hfrequency, hrates, -, -, -⟩ := hmodel
  have hrow (index modulus : ℕ) : model.frequency index (model.ordinaryCoordinate modulus) =
      ZMod.toAddCircle (1 : ZMod (modulus + 1)) := by
    rw [← Nat.cast_one (R := ZMod (modulus + 1)), ZMod.toAddCircle_natCast]
    simpa only [Nat.cast_add, Nat.cast_one] using hfrequency index modulus
  have hrelation {character : ℕ →₀ ℤ}
      (hzero : ∀ index, characterValue character (model.frequency index) = 0)
      (point : model.group) : characterValue character (point : Phase) = 0 := by
    by_contra hne
    have htop := (hrates character).2 ⟨point, point.property, hne⟩
    exact not_tendsto_const_atTop (0 : ℝ) atTop (by
      simpa only [hzero, norm_zero, mul_zero] using htop)
  let coordinate (modulus : ℕ) : model.group →+ UnitAddCircle :=
    (Pi.evalAddMonoidHom (fun _ ↦ UnitAddCircle) (model.ordinaryCoordinate modulus)).comp
      model.group.subtype
  have hmem (modulus : ℕ) (point : model.group) :
      coordinate modulus point ∈
        (ZMod.toAddCircle : ZMod (modulus + 1) →+ UnitAddCircle).range := by
    apply mem_range_toAddCircle_iff.mpr
    change (modulus + 1) • (point : Phase) (model.ordinaryCoordinate modulus) = 0
    let character := Finsupp.single (model.ordinaryCoordinate modulus) ((modulus + 1 : ℕ) : ℤ)
    have hzero (index : ℕ) : characterValue character (model.frequency index) = 0 := by
      dsimp only [character]
      rw [characterValue_single, natCast_zsmul, hrow, ← map_nsmul, nsmul_one,
        ZMod.natCast_self, map_zero]
    simpa only [character, characterValue_single, natCast_zsmul] using hrelation hzero point
  let residue (modulus : ℕ) : model.group →+ ZMod (modulus + 1) :=
    (AddMonoidHom.ofInjective (ZMod.toAddCircle_injective (modulus + 1))).symm.toAddMonoidHom.comp
      ((coordinate modulus).codRestrict _ (hmem modulus))
  have hresidue (modulus : ℕ) (point : model.group) :
      ZMod.toAddCircle (residue modulus point) =
        (point : Phase) (model.ordinaryCoordinate modulus) :=
    AddMonoidHom.apply_ofInjective_symm (ZMod.toAddCircle_injective (modulus + 1)) _
  refine ⟨residue, hresidue, ?_, ?_⟩
  · intro modulus value
    let shiftPoint : model.group := ⟨model.shift, hshift⟩
    have hshift_value : model.shift (model.ordinaryCoordinate modulus) =
        ZMod.toAddCircle (1 : ZMod (modulus + 1)) :=
      tendsto_nhds_unique (tendsto_pi_nhds.mp hlimit _) <|
        tendsto_const_nhds.congr (fun index ↦ (hrow index modulus).symm)
    have hone : residue modulus shiftPoint = 1 :=
      ZMod.toAddCircle_injective _ ((hresidue modulus shiftPoint).trans hshift_value)
    obtain ⟨lift, rfl⟩ := ZMod.intCast_surjective value
    exact ⟨lift • shiftPoint, by rw [map_zsmul, hone, zsmul_one]⟩
  · intro lower upper hdiv point
    let factor := (upper + 1) / (lower + 1)
    let character := Finsupp.single (model.ordinaryCoordinate upper) (factor : ℤ) +
      Finsupp.single (model.ordinaryCoordinate lower) (-1)
    have hrow_mul (index : ℕ) : factor • model.frequency index (model.ordinaryCoordinate upper) =
        model.frequency index (model.ordinaryCoordinate lower) := by
      dsimp only [factor]
      rw [hrow, hrow, ← toAddCircle_castHom hdiv, map_one]
    have hzero (index : ℕ) : characterValue character (model.frequency index) = 0 := by
      dsimp only [character]
      rw [characterValue_add, characterValue_single, characterValue_single,
        natCast_zsmul, neg_one_zsmul, hrow_mul, add_neg_cancel]
    apply ZMod.toAddCircle_injective (lower + 1)
    rw [toAddCircle_castHom hdiv, hresidue, hresidue]
    apply sub_eq_zero.mp
    simpa only [character, characterValue_add, characterValue_single, natCast_zsmul, neg_one_zsmul,
      sub_eq_add_neg] using hrelation hzero point

theorem exists_factorialOrdinaryResidueFiltration
    {model : Model} {enumeration : Bool → ℕ → ℕ}
    (hmodel : model.Realizes enumeration) :
    ∃ residue : ∀ modulus : ℕ, model.group →+ ZMod (modulus + 1),
      (∀ modulus point, ZMod.toAddCircle (residue modulus point) =
        (point : Phase) (model.ordinaryCoordinate modulus)) ∧
      (∀ modulus, Function.Surjective (residue modulus)) ∧
      (∀ modulus code, MeasurableSet (residue modulus ⁻¹' {code})) ∧
      (∀ ⦃lower upper : ℕ⦄, lower ≤ upper → ∀ ⦃first second : model.group⦄,
        residue (Nat.factorial upper - 1) first = residue (Nat.factorial upper - 1) second →
        residue (Nat.factorial lower - 1) first = residue (Nat.factorial lower - 1) second) ∧
      MeasurableSpace.generateFrom
        {cell : Set model.group | ∃ stage code,
          cell = residue (Nat.factorial stage - 1) ⁻¹' {code}} =
      MeasurableSpace.generateFrom
        {cell : Set model.group | ∃ modulus code, cell = residue modulus ⁻¹' {code}} := by
  obtain ⟨residue, hcoordinate, hsurjective, hcompatible⟩ :=
    exists_ordinaryResidueProjections hmodel
  have hreduce {lower upper : ℕ} (hdiv : lower + 1 ∣ upper + 1) {first second : model.group}
      (heq : residue upper first = residue upper second) :
      residue lower first = residue lower second := by
    rw [← hcompatible lower upper hdiv first, ← hcompatible lower upper hdiv second, heq]
  have hfactorial (stage : ℕ) : Nat.factorial stage - 1 + 1 = Nat.factorial stage :=
    Nat.sub_add_cancel (Nat.factorial_pos stage)
  refine ⟨residue, hcoordinate, hsurjective, ?_, ?_, ?_⟩
  · intro modulus code
    have hcontinuous : Continuous fun point : model.group ↦
        (point : Phase) (model.ordinaryCoordinate modulus) :=
      (continuous_apply _).comp continuous_subtype_val
    have hfibre : residue modulus ⁻¹' {code} =
        (fun point : model.group ↦ (point : Phase) (model.ordinaryCoordinate modulus)) ⁻¹'
          {ZMod.toAddCircle code} := by
      ext point
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hcoordinate modulus point]
      exact (ZMod.toAddCircle_injective (modulus + 1)).eq_iff.symm
    rw [hfibre]
    exact (isClosed_singleton.preimage hcontinuous).measurableSet
  · intro lower upper hle first second heq
    apply hreduce _ heq
    simpa only [hfactorial] using Nat.factorial_dvd_factorial hle
  · refine le_antisymm (MeasurableSpace.generateFrom_mono ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨stage, code, rfl⟩
      exact ⟨Nat.factorial stage - 1, code, rfl⟩
    · rintro _ ⟨modulus, code, rfl⟩
      let stageIndex := Nat.factorial (modulus + 1) - 1
      have hdiv : modulus + 1 ∣ stageIndex + 1 := by
        rw [show stageIndex + 1 = Nat.factorial (modulus + 1) from hfactorial (modulus + 1)]
        exact Nat.dvd_factorial (Nat.zero_lt_succ modulus) le_rfl
      let codes := {refinedCode : ZMod (stageIndex + 1) | ∃ point : model.group,
        residue modulus point = code ∧ residue stageIndex point = refinedCode}
      have hunion : residue modulus ⁻¹' {code} =
          ⋃ refinedCode : codes, residue stageIndex ⁻¹' {refinedCode.val} := by
        ext point
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
        constructor
        · intro hpoint
          exact ⟨⟨residue stageIndex point, point, hpoint, rfl⟩, rfl⟩
        · rintro ⟨⟨refinedCode, other, hother, hcode⟩, hpoint⟩
          exact (hreduce hdiv (hpoint.trans hcode.symm)).trans hother
      rw [hunion]
      exact MeasurableSet.iUnion fun refinedCode ↦
        MeasurableSpace.measurableSet_generateFrom ⟨modulus + 1, refinedCode.val, rfl⟩


theorem comap_ordinaryProjection_eq_generateFrom_residueFibres
    {model : Model}
    {residue : ∀ modulus : ℕ, model.group →+ ZMod (modulus + 1)}
    (hcoordinate : ∀ modulus point, ZMod.toAddCircle (residue modulus point) =
      (point : Phase) (model.ordinaryCoordinate modulus)) :
    MeasurableSpace.comap
      (fun point : model.group ↦ project model.ordinaryCoordinate (point : Phase))
      (inferInstance : MeasurableSpace Phase) =
    MeasurableSpace.generateFrom
      {cell : Set model.group | ∃ modulus code, cell = residue modulus ⁻¹' {code}} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · let : MeasurableSpace model.group := MeasurableSpace.generateFrom
      {cell : Set model.group | ∃ modulus code, cell = residue modulus ⁻¹' {code}}
    refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun modulus ↦ ?_)
    have hcomp : (fun point : model.group ↦
        project model.ordinaryCoordinate (point : Phase) modulus) =
        ZMod.toAddCircle ∘ residue modulus :=
      funext fun point ↦ (hcoordinate modulus point).symm
    rw [hcomp]
    intro value _
    rw [Set.preimage_comp, ← Set.biUnion_preimage_singleton]
    exact MeasurableSet.biUnion (Set.to_countable _) fun code _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨modulus, code, rfl⟩
  · rintro _ ⟨modulus, code, rfl⟩
    refine ⟨(fun phase : Phase ↦ phase modulus) ⁻¹' {ZMod.toAddCircle code}, ?_, ?_⟩
    · exact measurable_pi_apply modulus (measurableSet_singleton _)
    · ext point
      simp only [Set.mem_preimage, Set.mem_singleton_iff, project,
        ← hcoordinate modulus point]
      exact (ZMod.toAddCircle_injective (modulus + 1)).eq_iff

theorem exists_ae_tendsto_ordinaryResidueDensity
    {model : Model} {enumeration : Bool → ℕ → ℕ}
    (hmodel : model.Realizes enumeration)
    (measure : Measure model.group) [IsFiniteMeasure measure]
    {Index : Type*} [Countable Index]
    (bins : Index → Set Phase) (hbins : ∀ index, MeasurableSet (bins index)) :
    ∃ residue : ∀ modulus : ℕ, model.group →+ ZMod (modulus + 1),
      (∀ modulus point, ZMod.toAddCircle (residue modulus point) =
        (point : Phase) (model.ordinaryCoordinate modulus)) ∧
      ∀ᵐ point ∂measure, ∀ index,
        let projection := fun point : model.group ↦
          project model.ordinaryCoordinate (point : Phase)
        projection point ∈ bins index →
          Tendsto (fun stage ↦
            let label := residue (Nat.factorial stage - 1)
            let cell := label ⁻¹' {label point}
            (measure (cell ∩ projection ⁻¹' bins index)).toReal / (measure cell).toReal)
            atTop (nhds (1 : ℝ)) := by
  obtain ⟨residue, hcoordinate, -, hmeasurable, hrefines, hgenerates⟩ :=
    exists_factorialOrdinaryResidueFiltration hmodel
  refine ⟨residue, hcoordinate, ae_all_iff.2 fun index ↦ ?_⟩
  let projection := fun point : model.group ↦
    project model.ordinaryCoordinate (point : Phase)
  let fibres : Set (Set model.group) :=
    {cell | ∃ stage code, cell = residue (Nat.factorial stage - 1) ⁻¹' {code}}
  have hgen : MeasurableSpace.comap projection inferInstance =
      MeasurableSpace.generateFrom fibres :=
    (comap_ordinaryProjection_eq_generateFrom_residueFibres hcoordinate).trans hgenerates.symm
  have hle : MeasurableSpace.generateFrom fibres ≤
      (inferInstance : MeasurableSpace model.group) := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨stage, code, rfl⟩
    exact hmeasurable _ code
  have hbin : MeasurableSet[MeasurableSpace.generateFrom fibres] (projection ⁻¹' bins index) := by
    rw [← hgen]
    exact ⟨bins index, hbins index, rfl⟩
  have hdensity := ae_tendsto_measure_fiber_inter_div_of_measurableSet_generateFrom measure
    (fun stage ↦ residue (Nat.factorial stage - 1))
    (fun stage code ↦ hmeasurable (Nat.factorial stage - 1) code) hrefines hbin
  exact (ae_restrict_iff' (hle _ hbin)).1 hdensity

theorem measurableEmbedding_subtype_val
    {model : Model} {enumeration : Bool → ℕ → ℕ}
    (hmodel : model.Realizes enumeration) :
    MeasurableEmbedding (Subtype.val : model.group → Phase) := by
  obtain ⟨-, -, hclosed, -, -, -, -, -, -, -, -, -, -⟩ := hmodel
  exact MeasurableEmbedding.subtype_coe hclosed.measurableSet

theorem map_subtype_val_comap_haar
    {model : Model} {enumeration : Bool → ℕ → ℕ}
    (hmodel : model.Realizes enumeration) :
    (Measure.comap Subtype.val model.haar : Measure model.group).map Subtype.val =
      model.haar := by
  obtain ⟨-, -, hclosed, -, -, hsupport, -, -, -, -, -, -, -⟩ := hmodel
  exact (measurePreserving_subtype_coe_comap_of_ae_mem hclosed.measurableSet
    hsupport).map_eq

theorem isProbabilityMeasure_comap_haar
    {model : Model} {enumeration : Bool → ℕ → ℕ}
    (hmodel : model.Realizes enumeration) :
    IsProbabilityMeasure (Measure.comap Subtype.val model.haar : Measure model.group) := by
  refine ⟨?_⟩
  have hmap := map_subtype_val_comap_haar hmodel
  obtain ⟨-, -, -, -, hone, -, -, -, -, -, -, -, -⟩ := hmodel
  rw [← preimage_univ (f := (Subtype.val : model.group → Phase)),
    ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, hmap, hone]

theorem map_ordinaryProjection_comap_haar
    {model : Model} {enumeration : Bool → ℕ → ℕ}
    (hmodel : model.Realizes enumeration) :
    (Measure.comap Subtype.val model.haar : Measure model.group).map
      (fun point : model.group ↦ project model.ordinaryCoordinate (point : Phase)) =
    model.haar.map (project model.ordinaryCoordinate) := by
  have hproject : Measurable (project model.ordinaryCoordinate) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  calc
    _ = ((Measure.comap Subtype.val model.haar : Measure model.group).map Subtype.val).map
        (project model.ordinaryCoordinate) :=
      (Measure.map_map hproject measurable_subtype_coe).symm
    _ = _ := by rw [map_subtype_val_comap_haar hmodel]

/-- The fibres of a finite cyclic quotient all have the same Haar mass. -/
theorem measure_residue_fibre {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {M : ℕ} [NeZero M] (r : G →+ ZMod M) (hr : Function.Surjective r)
    (hm : ∀ z, MeasurableSet (r ⁻¹' {z})) (z : ZMod M) :
    μ (r ⁻¹' {z}) = 1/(M:ℝ≥0∞) := by
  classical
  let F (w : ZMod M) := r ⁻¹' {w}
  have heq (w : ZMod M) : μ (F w) = μ (F z) := by
    obtain ⟨g,hg⟩ := hr (z-w)
    have hF : (fun x ↦ g + x) ⁻¹' F z = F w := by
      ext x
      change r (g+x) = z ↔ r x = w
      rw [map_add,hg]
      constructor <;> intro h <;> linear_combination h
    rw [← hF, measure_preimage_add]
  have huniv : ⋃ w, F w = univ := by ext x; simp [F]
  have hmeasure := measure_iUnion (μ := μ) (f := F) (fun u v huv ↦
    Set.disjoint_left.mpr fun x hx hy ↦ huv ((show r x = u from hx).symm.trans hy)) hm
  simp only [huniv, measure_univ, tsum_fintype, heq, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hmeasure
  exact (ENNReal.eq_div_iff (by exact_mod_cast (NeZero.ne M)) (by finiteness)).2 hmeasure.symm

/-- Simultaneously differentiates all countably many phase bins by factorial
congruence cells. The chosen residue maps are measurable, onto and uniform. -/
theorem exists_ordinary_residue_density {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {ι : Type*} [Countable ι] (bins : ι → Set Phase) (hb : ∀ i, MeasurableSet (bins i)) :
    let μ : Measure m.group := m.haar.comap Subtype.val
    let p := fun x : m.group ↦ project m.ordinaryCoordinate (x:Phase)
    ∃ r : ∀ k : ℕ, m.group →+ ZMod (k+1),
      (∀ k x, ZMod.toAddCircle (r k x) = (x:Phase) (m.ordinaryCoordinate k)) ∧
      (∀ k, Function.Surjective (r k)) ∧
      (∀ k z, MeasurableSet (r k ⁻¹' {z})) ∧
      (∀ k z, μ (r k ⁻¹' {z}) = 1/((k+1:ℕ):ℝ≥0∞)) ∧
      ∀ᵐ x ∂μ, ∀ i, p x ∈ bins i →
        Tendsto (fun n : ℕ ↦ let q := r (n.factorial-1)
                         let C := q ⁻¹' {q x}
                         (μ (C ∩ p ⁻¹' bins i)).toReal / (μ C).toReal) atTop (𝓝 1) := by
  let μ : Measure m.group := m.haar.comap Subtype.val
  let : IsProbabilityMeasure μ := isProbabilityMeasure_comap_haar hm
  obtain ⟨r, hc, hs, hmsp, _⟩ := exists_factorialOrdinaryResidueFiltration hm
  obtain ⟨r',hc',hd⟩ := exists_ae_tendsto_ordinaryResidueDensity hm μ bins hb
  have hre : r' = r := by
    funext k
    ext x
    exact ZMod.toAddCircle_injective _ ((hc' k x).trans (hc k x).symm)
  subst r'
  obtain ⟨_,_,hclosed,_,hmass,hsupport,hinv,_⟩ := hm
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  let : CompactSpace m.group := isCompact_iff_compactSpace.mp hclosed.isCompact
  let : SecondCountableTopology (AddCircle (1:ℝ)) := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology m.group := TopologicalSpace.Subtype.secondCountableTopology (m.group : Set Phase)
  let : μ.IsAddHaarMeasure := isAddHaarMeasure_comap_subgroupCoe m.group hclosed m.haar hsupport hinv
  exact ⟨r,hc,hs,hmsp,fun k ↦ measure_residue_fibre μ (r k) (hs k) (hmsp k),hd⟩

end
end Submission.Lib.OrdinaryResidueCells
