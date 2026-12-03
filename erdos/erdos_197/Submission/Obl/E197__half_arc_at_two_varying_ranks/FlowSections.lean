import Submission.Obl.E197__half_arc_at_two_varying_ranks.ConditionalRanks
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.SectionReflection

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open Submission.Lib.RankedDilation
open Submission.Lib.OrdinaryResidueCells (isAddHaarMeasure_comap_subgroupCoe measurePreserving_subtype_coe_comap_of_ae_mem)
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues (HasMonotoneThreeTermAP)
private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

-- Adapted from the supplied Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/FlowSections.lean.
private theorem measurableSet_phaseWeight_imp_isExtremalOrConstant {Sample : Type*}
    [MeasurableSpace Sample] (model : Model) (colour : Bool)
    {first middle last : Sample → ℝ × Phase}
    (hfirst : Measurable first) (hmiddle : Measurable middle) (hlast : Measurable last) :
    MeasurableSet {sample | 0 < weight model.law model.haar colour (first sample) →
      0 < weight model.law model.haar colour (middle sample) → 0 < weight model.law model.haar colour (last sample) →
      IsExtremalOrConstant (phaseRank model colour (first sample))
        (phaseRank model colour (middle sample)) (phaseRank model colour (last sample))} := by
  have hweight := measurable_phaseWeight model colour
  have hrank := measurable_phaseRank model colour
  refine (measurableSet_lt measurable_const (hweight.comp hfirst)).imp <|
    (measurableSet_lt measurable_const (hweight.comp hmiddle)).imp <|
    (measurableSet_lt measurable_const (hweight.comp hlast)).imp ?_
  exact measurableSet_isExtremalOrConstant (hrank.comp hfirst) (hrank.comp hmiddle)
    (hrank.comp hlast)

theorem ae_isExtremalOrConstant_on_phase_translates_of_isFull
    {enumeration : Bool → ℕ → ℕ}
    (havoid : ∀ colour, ¬ HasMonotoneThreeTermAP (enumeration colour))
    {model : Model} (hfull : model.Full enumeration) (colour : Bool)
    {firstShift middleShift : Phase} (hfirstShift : firstShift ∈ model.group)
    (hmiddleShift : middleShift ∈ model.group) :
    ∀ᵐ sample ∂(expMeasure 1).prod model.haar,
      let first := (sample.1, sample.2 + firstShift)
      let middle := (sample.1, sample.2 + middleShift)
      let last := (sample.1, sample.2 + progressionReflection firstShift middleShift)
      0 < weight model.law model.haar colour first → 0 < weight model.law model.haar colour middle →
        0 < weight model.law model.haar colour last →
        IsExtremalOrConstant (phaseRank model colour first) (phaseRank model colour middle)
          (phaseRank model colour last) := by
  obtain ⟨_, _, hclosed, _, hmass, hsupport, hhaar, _, _, _, hbase, _, _⟩ := hfull.1
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  let : CompactSpace model.group := isCompact_iff_compactSpace.mp hclosed.isCompact
  let : SecondCountableTopology (AddCircle (1 : ℝ)) := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs
    (SecondCountableTopology ((index : ℕ) → AddCircle (1 : ℝ)))
  let : SecondCountableTopology model.group :=
    TopologicalSpace.Subtype.secondCountableTopology (model.group : Set Phase)
  let subgroupHaar := Measure.comap ((↑) : model.group → Phase) model.haar
  let : subgroupHaar.IsAddHaarMeasure :=
    isAddHaarMeasure_comap_subgroupCoe model.group hclosed model.haar hsupport hhaar
  have hcoe : MeasurePreserving ((↑) : model.group → Phase) subgroupHaar model.haar :=
    measurePreserving_subtype_coe_comap_of_ae_mem hclosed.measurableSet hsupport
  let haar := (volume : Measure ℝ).prod subgroupHaar
  let ambient := (volume : Measure ℝ).prod model.haar
  let embed : ℝ × model.group → ℝ × Phase := Prod.map id ((↑) : model.group → Phase)
  have hembed : MeasurePreserving embed haar ambient := (MeasurePreserving.id volume).prod hcoe
  let translate (shift : Phase) (point : ℝ × Phase) := (point.1, point.2 + shift)
  have hmeasTranslate (shift : Phase) : Measurable (translate shift) :=
    measurable_fst.prodMk (measurable_snd.add_const shift)
  let site (shift : Phase) := translate shift ∘ embed
  have hsite {shift : Phase} (hshift : shift ∈ model.group) :
      MeasurePreserving (site shift) haar ambient := by
    have hphase : MeasurePreserving (fun phase : Phase ↦ phase + shift)
        model.haar model.haar :=
      ⟨measurable_add_const shift, by simpa only [add_comm] using hhaar shift hshift⟩
    exact ((MeasurePreserving.id volume).prod hphase).comp hembed
  let lastShift := progressionReflection firstShift middleShift
  have hreflect (first middle : ℝ × model.group) :
      progressionReflection (site firstShift first) (site middleShift middle) =
        site lastShift (progressionReflection first middle) := by
    apply Prod.ext
    · rfl
    · change ((middle.2 : Phase) + middleShift) + ((middle.2 : Phase) + middleShift) -
        ((first.2 : Phase) + firstShift) =
        ((middle.2 : Phase) + (middle.2 : Phase) - (first.2 : Phase)) +
          (middleShift + middleShift - firstShift)
      abel
  let positive := Ioi (0 : ℝ) ×ˢ (univ : Set Phase)
  have hpositive : MeasurableSet positive := measurableSet_Ioi.prod MeasurableSet.univ
  have hrestrict : (volume.restrict (Ioi (0 : ℝ))).prod model.haar =
      ambient.restrict positive := restrict_prod_eq_prod_univ _
  let weight := weight model.law model.haar colour
  let support (shift : Phase) : Set (ℝ × model.group) :=
    {point | 0 < point.1 ∧ 0 < weight (site shift point)}
  let rank (shift : Phase) := phaseRank model colour ∘ site shift
  have hmeasRank (shift : Phase) : Measurable (rank shift) :=
    (measurable_phaseRank model colour).comp ((hmeasTranslate shift).comp hembed.measurable)
  have hmeasSupport (shift : Phase) : MeasurableSet (support shift) := by
    change MeasurableSet (Prod.fst ⁻¹' Ioi (0:ℝ) ∩ (weight ∘ translate shift ∘ embed) ⁻¹' Ioi (0:ℝ))
    exact (measurable_fst measurableSet_Ioi).inter
      (((measurable_phaseWeight model colour).comp
        ((hmeasTranslate shift).comp hembed.measurable)) measurableSet_Ioi)
  have hlevel {shift : Phase} (hshift : shift ∈ model.group) (value : ℝ) :
      haar {point ∈ support shift | rank shift point = value} = 0 := by
    have hatom := map_snd_phaseColourLaw_apply_singleton hfull.1 colour value
    rw [map_snd_phaseColourLaw] at hatom
    have hne := (ae_expMeasure_prod_iff model.haar one_pos).mp
      (ae_phaseRank_ne colour hbase value hatom
        (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull havoid hfull colour).1)
    rw [hrestrict, ae_restrict_iff' hpositive] at hne
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [(hsite hshift).quasiMeasurePreserving.ae hne] with point hp hmem
    exact hp ⟨hmem.1.1, mem_univ _⟩ hmem.1.2 hmem.2
  have htie {left right : Phase} (hleft : left ∈ model.group) (value : ℝ) :
      haar {point ∈ support left ∩ support right |
        rank left point = value ∧ rank right point = value} = 0 := by
    refine measure_mono_null ?_ (hlevel hleft value)
    intro point hmem
    exact ⟨hmem.1.1, hmem.2.1⟩
  have hind := (ae_expMeasure_prod_prod_iff model.haar one_pos).mp
    (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull havoid hfull colour).2
  rw [hrestrict, Measure.prod_restrict, ae_restrict_iff' (hpositive.prod hpositive)] at hind
  have htest : ∀ᵐ pair ∂haar.prod haar,
      let last := progressionReflection pair.1 pair.2
      pair.1 ∈ support firstShift → pair.2 ∈ support middleShift → last ∈ support lastShift →
        rank middleShift pair.2 ∉ uIoo (rank firstShift pair.1) (rank lastShift last) := by
    filter_upwards [((hsite hfirstShift).prod (hsite hmiddleShift)).quasiMeasurePreserving.ae hind]
      with pair hp
    dsimp only
    intro hfirst hmiddle hlast
    have htranslated := hp ⟨⟨hfirst.1, mem_univ _⟩, ⟨hmiddle.1, mem_univ _⟩⟩
    change 0 < (progressionReflection (site firstShift pair.1) (site middleShift pair.2)).1 →
      0 < weight (site firstShift pair.1) → 0 < weight (site middleShift pair.2) →
      0 < weight (progressionReflection (site firstShift pair.1) (site middleShift pair.2)) →
      rank middleShift pair.2 ∉ uIoo (rank firstShift pair.1)
        (phaseRank model colour
          (progressionReflection (site firstShift pair.1) (site middleShift pair.2))) at htranslated
    rw [hreflect] at htranslated
    exact htranslated hlast.1 hfirst.2 hmiddle.2 hlast.2
  have hsection := ae_isExtremalOrConstant_of_ae_independent_reflection haar
    (hmeasSupport firstShift) (hmeasSupport middleShift) (hmeasSupport lastShift)
    (hmeasRank firstShift) (hmeasRank middleShift) (hmeasRank lastShift)
    (htie hfirstShift) (htie hmiddleShift) htest
  let rule : ℝ × Phase → Prop := fun point ↦
    0 < weight (translate firstShift point) → 0 < weight (translate middleShift point) →
    0 < weight (translate lastShift point) → IsExtremalOrConstant
      (phaseRank model colour (translate firstShift point))
      (phaseRank model colour (translate middleShift point))
      (phaseRank model colour (translate lastShift point))
  have hmeasRule : MeasurableSet {point | rule point} :=
    measurableSet_phaseWeight_imp_isExtremalOrConstant model colour
      (hmeasTranslate firstShift) (hmeasTranslate middleShift) (hmeasTranslate lastShift)
  change ∀ᵐ point ∂(expMeasure 1).prod model.haar, rule point
  apply (ae_expMeasure_prod_iff model.haar one_pos).mpr
  rw [hrestrict, ae_restrict_iff' hpositive, ← hembed.map_eq]
  have hmeasImp : MeasurableSet {point | point ∈ positive → rule point} := hpositive.imp hmeasRule
  apply (ae_map_iff hembed.measurable.aemeasurable hmeasImp).mpr
  filter_upwards [hsection] with point hp hpos hfirst hmiddle hlast
  exact hp ⟨hpos.1, hfirst⟩ ⟨hpos.1, hmiddle⟩ ⟨hpos.1, hlast⟩

theorem ae_isExtremalOrConstant_on_addHom_of_isFull {enumeration : Bool → ℕ → ℕ}
    (havoid : ∀ colour, ¬ HasMonotoneThreeTermAP (enumeration colour))
    {model : Model} (hfull : model.Full enumeration) (colour : Bool)
    (flow : ℝ →+ Phase) (hflow : Measurable flow)
    (himage : ∀ time, flow time ∈ model.group) :
    ∀ᵐ sample ∂(expMeasure 1).prod model.haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := (sample.1, sample.2 + flow pair.1)
      let middle := (sample.1, sample.2 + flow pair.2)
      let last := (sample.1, sample.2 + flow (2 * pair.2 - pair.1))
      0 < weight model.law model.haar colour first → 0 < weight model.law model.haar colour middle →
        0 < weight model.law model.haar colour last →
        IsExtremalOrConstant (phaseRank model colour first) (phaseRank model colour middle)
          (phaseRank model colour last) := by
  let : IsProbabilityMeasure model.haar := ⟨hfull.1.2.2.2.2.1⟩
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let first (point : (ℝ × ℝ) × (ℝ × Phase)) :=
    (point.2.1, point.2.2 + flow point.1.1)
  let middle (point : (ℝ × ℝ) × (ℝ × Phase)) :=
    (point.2.1, point.2.2 + flow point.1.2)
  let last (point : (ℝ × ℝ) × (ℝ × Phase)) :=
    (point.2.1, point.2.2 + flow (2 * point.1.2 - point.1.1))
  have hfirst : Measurable first := by dsimp only [first]; fun_prop
  have hmiddle : Measurable middle := by dsimp only [middle]; fun_prop
  have hlast : Measurable last := by dsimp only [last]; fun_prop
  apply (Measure.ae_ae_comm
    (measurableSet_phaseWeight_imp_isExtremalOrConstant model colour hfirst hmiddle hlast)).mp
  refine Eventually.of_forall fun pair ↦ ?_
  have hreflect : flow (2 * pair.2 - pair.1) =
      progressionReflection (flow pair.1) (flow pair.2) := by
    rw [two_mul, map_sub, map_add, progressionReflection]
  simpa only [first, middle, last, hreflect] using
    ae_isExtremalOrConstant_on_phase_translates_of_isFull havoid hfull colour
      (himage pair.1) (himage pair.2)

theorem ae_isExtremalOrConstant_on_flow_of_isFull {enumeration : Bool → ℕ → ℕ}
    (havoid : ∀ colour, ¬ HasMonotoneThreeTermAP (enumeration colour))
    {model : Model} (hfull : model.Full enumeration) (colour : Bool)
    (flow : ℝ →+ Phase) (hflow : Continuous flow)
    (himage : ∀ time, flow time ∈ model.group) :
    ∀ᵐ sample ∂(ProbabilityTheory.expMeasure 1).prod model.haar,
      ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
        let first := (sample.1, sample.2 + flow pair.1)
        let middle := (sample.1, sample.2 + flow pair.2)
        let last := (sample.1, sample.2 + flow (2 * pair.2 - pair.1))
        0 < weight model.law model.haar colour first → 0 < weight model.law model.haar colour middle →
          0 < weight model.law model.haar colour last →
            IsExtremalOrConstant (phaseRank model colour first) (phaseRank model colour middle)
              (phaseRank model colour last) :=
  ae_isExtremalOrConstant_on_addHom_of_isFull havoid hfull colour flow hflow.measurable himage

end Submission.Obl.E197__half_arc_at_two_varying_ranks
