import Submission.Obl.E197__half_arc_at_two_varying_ranks.ConditionalRanks
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.SectionReflection
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.ProgressionReflection

namespace Submission.Obl.E197__full_phases_linked_at_origin.RankTests

open Filter Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open Submission.Lib.RankedDilation Submission.Obl.E197__half_arc_at_two_varying_ranks
open Submission.Lib.OrdinaryResidueCells
  (isAddHaarMeasure_comap_subgroupCoe measurePreserving_subtype_coe_comap_of_ae_mem)
open scoped Topology ENNReal Pointwise

local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _
-- Adapted from Submission/Erdos197/Analysis/MeasureTheory/Measure/Prod.lean.
private theorem measurePreserving_prod_prod_interchange {First Second Third Fourth : Type*}
    [MeasurableSpace First] [MeasurableSpace Second] [MeasurableSpace Third]
    [MeasurableSpace Fourth]
    (first : Measure First) (second : Measure Second) (third : Measure Third)
    (fourth : Measure Fourth) [SFinite first] [SFinite second] [SFinite third] [SFinite fourth] :
    MeasurePreserving (fun pair : (First × Second) × (Third × Fourth) ↦
      ((pair.1.1, pair.2.1), (pair.1.2, pair.2.2)))
      ((first.prod second).prod (third.prod fourth))
      ((first.prod third).prod (second.prod fourth)) := by
  have hassoc := measurePreserving_prodAssoc first second (third.prod fourth)
  have hunassocRight := (MeasurePreserving.id first).prod
    ((measurePreserving_prodAssoc second third fourth).symm MeasurableEquiv.prodAssoc)
  have hswap := (MeasurePreserving.id first).prod
    ((Measure.measurePreserving_swap (μ := second) (ν := third)).prod
      (MeasurePreserving.id fourth))
  have hassocRight := (MeasurePreserving.id first).prod
    (measurePreserving_prodAssoc third second fourth)
  have hunassoc := (measurePreserving_prodAssoc first third (second.prod fourth)).symm
    MeasurableEquiv.prodAssoc
  exact hunassoc.comp (hassocRight.comp (hswap.comp (hunassocRight.comp hassoc)))

-- Adapted from Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/RealSections.lean.
def HasRealSectionRankRule (model : Model) (colour : Bool) : Prop :=
  ∀ᵐ phase ∂model.haar,
    ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := (pair.1, phase)
      let middle := (pair.2, phase)
      let last := progressionReflection first middle
      0 < first.1 → 0 < middle.1 → 0 < last.1 →
        0 < weight model.law model.haar colour first → 0 < weight model.law model.haar colour middle →
          0 < weight model.law model.haar colour last →
            IsExtremalOrConstant (phaseRank model colour first) (phaseRank model colour middle)
              (phaseRank model colour last)

private theorem ae_no_common_rank_atom {model : Model}
    [IsFiniteMeasure model.haar] (colour : Bool)
    (hatomless : ∀ rank : ℝ, ∀ᵐ point ∂(volume.restrict (Ioi (0 : ℝ))).prod model.haar,
      0 < weight model.law model.haar colour point → phaseRank model colour point ≠ rank) :
    ∀ᵐ pair ∂(volume : Measure ℝ).prod volume, 0 < pair.1 → 0 < pair.2 →
      ∀ᵐ phases ∂model.haar.prod model.haar,
        0 < weight model.law model.haar colour (pair.1, phases.1) →
        0 < weight model.law model.haar colour (pair.2, phases.2) →
        phaseRank model colour (pair.1, phases.1) ≠ phaseRank model colour (pair.2, phases.2) := by
  let real := (volume : Measure ℝ).restrict (Ioi 0)
  let base := real.prod model.haar
  let rank := phaseRank model colour
  let weight := weight model.law model.haar colour
  let distinct : (ℝ × Phase) × (ℝ × Phase) → Prop := fun pair ↦
    0 < weight pair.1 → 0 < weight pair.2 → rank pair.1 ≠ rank pair.2
  have hw := measurable_phaseWeight model colour
  have hr := measurable_phaseRank model colour
  have hbad : MeasurableSet {pair | distinct pair} := by
    have hpos : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
    have hmeas := (((hw.comp measurable_fst) hpos).inter
      (((hw.comp measurable_snd) hpos).inter
        (measurableSet_eq_fun (hr.comp measurable_fst) (hr.comp measurable_snd)))).compl
    convert hmeas using 1
    ext pair
    simp only [distinct, mem_compl_iff, mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq,
      Function.comp_apply, not_and, ne_eq, weight, rank]
  have hdistinct : ∀ᵐ pair ∂base.prod base, distinct pair :=
    (Measure.ae_prod_iff_ae_ae hbad).mpr <| Eventually.of_forall fun point ↦
      (hatomless (rank point)).mono fun _ h _ hy heq ↦ h hy heq.symm
  let shuffle : (ℝ × ℝ) × (Phase × Phase) →
      (ℝ × Phase) × (ℝ × Phase) :=
    fun pair ↦ ((pair.1.1, pair.2.1), (pair.1.2, pair.2.2))
  have hshuffle : MeasurePreserving shuffle ((real.prod real).prod (model.haar.prod model.haar))
      (base.prod base) := measurePreserving_prod_prod_interchange real real model.haar model.haar
  have hreal := Measure.ae_ae_of_ae_prod (hshuffle.quasiMeasurePreserving.ae hdistinct)
  rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)] at hreal
  exact hreal.mono fun _ h hfirst hmiddle ↦ h ⟨hfirst, hmiddle⟩

private theorem measure_rank_tie_eq_zero {model : Model} (colour : Bool)
    {first middle : ℝ}
    (hdistinct : ∀ᵐ phases ∂model.haar.prod model.haar,
      0 < weight model.law model.haar colour (first, phases.1) →
      0 < weight model.law model.haar colour (middle, phases.2) →
      phaseRank model colour (first, phases.1) ≠ phaseRank model colour (middle, phases.2))
    [IsFiniteMeasure model.haar] (value : ℝ) :
    model.haar {phase | (0 < weight model.law model.haar colour (first, phase) ∧
      0 < weight model.law model.haar colour (middle, phase)) ∧
      phaseRank model colour (first, phase) = value ∧
      phaseRank model colour (middle, phase) = value} = 0 := by
  let tie := {phase | (0 < weight model.law model.haar colour (first, phase) ∧
      0 < weight model.law model.haar colour (middle, phase)) ∧
      phaseRank model colour (first, phase) = value ∧
      phaseRank model colour (middle, phase) = value}
  change model.haar tie = 0
  have hzero : (model.haar.prod model.haar) (tie ×ˢ tie) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hdistinct] with phases hphase hmem
    exact hphase hmem.1.1.1 hmem.2.1.2 (hmem.1.2.1.trans hmem.2.2.2.symm)
  rwa [Measure.prod_prod, mul_eq_zero, or_self] at hzero

private theorem ae_real_ae_phase_of_ae {model : Model}
    [IsFiniteMeasure model.haar] {predicate : (ℝ × Phase) × (ℝ × Phase) → Prop}
    (hindependent : let base := (expMeasure 1).prod model.haar
      ∀ᵐ pair ∂base.prod base, predicate pair) :
    ∀ᵐ pair ∂(volume : Measure ℝ).prod volume, 0 < pair.1 → 0 < pair.2 →
      ∀ᵐ phases ∂model.haar.prod model.haar,
        predicate ((pair.1, phases.1), (pair.2, phases.2)) := by
  let real := (volume : Measure ℝ).restrict (Ioi 0)
  have hshuffle := measurePreserving_prod_prod_interchange real real model.haar model.haar
  have hreal := Measure.ae_ae_of_ae_prod (hshuffle.quasiMeasurePreserving.ae
    ((ae_expMeasure_prod_prod_iff model.haar one_pos).mp hindependent))
  rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)] at hreal
  exact hreal.mono fun _ h hfirst hmiddle ↦ h ⟨hfirst, hmiddle⟩

theorem hasRealSectionRankRule_of_rankedLaw {model : Model} (colour : Bool)
    (hclosed : IsClosed (model.group : Set Phase)) (hmass : model.haar univ = 1)
    (hsupport : ∀ᵐ phase ∂model.haar, phase ∈ model.group)
    (hhaar : ∀ phase ∈ model.group,
      Measure.map (fun value ↦ phase + value) model.haar = model.haar)
    (hbase : Measure.map Prod.fst (model.law : Measure (Entry)) =
      (ProbabilityTheory.expMeasure 1).prod model.haar)
    (hatomless : ∀ rank : ℝ,
      rankMarginal (model.law : Measure (Entry)) colour {rank} = 0)
    (hpointMass : ∀ᵐ point ∂(ProbabilityTheory.expMeasure 1).prod model.haar,
      0 < weight model.law model.haar colour point →
        (layerRanks model.law colour).condKernel point =
          Measure.dirac (phaseRank model colour point))
    (hindependent :
      let base := (ProbabilityTheory.expMeasure 1).prod model.haar
      ∀ᵐ pair ∂base.prod base,
        let last := progressionReflection pair.1 pair.2
        0 < last.1 → 0 < weight model.law model.haar colour pair.1 →
          0 < weight model.law model.haar colour pair.2 → 0 < weight model.law model.haar colour last →
            phaseRank model colour pair.2 ∉ Set.uIoo (phaseRank model colour pair.1)
              (phaseRank model colour last)) : HasRealSectionRankRule model colour := by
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
  have hpres : MeasurePreserving ((↑) : model.group → Phase) subgroupHaar model.haar :=
    measurePreserving_subtype_coe_comap_of_ae_mem hclosed.measurableSet hsupport
  let realPair : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let rank := phaseRank model colour
  let weight := weight model.law model.haar colour
  let rule : ℝ × ℝ → Phase → Prop := fun pair phase ↦
    0 < pair.1 → 0 < pair.2 → 0 < progressionReflection pair.1 pair.2 →
      0 < weight (pair.1, phase) → 0 < weight (pair.2, phase) →
        0 < weight (progressionReflection pair.1 pair.2, phase) →
        IsExtremalOrConstant (rank (pair.1, phase)) (rank (pair.2, phase))
          (rank (progressionReflection pair.1 pair.2, phase))
  have hmeasRule : MeasurableSet {pair : (ℝ × ℝ) × Phase | rule pair.1 pair.2} := by
    have hfirst : Measurable (fun pair : (ℝ × ℝ) × Phase ↦ (pair.1.1, pair.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hmid : Measurable (fun pair : (ℝ × ℝ) × Phase ↦ (pair.1.2, pair.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hlast : Measurable (fun pair : (ℝ × ℝ) × Phase ↦
        (progressionReflection pair.1.1 pair.1.2, pair.2)) := by
      unfold progressionReflection
      fun_prop
    have hw := measurable_phaseWeight model colour
    have hr := measurable_phaseRank model colour
    have hrule := measurableSet_isExtremalOrConstant
      (hr.comp hfirst) (hr.comp hmid) (hr.comp hlast)
    have hpos : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
    exact ((measurable_fst.comp hfirst) hpos).imp
      (((measurable_fst.comp hmid) hpos).imp
       (((measurable_fst.comp hlast) hpos).imp
        (((hw.comp hfirst) hpos).imp (((hw.comp hmid) hpos).imp (((hw.comp hlast) hpos).imp hrule)))))
  have hfirstTie := ae_no_common_rank_atom colour
    (fun rank ↦ (ae_expMeasure_prod_iff model.haar one_pos).mp
      (ae_phaseRank_ne colour hbase rank (hatomless rank) hpointMass))
  have hlastTie := (measurePreserving_prod_progressionReflection (volume : Measure ℝ))
    |>.quasiMeasurePreserving.ae hfirstTie
  have htest := ae_real_ae_phase_of_ae hindependent
  have hsections : ∀ᵐ pair ∂realPair, ∀ᵐ phase ∂model.haar, rule pair phase := by
    filter_upwards [hfirstTie, hlastTie, htest] with pair hfirstPair hlastPair htestPair
    by_cases hf : 0 < pair.1
    · by_cases hm : 0 < pair.2
      · let last := progressionReflection pair.1 pair.2
        by_cases hl : 0 < last
        · let phaseRank (real : ℝ) (phase : model.group) := rank (real, phase)
          let phaseSupport (real : ℝ) : Set model.group := {phase | 0 < weight (real, phase)}
          have hmeasRank (real : ℝ) : Measurable (phaseRank real) :=
            (measurable_phaseRank model colour).comp (measurable_const.prodMk hpres.measurable)
          have hmeasSupport (real : ℝ) : MeasurableSet (phaseSupport real) :=
            ((measurable_phaseWeight model colour).comp
              ((show Measurable (fun _ : model.group ↦ real) from measurable_const).prodMk hpres.measurable))
              (show MeasurableSet (Ioi (0 : ℝ)) from measurableSet_Ioi)
          have htie {left right : ℝ}
              (hdistinct : ∀ᵐ phases ∂model.haar.prod model.haar,
                0 < weight (left, phases.1) → 0 < weight (right, phases.2) →
                rank (left, phases.1) ≠ rank (right, phases.2)) (value : ℝ) :
              subgroupHaar {phase ∈ phaseSupport left ∩ phaseSupport right |
                phaseRank left phase = value ∧ phaseRank right phase = value} = 0 :=
            hpres.preimage_null (measure_rank_tie_eq_zero colour hdistinct value)
          have htestSub := (hpres.prod hpres).quasiMeasurePreserving.ae (htestPair hf hm)
          have hind : ∀ᵐ phases ∂subgroupHaar.prod subgroupHaar,
              let reflected := progressionReflection phases.1 phases.2
              phases.1 ∈ phaseSupport pair.1 → phases.2 ∈ phaseSupport pair.2 →
                reflected ∈ phaseSupport last → phaseRank pair.2 phases.2 ∉
                  uIoo (phaseRank pair.1 phases.1) (phaseRank last reflected) := by
            filter_upwards [htestSub] with phases hphase
            exact hphase hl
          have hdiag := ae_isExtremalOrConstant_of_ae_independent_reflection subgroupHaar
            (hmeasSupport pair.1) (hmeasSupport pair.2) (hmeasSupport last)
            (hmeasRank pair.1) (hmeasRank pair.2) (hmeasRank last)
            (htie (hfirstPair hf hm)) (htie (hlastPair hm hl)) hind
          have hmeasAt : MeasurableSet {phase | rule pair phase} :=
            measurable_prodMk_left (x := pair) hmeasRule
          rw [← hpres.map_eq, ae_map_iff hpres.measurable.aemeasurable hmeasAt]
          filter_upwards [hdiag] with phase hp
          exact fun _ _ _ hwFirst hwMiddle hwLast ↦ hp hwFirst hwMiddle hwLast
        · exact Eventually.of_forall fun _ _ _ h ↦ (hl h).elim
      · exact Eventually.of_forall fun _ _ h ↦ (hm h).elim
    · exact Eventually.of_forall fun _ h ↦ (hf h).elim
  have hswapped := (Measure.ae_ae_comm hmeasRule).mp hsections
  change ∀ᵐ phase ∂model.haar, ∀ᵐ pair ∂realPair, _
  filter_upwards [hswapped] with phase hphase
  filter_upwards [hphase] with pair hp
  have hreflection : progressionReflection (pair.1, phase) (pair.2, phase) =
      (progressionReflection pair.1 pair.2, phase) := by
    apply Prod.ext
    · simp only [progressionReflection, Prod.fst_sub, Prod.fst_add]
    · simp only [progressionReflection, Prod.snd_sub, Prod.snd_add, add_sub_cancel_left]
  dsimp only
  rw [hreflection]
  exact hp

theorem hasRealSectionRankRule_of_isFull {enumeration : Bool → ℕ → ℕ}
    (havoid : ∀ colour, ¬ ∃ i j k, i < j ∧ j < k ∧ enumeration colour i ≠ enumeration colour k ∧
      enumeration colour i + enumeration colour k = enumeration colour j + enumeration colour j)
    {model : Model} (hfull : model.Full enumeration) (colour : Bool) :
    HasRealSectionRankRule model colour := by
  obtain ⟨_, _, hclosed, _, hmass, hsupport, hhaar, _, _, _, hbase, _, _⟩ := hfull.1
  obtain ⟨hpointMass, hindependent⟩ :=
    ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull havoid hfull colour
  exact hasRealSectionRankRule_of_rankedLaw colour hclosed hmass hsupport hhaar hbase
    (fun rank ↦ by
      rw [← map_snd_phaseColourLaw]
      exact map_snd_phaseColourLaw_apply_singleton hfull.1 colour rank)
    hpointMass hindependent

end Submission.Obl.E197__full_phases_linked_at_origin.RankTests
