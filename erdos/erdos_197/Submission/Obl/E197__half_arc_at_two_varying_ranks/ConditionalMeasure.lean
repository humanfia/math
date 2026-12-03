import Submission.Lib.OrdinaryResidueCells
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Labels
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.ProgressionReflection

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks
open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Set
open Submission.Lib.OrdinaryResidueCells (isAddHaarMeasure_comap_subgroupCoe measurePreserving_subtype_coe_comap_of_ae_mem)
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues (expMeasure_eq_withDensity)
open scoped ENNReal Topology

-- Adapted from the supplied Submission/Erdos197/Analysis/Probability/Distributions/Exponential.lean.
theorem expMeasure_prod_eq_withDensity {Space : Type*} [MeasurableSpace Space]
    (rate : ℝ) (measure : Measure Space) [SFinite measure] :
    (expMeasure rate).prod measure = ((volume.restrict (Ioi (0 : ℝ))).prod measure).withDensity
      (fun point ↦ ENNReal.ofReal (rate * exp (-(rate * point.1)))) := by
  rw [expMeasure_eq_withDensity, prod_withDensity_left (by fun_prop)]

theorem ae_expMeasure_prod_iff {Space : Type*} [MeasurableSpace Space]
    (measure : Measure Space) [SFinite measure] {rate : ℝ} (hrate : 0 < rate)
    {predicate : ℝ × Space → Prop} :
    (∀ᵐ point ∂(expMeasure rate).prod measure, predicate point) ↔
      ∀ᵐ point ∂(volume.restrict (Ioi (0 : ℝ))).prod measure, predicate point := by
  rw [expMeasure_prod_eq_withDensity, ae_withDensity_iff (by fun_prop)]
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun point ↦
    imp_iff_right (ENNReal.ofReal_pos.mpr (mul_pos hrate (exp_pos _))).ne'

theorem ae_expMeasure_prod_prod_iff {Space : Type*} [MeasurableSpace Space]
    (measure : Measure Space) [SFinite measure] {rate : ℝ} (hrate : 0 < rate)
    {predicate : (ℝ × Space) × (ℝ × Space) → Prop} :
    let base := (expMeasure rate).prod measure
    let positive := (volume.restrict (Ioi (0 : ℝ))).prod measure
    (∀ᵐ pair ∂base.prod base, predicate pair) ↔
      ∀ᵐ pair ∂positive.prod positive, predicate pair := by
  dsimp only
  rw [expMeasure_prod_eq_withDensity, prod_withDensity (by fun_prop) (by fun_prop),
    ae_withDensity_iff (by fun_prop)]
  have hpos (value : ℝ) : 0 < ENNReal.ofReal (rate * exp (-(rate * value))) :=
    ENNReal.ofReal_pos.mpr (mul_pos hrate (exp_pos _))
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun pair ↦
    imp_iff_right (mul_ne_zero (hpos pair.1.1).ne' (hpos pair.2.1).ne')

-- Adapted from the supplied Submission/Erdos197/Analysis/MeasureTheory/Measure/Support.lean.
theorem exists_eq_dirac_of_not_two_pos_rat_Ioo (measure : Measure ℝ)
    [IsProbabilityMeasure measure]
    (hintervals : ∀ firstLower firstUpper lastLower lastUpper : ℚ, firstUpper ≤ lastLower →
      ¬ (0 < measure (Ioo (firstLower : ℝ) firstUpper) ∧
        0 < measure (Ioo (lastLower : ℝ) lastUpper))) :
    ∃ value : ℝ, measure = dirac value := by
  have hne : measure ≠ 0 := by
    intro hzero
    have hmass : measure univ = 1 := measure_univ
    simp [hzero] at hmass
  obtain ⟨value, hvalue⟩ := measure.nonempty_support hne
  have hsub : measure.support ⊆ {value} := by
    intro other hother
    by_contra hne
    have hnosplit {lower upper : ℝ} (hlower : lower ∈ measure.support)
        (hupper : upper ∈ measure.support) (hlt : lower < upper) : False := by
      obtain ⟨split, hls, hsu⟩ := exists_rat_btwn hlt
      obtain ⟨left, hleft⟩ := exists_rat_lt lower
      obtain ⟨right, hright⟩ := exists_rat_gt upper
      exact hintervals left split split right le_rfl
        ⟨(mem_support_iff_forall (μ := measure) lower).mp hlower _
          (isOpen_Ioo.mem_nhds ⟨hleft, hls⟩),
        (mem_support_iff_forall (μ := measure) upper).mp hupper _
          (isOpen_Ioo.mem_nhds ⟨hsu, hright⟩)⟩
    rcases lt_or_gt_of_ne (show other ≠ value from hne) with hlt | hgt
    · exact hnosplit hother hvalue hlt
    · exact hnosplit hvalue hother hgt
  have hself := restrict_eq_self_of_ae_mem
    ((show ∀ᵐ point ∂measure, point ∈ measure.support from measure.support_mem_ae).mono
      fun point hpoint ↦ (hsub hpoint : point ∈ ({value} : Set ℝ)))
  have hmass : measure {value} = 1 := by
    have huniv := congrArg (fun measure : Measure ℝ ↦ measure univ) hself
    simpa only [restrict_apply MeasurableSet.univ, univ_inter, measure_univ] using huniv
  exact ⟨value, by rw [← hself, restrict_singleton, hmass, one_smul]⟩

-- Adapted from the supplied Submission/Erdos197/Analysis/MeasureTheory/Measure/Haar/Unique.lean.
theorem measurePreserving_sub_left_of_ae_mem {Phase : Type*} [AddCommGroup Phase]
    [TopologicalSpace Phase] [IsTopologicalAddGroup Phase] [CompactSpace Phase]
    [TopologicalSpace.PseudoMetrizableSpace Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    (group : AddSubgroup Phase) (hclosed : IsClosed (group : Set Phase))
    (haar : Measure Phase) [IsProbabilityMeasure haar] (hsupport : ∀ᵐ phase ∂haar, phase ∈ group)
    (hadd : ∀ phase ∈ group, Measure.map (fun value ↦ phase + value) haar = haar)
    (phase : Phase) (hphase : phase ∈ group) :
    MeasurePreserving (fun value ↦ phase - value) haar haar := by
  let groupMeasure : Measure group := Measure.comap ((↑) : group → Phase) haar
  have hpres : MeasurePreserving ((↑) : group → Phase) groupMeasure haar :=
    measurePreserving_subtype_coe_comap_of_ae_mem hclosed.measurableSet hsupport
  have hmap := hpres.map_eq
  let : CompactSpace group := isCompact_iff_compactSpace.mp hclosed.isCompact
  let : groupMeasure.IsAddHaarMeasure :=
    isAddHaarMeasure_comap_subgroupCoe group hclosed haar hsupport hadd
  let shift : group := ⟨phase, hphase⟩
  have hshift := Measure.measurePreserving_sub_left groupMeasure shift
  refine ⟨measurable_const_sub phase, ?_⟩
  calc
    Measure.map (fun value ↦ phase - value) haar =
        Measure.map (fun value : group ↦ ((shift - value : group) : Phase)) groupMeasure := by
      rw [← hmap, Measure.map_map (measurable_const_sub phase) hpres.measurable]
      rfl
    _ = haar := (hpres.comp hshift).map_eq

-- Adapted from the supplied Submission/Erdos197/Analysis/Fourier/ProgressionReflectionMeasure.lean.
theorem quasiMeasurePreserving_progressionReflection {Phase : Type*} [AddCommGroup Phase]
    [TopologicalSpace Phase] [IsTopologicalAddGroup Phase] [CompactSpace Phase]
    [TopologicalSpace.PseudoMetrizableSpace Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    (group : AddSubgroup Phase) (hclosed : IsClosed (group : Set Phase))
    (haar : Measure Phase) [IsProbabilityMeasure haar] (hsupport : ∀ᵐ phase ∂haar, phase ∈ group)
    (hadd : ∀ phase ∈ group, Measure.map (fun value ↦ phase + value) haar = haar) :
    let base := (volume : Measure ℝ).prod haar
    QuasiMeasurePreserving (fun pair ↦ progressionReflection pair.1 pair.2)
      (base.prod base) base := by
  let base := (volume : Measure ℝ).prod haar
  have hsnd : ∀ᵐ point ∂base, point.2 ∈ group :=
    (quasiMeasurePreserving_snd (μ := volume)).ae hsupport
  apply QuasiMeasurePreserving.prod_of_left
  · unfold progressionReflection
    fun_prop
  · filter_upwards [hsnd] with mid hmid
    have hreal := Measure.measurePreserving_sub_left (volume : Measure ℝ) (mid.1 + mid.1)
    have hphase := measurePreserving_sub_left_of_ae_mem group hclosed haar hsupport hadd
      (mid.2 + mid.2) (group.add_mem hmid hmid)
    exact (hreal.prod hphase).quasiMeasurePreserving

end Submission.Obl.E197__half_arc_at_two_varying_ranks
