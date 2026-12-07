module

-- Adapted from the supplied Submission/Erdos197/Analysis/MeasureTheory/Group/RankSupport.lean.

public import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.SectionReflection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Instances.AddCircle.Real
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.IntervalRank
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.DoublingInterval
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.ProgressionReflection
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.RankAtomicity
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.RankDensity
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.VectorSpace
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public section

open Filter MeasureTheory Set
open scoped ENNReal symmDiff Topology

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

@[expose]
noncomputable def halfArc (cut : ℝ) : Set (AddCircle (1 : ℝ)) :=
  ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo cut (cut + 1 / 2)

private theorem ae_ae_flow_add {Phase : Type*} [AddCommGroup Phase] [TopologicalSpace Phase]
    [IsTopologicalAddGroup Phase] [SecondCountableTopology Phase] [MeasurableSpace Phase]
    [BorelSpace Phase] (haar : Measure Phase) [IsProbabilityMeasure haar]
    [haar.IsAddRightInvariant] {path : ℝ → Phase} (hpath : Measurable path)
    {predicate : Phase → Prop} (hpredicate : ∀ᵐ phase ∂haar, predicate phase) :
    ∀ᵐ seed ∂haar, ∀ᵐ time ∂volume, predicate (seed + path time) := by
  obtain ⟨exception, hsubset, hmeas, hnull⟩ := exists_measurable_superset_of_null
    (show haar {phase | ¬ predicate phase} = 0 from hpredicate)
  have hmap : Measurable (fun pair : ℝ × Phase ↦ pair.2 + path pair.1) :=
    measurable_snd.add (hpath.comp measurable_fst)
  have hprod : ∀ᵐ pair ∂(volume : Measure ℝ).prod haar,
      pair.2 + path pair.1 ∉ exception := by
    apply (Measure.ae_prod_iff_ae_ae (hmeas.compl.preimage hmap)).2
    exact Eventually.of_forall fun time ↦
      (measurePreserving_add_right haar (path time)).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.mp hnull)
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)]
    with seed hseed
  exact hseed.mono fun time htime ↦ not_not.mp (fun hbad ↦ htime (hsubset hbad))

theorem ae_eq_const_on_Ioo_of_ae_rank_reflection_on_flow {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [SecondCountableTopology Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [IsProbabilityMeasure haar] [haar.IsAddRightInvariant]
    (flow : ℝ →+ Phase) (hflow : Continuous flow)
    {support tile : Set Phase} {rank : Phase → ℝ} (hrank : Measurable rank)
    (htile : ∀ᵐ phase ∂haar, phase ∈ tile → phase ∈ support)
    (hreflection : ∀ᵐ seed ∂haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := seed + flow pair.1
      let middle := seed + flow pair.2
      let last := seed + flow (2 * pair.2 - pair.1)
      first ∈ support → middle ∈ support → last ∈ support →
        IsExtremalOrConstant (rank first) (rank middle) (rank last)) :
    ∀ᵐ seed ∂haar, ∀ lower upper : ℝ, lower < upper →
      (∀ time ∈ Ioo lower upper, seed + flow time ∈ tile) →
        ∃ value : ℝ, ∀ᵐ time ∂volume.restrict (Ioo lower upper),
          rank (seed + flow time) = value := by
  filter_upwards [hreflection, ae_ae_flow_add haar hflow.measurable htile] with seed hreflect hmem
  intro lower upper hinterval hinside
  have hfirst := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).ae hmem
  have hmiddle := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).ae hmem
  have hreflectionMap := measurePreserving_prod_progressionReflection (volume : Measure ℝ)
  have hlast := hreflectionMap.quasiMeasurePreserving.ae hmiddle
  refine ae_eq_const_of_ae_reflection_rank hinterval
    (hrank.comp (continuous_const.add hflow).measurable) ?_
  filter_upwards [hreflect, hfirst, hmiddle, hlast] with pair hpair hleft hmid hright
  intro hleftInside hmidInside hrightInside
  rw [progressionReflection, ← two_mul] at hright
  exact hpair (hleft (hinside _ hleftInside)) (hmid (hinside _ hmidInside))
    (hright (hinside _ hrightInside))

private theorem ae_eq_const_on_Ioo_of_ae_rank_reflection_on_halfArc {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [SecondCountableTopology Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [IsProbabilityMeasure haar] [haar.IsAddRightInvariant]
    (flow : ℝ →+ Phase) (hflow : Continuous flow)
    {support : Set Phase} {rank : Phase → ℝ} (hrank : Measurable rank)
    (character : Phase →+ AddCircle (1 : ℝ)) (cut : ℝ)
    (hsupport : ∀ᵐ phase ∂haar, phase ∈ support ↔ character phase ∈ halfArc cut)
    (hreflection : ∀ᵐ seed ∂haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := seed + flow pair.1
      let middle := seed + flow pair.2
      let last := seed + flow (2 * pair.2 - pair.1)
      first ∈ support → middle ∈ support → last ∈ support →
        IsExtremalOrConstant (rank first) (rank middle) (rank last)) :
    ∀ᵐ seed ∂haar, ∀ lower upper : ℝ, lower < upper →
      (∀ time ∈ Ioo lower upper, character (seed + flow time) ∈ halfArc cut) →
        ∃ value : ℝ, ∀ᵐ time ∂volume.restrict (Ioo lower upper), rank (seed + flow time) = value :=
  ae_eq_const_on_Ioo_of_ae_rank_reflection_on_flow (tile := character ⁻¹' halfArc cut)
    haar flow hflow hrank (hsupport.mono fun _ hphase ↦ hphase.mpr) hreflection

private theorem ae_ae_rank_reflection_on_flow_of_ae_independent_reflection {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [T2Space Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) {rank : Phase → ℝ} (hrank : Measurable rank)
    (hatom : ∀ value : ℝ, haar {phase | rank phase = value} = 0)
    (hreflection : ∀ᵐ pair ∂haar.prod haar,
      rank pair.2 ∉ uIoo (rank pair.1) (rank (pair.2 + pair.2 - pair.1))) :
    ∀ᵐ seed ∂haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      IsExtremalOrConstant (rank (seed + flow pair.1)) (rank (seed + flow pair.2))
        (rank (seed + flow (2 * pair.2 - pair.1))) := by
  let first (point : (ℝ × ℝ) × Phase) := rank (point.2 + flow point.1.1)
  let middle (point : (ℝ × ℝ) × Phase) := rank (point.2 + flow point.1.2)
  let last (point : (ℝ × ℝ) × Phase) := rank (point.2 + flow (2 * point.1.2 - point.1.1))
  have hfirst : Measurable first := hrank.comp (by fun_prop)
  have hmiddle : Measurable middle := hrank.comp (by fun_prop)
  have hlast : Measurable last := hrank.comp (by fun_prop)
  have hmeas : MeasurableSet {point | IsExtremalOrConstant (first point) (middle point)
      (last point)} :=
    ((measurableSet_eq_fun hfirst hmiddle).inter (measurableSet_eq_fun hmiddle hlast)).union
      (((measurableSet_lt hmiddle hfirst).inter (measurableSet_lt hmiddle hlast)).union
        ((measurableSet_lt hfirst hmiddle).inter (measurableSet_lt hlast hmiddle)))
  suffices hprod : ∀ᵐ point ∂((volume : Measure ℝ).prod volume).prod haar,
      IsExtremalOrConstant (first point) (middle point) (last point) from
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
  apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
  refine Eventually.of_forall fun times ↦ ?_
  have htranslate (time value : ℝ) : haar {seed | rank (seed + flow time) = value} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact (measurePreserving_add_right haar (flow time)).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.mp (hatom value))
  have hindependent : ∀ᵐ pair ∂haar.prod haar,
      middle (times, pair.2) ∉ uIoo (first (times, pair.1))
        (last (times, progressionReflection pair.1 pair.2)) := by
    have hpreserve := (measurePreserving_add_right haar (flow times.1)).prod
      (measurePreserving_add_right haar (flow times.2))
    filter_upwards [hpreserve.quasiMeasurePreserving.ae hreflection] with pair hpair
    have hlastPoint :
        (pair.2 + flow times.2) + (pair.2 + flow times.2) - (pair.1 + flow times.1) =
          progressionReflection pair.1 pair.2 + flow (2 * times.2 - times.1) := by
      rw [two_mul, map_sub, map_add, progressionReflection]
      abel
    simpa only [Prod.map_fst, Prod.map_snd, first, middle, last, hlastPoint] using hpair
  have hdiag := ae_isExtremalOrConstant_of_ae_independent_reflection haar
    (firstSupport := univ) (middleSupport := univ) (lastSupport := univ)
    MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ
    (hfirst.comp (measurable_const.prodMk measurable_id))
    (hmiddle.comp (measurable_const.prodMk measurable_id))
    (hlast.comp (measurable_const.prodMk measurable_id))
    (fun value ↦ measure_mono_null (fun _ hmem ↦ hmem.2.1) (htranslate times.1 value))
    (fun value ↦ measure_mono_null (fun _ hmem ↦ hmem.2.1) (htranslate times.2 value))
    (hindependent.mono fun _ hpair _ _ _ ↦ hpair)
  filter_upwards [hdiag] with seed hseed
  exact hseed (mem_univ _) (mem_univ _) (mem_univ _)

private theorem ae_eq_add_flow_of_ae_rank_const_on_Ioo {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [SecondCountableTopology Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [IsProbabilityMeasure haar] [haar.IsAddRightInvariant]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) {rank : Phase → ℝ} (hrank : Measurable rank)
    (hconst : ∀ᵐ seed ∂haar, ∀ lower upper : ℝ, lower < upper →
      ∃ value : ℝ, ∀ᵐ time ∂volume.restrict (Ioo lower upper), rank (seed + flow time) = value)
    (shift : ℝ) : ∀ᵐ seed ∂haar, rank (seed + flow shift) = rank seed := by
  let window := Ioo (0 : ℝ) 1
  let good := {point : Phase × ℝ |
    rank (point.1 + flow (point.2 + shift)) = rank (point.1 + flow point.2)}
  have hgood : MeasurableSet good := measurableSet_eq_fun (hrank.comp (by fun_prop))
    (hrank.comp (by fun_prop))
  have hprod : ∀ᵐ point ∂haar.prod ((volume : Measure ℝ).restrict window), point ∈ good := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hgood).mpr
    filter_upwards [hconst] with seed hseed
    let radius := |shift| + 2
    have hradius : 0 < radius := by dsimp [radius]; positivity
    obtain ⟨value, hvalue⟩ := hseed (-radius) radius (by linarith)
    have ha := (ae_restrict_iff' measurableSet_Ioo).mp hvalue
    have hb := (measurePreserving_add_right (volume : Measure ℝ) shift).quasiMeasurePreserving.ae ha
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [ha, hb] with time htime hshift hwindow
    change time ∈ Ioo (0 : ℝ) 1 at hwindow
    have habs := abs_nonneg shift
    have htimeIn : time ∈ Ioo (-radius) radius := by
      dsimp [radius]; constructor <;> linarith [hwindow.1, hwindow.2]
    have hshiftIn : time + shift ∈ Ioo (-radius) radius := by
      dsimp [radius]
      constructor <;> linarith [hwindow.1, hwindow.2, le_abs_self shift, neg_abs_le shift]
    exact (hshift hshiftIn).trans (htime htimeIn).symm
  have ha := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
  have : NeBot (ae ((volume : Measure ℝ).restrict window)) :=
    ae_restrict_neBot.mpr (by simp [window, Real.volume_Ioo])
  obtain ⟨time, htime⟩ := ha.exists
  filter_upwards [(measurePreserving_add_right haar (-flow time)).quasiMeasurePreserving.ae htime]
    with seed hseed
  change rank (seed + -flow time + flow (time + shift)) =
    rank (seed + -flow time + flow time) at hseed
  simpa only [map_add, add_assoc, neg_add_cancel_left, neg_add_cancel, add_zero] using hseed

theorem exists_measure_rank_eq_ne_zero_of_ae_independent_reflection {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [T2Space Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {rank : Phase → ℝ} (hrank : Measurable rank)
    (hreflection : ∀ᵐ pair ∂haar.prod haar,
      rank pair.2 ∉ uIoo (rank pair.1) (rank (pair.2 + pair.2 - pair.1))) :
    ∃ value : ℝ, haar {phase | rank phase = value} ≠ 0 := by
  by_contra! hatom
  have hreflect := ae_ae_rank_reflection_on_flow_of_ae_independent_reflection haar flow hflow
    hrank hatom hreflection
  have hinterval := ae_eq_const_on_Ioo_of_ae_rank_reflection_on_flow haar flow hflow
    (support := univ) (tile := univ) hrank (Eventually.of_forall fun _ ↦ id)
    (hreflect.mono fun _ hseed ↦ hseed.mono fun _ hpair _ _ _ ↦ hpair)
  have hconst : ∀ᵐ seed ∂haar, ∀ lower upper : ℝ, lower < upper →
      ∃ value : ℝ, ∀ᵐ time ∂volume.restrict (Ioo lower upper), rank (seed + flow time) = value :=
    hinterval.mono fun _ hseed lower upper hlt ↦ hseed lower upper hlt (fun _ _ ↦ mem_univ _)
  have hflowInvariant := ae_eq_add_flow_of_ae_rank_const_on_Ioo haar flow hflow hrank hconst
  let translate (shift : Phase) : C(Phase, Phase) := ⟨fun seed ↦ seed + shift, by fun_prop⟩
  have htranslate : Continuous translate := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun pair : Phase × Phase ↦ pair.2 + pair.1)
    fun_prop
  have hlevel (cut : ℚ) (shift : Phase) : ∀ᵐ seed ∂haar,
      rank (seed + shift) < (cut : ℝ) ↔ rank seed < (cut : ℝ) := by
    let sublevel := rank ⁻¹' Iio (cut : ℝ)
    have hclosed : IsClosed {shift | (translate shift) ⁻¹' sublevel =ᵐ[haar] sublevel} :=
      isClosed_setOfPred_preimage_ae_eq htranslate (measurePreserving_add_right haar) sublevel
        (hrank measurableSet_Iio).nullMeasurableSet (measure_ne_top _ _)
    have hsub : range flow ⊆ {shift | (translate shift) ⁻¹' sublevel =ᵐ[haar] sublevel} := by
      rintro _ ⟨time, rfl⟩
      filter_upwards [hflowInvariant time] with seed heq
      change (rank (seed + flow time) < (cut : ℝ)) ↔ (rank seed < (cut : ℝ))
      rw [heq]
    have hmem := closure_minimal hsub hclosed (hdense shift)
    change (translate shift) ⁻¹' sublevel =ᵐ[haar] sublevel at hmem
    exact hmem
  have hinvariant (shift : Phase) : ∀ᵐ seed ∂haar, rank (seed + shift) = rank seed := by
    filter_upwards [ae_all_iff.mpr (fun cut : ℚ ↦ hlevel cut shift)] with seed hall
    rcases lt_trichotomy (rank (seed + shift)) (rank seed) with hlt | heq | hgt
    · obtain ⟨cut, hlo, hhi⟩ := exists_rat_btwn hlt
      exact (lt_asymm ((hall cut).mp hlo) hhi).elim
    · exact heq
    · obtain ⟨cut, hlo, hhi⟩ := exists_rat_btwn hgt
      exact (lt_asymm ((hall cut).mpr hlo) hhi).elim
  have hprod : ∀ᵐ pair ∂haar.prod haar, rank (pair.2 + pair.1) = rank pair.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hrank.comp (measurable_snd.add measurable_fst)) (hrank.comp measurable_snd))).mpr
      (Eventually.of_forall hinvariant)
  have hae := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
  obtain ⟨seed, hseed⟩ := hae.exists
  have hfull : ∀ᵐ phase ∂haar, rank phase = rank seed := by
    filter_upwards [(measurePreserving_add_left haar (-seed)).quasiMeasurePreserving.ae hseed]
      with phase hphase
    change rank (seed + (-seed + phase)) = rank seed at hphase
    simpa only [← add_assoc, add_neg_cancel, zero_add] using hphase
  have hfalse : ∀ᵐ _ : Phase ∂haar, False := by
    filter_upwards [hfull, measure_eq_zero_iff_ae_notMem.mp (hatom (rank seed))] with phase heq hne
    exact hne heq
  exact hfalse.exists.choose_spec

theorem ae_measure_pos_Ioi_inter_preimage_add_flow {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {region : Set Phase} (hregion : MeasurableSet region) (hpos : 0 < haar region) :
    ∀ᵐ seed ∂haar, ∀ cut : ℝ, 0 < volume (Ioi cut ∩ (fun time ↦ seed + flow time) ⁻¹' region) := by
  let visit (seed : Phase) (cut : ℝ) := Ioi cut ∩ (fun time ↦ seed + flow time) ⁻¹' region
  let hit := {seed | 0 < volume (visit seed 0)}
  let window := (volume : Measure ℝ).restrict (Ioi 0)
  have hset : MeasurableSet {pair : Phase × ℝ | pair.1 + flow pair.2 ∈ region} :=
    hregion.preimage (by fun_prop)
  have hvisit (seed : Phase) (cut : ℝ) : MeasurableSet (visit seed cut) :=
    measurableSet_Ioi.inter (hregion.preimage (by fun_prop))
  have hwindow (seed : Phase) :
      window ((fun time ↦ seed + flow time) ⁻¹' region) = volume (visit seed 0) := by
    rw [Measure.restrict_apply (hregion.preimage (by fun_prop)), inter_comm]
  have hhit : MeasurableSet hit := by
    have hm := measurable_measure_prodMk_left (ν := window) hset
    have hm' : Measurable (fun seed ↦ volume (visit seed 0)) := by
      convert hm using 1
      exact funext fun seed ↦ (hwindow seed).symm
    exact measurableSet_lt measurable_const hm'
  have hshift (seed : Phase) (shift : ℝ) :
      volume (visit (seed + flow shift) 0) = volume (visit seed shift) := by
    have hpre : (fun time : ℝ ↦ time + shift) ⁻¹' visit seed shift =
        visit (seed + flow shift) 0 := by
      ext time
      change (shift < time + shift ∧ seed + flow (time + shift) ∈ region) ↔
        (0 < time ∧ seed + flow shift + flow time ∈ region)
      have hlt : shift < time + shift ↔ 0 < time := by
        simpa only [zero_add] using
          (add_lt_add_iff_right shift : 0 + shift < time + shift ↔ 0 < time)
      rw [hlt, add_comm time shift, map_add, add_assoc]
    rw [← hpre, (measurePreserving_add_right volume shift).measure_preimage
      (hvisit seed shift).nullMeasurableSet]
  have hright (shift : ℝ) (hshiftPos : 0 ≤ shift) :
      (fun seed ↦ seed + flow shift) ⁻¹' hit =ᵐ[haar] hit := by
    let translate := fun seed ↦ seed + flow shift
    have hpreserve := measurePreserving_add_right haar (flow shift)
    have hsub : translate ⁻¹' hit ⊆ hit := by
      intro seed hseed
      change 0 < volume (visit (seed + flow shift) 0) at hseed
      rw [hshift] at hseed
      exact hseed.trans_le (measure_mono (inter_subset_inter_left _ (Ioi_subset_Ioi hshiftPos)))
    apply ae_eq_of_subset_of_measure_ge hsub ?_
      (hhit.preimage hpreserve.measurable).nullMeasurableSet
      (measure_ne_top _ _)
    exact (hpreserve.measure_preimage hhit.nullMeasurableSet).ge
  have hall (shift : ℝ) : (fun seed ↦ seed + flow shift) ⁻¹' hit =ᵐ[haar] hit := by
    by_cases hnonneg : 0 ≤ shift
    · exact hright shift hnonneg
    · have h := (measurePreserving_add_right haar (flow shift)).quasiMeasurePreserving.ae
        (hright (-shift) (neg_nonneg.mpr (le_of_not_ge hnonneg)))
      filter_upwards [h] with seed hseed
      change ((seed + flow shift) + flow (-shift) ∈ hit) ↔ (seed + flow shift ∈ hit) at hseed
      rw [map_neg, add_neg_cancel_right] at hseed
      exact hseed.symm
  have hd : Dense {shift : Phase | (shift +ᵥ ·) ⁻¹' hit =ᵐ[haar] hit} := by
    refine (show Dense (range flow) from hdense).mono ?_
    rintro _ ⟨shift, rfl⟩
    change (fun seed ↦ flow shift + seed) ⁻¹' hit =ᵐ[haar] hit
    simpa only [add_comm (flow shift)] using hall shift
  have hposHit : 0 < haar hit := by
    by_contra! hzero
    have hnone : ∀ᵐ seed ∂haar, ∀ᵐ time ∂window, seed + flow time ∉ region := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp hzero)]
        with seed hseed
      change ∀ᵐ time ∂window, time ∉ (fun time ↦ seed + flow time) ⁻¹' region
      apply measure_eq_zero_iff_ae_notMem.mp
      rw [hwindow]
      exact nonpos_iff_eq_zero.mp (not_lt.mp hseed)
    have hprod := (Measure.ae_prod_iff_ae_ae hset.compl).mpr hnone
    have htime := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      hprod)
    have hwindowNonzero : window ≠ 0 := by
      intro heq
      have hmass := congrArg (fun measure : Measure ℝ ↦ measure (Ioo 0 1)) heq
      simp [window, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from Ioo_subset_Ioi_self)] at hmass
    let : NeZero window := ⟨hwindowNonzero⟩
    obtain ⟨time, habs⟩ := htime.exists
    change ∀ᵐ seed ∂haar, seed ∉ (fun phase ↦ phase + flow time) ⁻¹' region at habs
    have hnull := measure_eq_zero_iff_ae_notMem.mpr habs
    exact hpos.ne' (((measurePreserving_add_right haar (flow time)).measure_preimage
      hregion.nullMeasurableSet).symm.trans hnull)
  have hfull : ∀ᵐ phase ∂haar, phase ∈ hit :=
    (eventuallyEmptyOrUniv_iff.mp (aeconst_of_dense_setOfPred_preimage_vadd_ae
      hhit.nullMeasurableSet hd)).resolve_right
      (fun hnone ↦ hposHit.ne' (measure_eq_zero_iff_ae_notMem.mpr hnone))
  have hcuts (cut : ℤ) : ∀ᵐ seed ∂haar, 0 < volume (visit seed cut) := by
    filter_upwards [(measurePreserving_add_right haar (flow (cut : ℝ))).quasiMeasurePreserving.ae
      hfull] with seed hseed
    change 0 < volume (visit (seed + flow cut) 0) at hseed
    rwa [hshift] at hseed
  filter_upwards [ae_all_iff.mpr hcuts] with seed hseed cut
  obtain ⟨bound, hbound⟩ := exists_int_gt cut
  exact (hseed bound).trans_le (measure_mono (inter_subset_inter_left _ (Ioi_subset_Ioi hbound.le)))

theorem ae_measure_pos_Iio_inter_preimage_add_flow {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {region : Set Phase} (hregion : MeasurableSet region) (hpos : 0 < haar region) :
    ∀ᵐ seed ∂haar, ∀ cut : ℝ, 0 < volume (Iio cut ∩ (fun time ↦ seed + flow time) ⁻¹' region) := by
  have hreverse : Continuous (-flow : ℝ →+ Phase) := hflow.neg
  have hdenseReverse : DenseRange (-flow : ℝ →+ Phase) := by
    have hrange : range (-flow : ℝ →+ Phase) = range flow := by
      ext phase
      constructor <;> rintro ⟨time, rfl⟩ <;> exact ⟨-time, by simp⟩
    intro phase
    rw [hrange]
    exact hdense phase
  filter_upwards [ae_measure_pos_Ioi_inter_preimage_add_flow haar (-flow) hreverse hdenseReverse
    hregion hpos] with seed hseed cut
  let visit := Iio cut ∩ (fun time ↦ seed + flow time) ⁻¹' region
  have hpre : (fun time : ℝ ↦ -time) ⁻¹' visit =
      Ioi (-cut) ∩ (fun time ↦ seed + (-flow) time) ⁻¹' region := by
    ext time
    change (-time < cut ∧ seed + flow (-time) ∈ region) ↔
      (-cut < time ∧ seed + (-flow) time ∈ region)
    simp only [neg_lt, map_neg, AddMonoidHom.neg_apply]
  change 0 < volume visit
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
    (measurableSet_Iio.inter (hregion.preimage (by fun_prop))).nullMeasurableSet, hpre]
  exact hseed (-cut)

theorem ae_not_bddBelow_and_not_bddAbove_support_restrict_rank_ne_on_flow {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {rank : Phase → ℝ}
    (hrank : Measurable rank)
    (hnoncommon : ¬ ∃ value : ℝ, ∀ᵐ phase ∂haar.restrict support, rank phase = value) :
    ∀ᵐ seed ∂haar, ∀ value : ℝ,
      let competing := ((volume : Measure ℝ).restrict
        {time | seed + flow time ∈ support ∧ rank (seed + flow time) ≠ value}).support
      ¬ BddBelow competing ∧ ¬ BddAbove competing := by
  let law := (haar.restrict support).map rank
  have hmem : ∀ᵐ phase ∂haar.restrict support, rank phase ∈ law.support :=
    (ae_map_iff hrank.aemeasurable Measure.isClosed_support.measurableSet).mp law.support_mem_ae
  have hother (value : ℝ) : ∃ other ∈ law.support, other ≠ value := by
    by_contra! hnone
    exact hnoncommon ⟨value, hmem.mono fun _ hphase ↦ hnone _ hphase⟩
  obtain ⟨value, hvalue, _⟩ := hother 0
  obtain ⟨other, hmemOther, hne⟩ := hother value
  let cut := (value + other) / 2
  have hstraddle : ∃ left right : ℝ, left ∈ law.support ∧ right ∈ law.support ∧
      left < cut ∧ cut < right := by
    rcases hne.lt_or_gt with hlt | hgt
    · exact ⟨other, value, hmemOther, hvalue, by dsimp [cut]; linarith,
        by dsimp [cut]; linarith⟩
    · exact ⟨value, other, hvalue, hmemOther, by dsimp [cut]; linarith,
        by dsimp [cut]; linarith⟩
  obtain ⟨left, right, hleft, hright, hlt, hgt⟩ := hstraddle
  let lower := support ∩ rank ⁻¹' Iio cut
  let upper := support ∩ rank ⁻¹' Ioi cut
  have hlower : MeasurableSet lower := hsupport.inter (hrank measurableSet_Iio)
  have hupper : MeasurableSet upper := hsupport.inter (hrank measurableSet_Ioi)
  have hlowerPos : 0 < haar lower := by
    change 0 < haar (support ∩ rank ⁻¹' Iio cut)
    rw [inter_comm, ← Measure.restrict_apply (hrank measurableSet_Iio),
      ← Measure.map_apply hrank measurableSet_Iio]
    exact (Measure.mem_support_iff_forall left).mp hleft _ (Iio_mem_nhds hlt)
  have hupperPos : 0 < haar upper := by
    change 0 < haar (support ∩ rank ⁻¹' Ioi cut)
    rw [inter_comm, ← Measure.restrict_apply (hrank measurableSet_Ioi),
      ← Measure.map_apply hrank measurableSet_Ioi]
    exact (Measure.mem_support_iff_forall right).mp hright _ (Ioi_mem_nhds hgt)
  filter_upwards [ae_measure_pos_Ioi_inter_preimage_add_flow haar flow hflow hdense
    hlower hlowerPos,
    ae_measure_pos_Iio_inter_preimage_add_flow haar flow hflow hdense hlower hlowerPos,
    ae_measure_pos_Ioi_inter_preimage_add_flow haar flow hflow hdense hupper hupperPos,
    ae_measure_pos_Iio_inter_preimage_add_flow haar flow hflow hdense hupper hupperPos]
    with seed hleftAfter hleftBefore hrightAfter hrightBefore value
  let disagree := {time | seed + flow time ∈ support ∧ rank (seed + flow time) ≠ value}
  let competing := ((volume : Measure ℝ).restrict disagree).support
  change ¬ BddBelow competing ∧ ¬ BddAbove competing
  have hunbounded {region : Set Phase}
      (hsub : (fun time : ℝ ↦ seed + flow time) ⁻¹' region ⊆ disagree)
      (hbefore : ∀ time, 0 < volume (Iio time ∩ (fun time ↦ seed + flow time) ⁻¹' region))
      (hafter : ∀ time, 0 < volume (Ioi time ∩ (fun time ↦ seed + flow time) ⁻¹' region)) :
      ¬ BddBelow competing ∧ ¬ BddAbove competing := by
    rw [not_bddBelow_iff, not_bddAbove_iff]
    constructor <;> intro time
    · have hpos : 0 < (volume.restrict disagree) (Iio time) := by
        rw [Measure.restrict_apply measurableSet_Iio]
        exact (hbefore time).trans_le (measure_mono (inter_subset_inter_right _ hsub))
      obtain ⟨point, hpoint, hcomp⟩ := Measure.nonempty_inter_support_of_pos hpos
      exact ⟨point, hcomp, hpoint⟩
    · have hpos : 0 < (volume.restrict disagree) (Ioi time) := by
        rw [Measure.restrict_apply measurableSet_Ioi]
        exact (hafter time).trans_le (measure_mono (inter_subset_inter_right _ hsub))
      obtain ⟨point, hpoint, hcomp⟩ := Measure.nonempty_inter_support_of_pos hpos
      exact ⟨point, hcomp, hpoint⟩
  by_cases hcut : cut ≤ value
  · apply hunbounded (region := lower) ?_ hleftBefore hleftAfter
    rintro time ⟨hpoint, hlow⟩
    exact ⟨hpoint, (show rank (seed + flow time) < cut from hlow).trans_le hcut |>.ne⟩
  · apply hunbounded (region := upper) ?_ hrightBefore hrightAfter
    rintro time ⟨hpoint, hhigh⟩
    exact ⟨hpoint, ((lt_of_not_ge hcut).trans
      (show cut < rank (seed + flow time) from hhigh)).ne'⟩

private theorem isClosed_setOf_measure_midpoint_inter_eq_zero {recipient source : Set ℝ}
    (hsource : MeasurableSet source) (hfinite : volume ((fun time : ℝ ↦ 2 * time) ⁻¹' source) ≠ ∞) :
    IsClosed {endpoint : ℝ | volume
      (recipient ∩ (fun time : ℝ ↦ 2 * time - endpoint) ⁻¹' source) = 0} := by
  let preimage := (fun time : ℝ ↦ 2 * time) ⁻¹' source
  let shift (endpoint : ℝ) : C(ℝ, ℝ) := ⟨fun time ↦ time + -(endpoint / 2), by fun_prop⟩
  have hshift : Continuous shift := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun pair : ℝ × ℝ ↦ pair.2 + -(pair.1 / 2))
    fun_prop
  have hpreserve (endpoint : ℝ) :
      MeasurePreserving (shift endpoint) (volume : Measure ℝ) volume :=
    measurePreserving_add_right volume (-(endpoint / 2))
  have hpreimage (endpoint : ℝ) :
      (shift endpoint) ⁻¹' preimage = (fun time : ℝ ↦ 2 * time - endpoint) ⁻¹' source := by
    ext time
    change (2 * (time + -(endpoint / 2)) ∈ source) ↔ (2 * time - endpoint ∈ source)
    rw [show 2 * (time + -(endpoint / 2)) = 2 * time - endpoint by ring]
  simp only [← hpreimage]
  rw [← closure_subset_iff_isClosed]
  intro endpoint hclosure
  by_contra hnonzero
  have hlim := tendsto_measure_symmDiff_preimage_nhds_zero (hshift.tendsto endpoint)
    (Eventually.of_forall hpreserve) (hpreserve endpoint)
    (hsource.preimage (measurable_const_mul 2)).nullMeasurableSet hfinite
  have hpositive : 0 < volume (recipient ∩ (shift endpoint) ⁻¹' preimage) :=
    pos_iff_ne_zero.mpr hnonzero
  have hnear := hlim.eventually (Iio_mem_nhds hpositive)
  obtain ⟨other, hzero, hsmall⟩ :=
    ((mem_closure_iff_frequently.mp hclosure).and_eventually hnear).exists
  have hsubset : recipient ∩ (shift endpoint) ⁻¹' preimage ⊆
      (recipient ∩ (shift other) ⁻¹' preimage) ∪
        (((shift other) ⁻¹' preimage) ∆ ((shift endpoint) ⁻¹' preimage)) := by
    intro time htime
    by_cases hmem : time ∈ (shift other) ⁻¹' preimage
    · exact Or.inl ⟨htime.1, hmem⟩
    · exact Or.inr (Or.inr ⟨htime.2, hmem⟩)
  have hle := (measure_mono (μ := (volume : Measure ℝ)) hsubset).trans (measure_union_le _ _)
  change volume (recipient ∩ (shift other) ⁻¹' preimage) = 0 at hzero
  rw [hzero, zero_add] at hle
  exact (not_lt_of_ge hle) hsmall

theorem ae_notMem_support_restrict_rank_ne_of_ae_rank_reflection {support : Set ℝ}
    (hsupport : MeasurableSet support) {rank : ℝ → ℝ} (hrank : Measurable rank) (value : ℝ)
    (hreflect : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      pair.1 ∈ support → pair.2 ∈ support → 2 * pair.2 - pair.1 ∈ support →
        IsExtremalOrConstant (rank pair.1) (rank pair.2) (rank (2 * pair.2 - pair.1))) :
    ∀ᵐ time ∂(volume : Measure ℝ).restrict {point ∈ support | rank point = value},
      time ∉ ((volume : Measure ℝ).restrict {point ∈ support | rank point ≠ value}).support := by
  let level := {point ∈ support | rank point = value}
  let disagree := {point ∈ support | rank point ≠ value}
  let competing := ((volume : Measure ℝ).restrict disagree).support
  have hlevel : MeasurableSet level := hsupport.inter (measurableSet_eq_fun hrank measurable_const)
  have hdisagree : MeasurableSet disagree :=
    hsupport.inter (measurableSet_eq_fun hrank measurable_const).compl
  by_contra hnot
  have hpos : 0 < volume (competing ∩ level) := by
    change ¬ (∀ᵐ time ∂(volume : Measure ℝ).restrict level, time ∉ competing) at hnot
    rw [← measure_eq_zero_iff_ae_notMem,
      Measure.restrict_apply Measure.isClosed_support.measurableSet] at hnot
    exact pos_iff_ne_zero.mpr hnot
  obtain ⟨part, hpart, hcompact, hpartPos⟩ :=
    (Measure.isClosed_support.measurableSet.inter hlevel).exists_lt_isCompact hpos
  let zeroOverlap := {endpoint : ℝ | volume
    (part ∩ (fun middle : ℝ ↦ 2 * middle - endpoint) ⁻¹' part) = 0}
  have hclosed : IsClosed zeroOverlap := by
    refine isClosed_setOf_measure_midpoint_inter_eq_zero hcompact.measurableSet ?_
    rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcompact.measure_lt_top.ne
  have hzero : competing ⊆ zeroOverlap := by
    apply Measure.support_subset_of_isClosed hclosed
    change ∀ᵐ first ∂(volume : Measure ℝ).restrict disagree, first ∈ zeroOverlap
    apply (ae_restrict_iff' hdisagree).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod hreflect] with first hfirst hdiff
    change volume (part ∩ (fun middle : ℝ ↦ 2 * middle - first) ⁻¹' part) = 0
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hfirst] with middle hmiddle
    rintro ⟨hmid, hlast⟩
    have hmidRank := (hpart hmid).2
    have hlastRank := (hpart hlast).2
    have hcmp := hmiddle hdiff.1 hmidRank.1 hlastRank.1
    rw [hmidRank.2, hlastRank.2, IsExtremalOrConstant] at hcmp
    rcases hcmp with heq | hlt | hgt
    · exact hdiff.2 heq.1
    · exact lt_irrefl _ hlt.2
    · exact lt_irrefl _ hgt.2
  have hfour := measure_pos_prod_progressionReflection (volume : Measure ℝ)
    hcompact.measurableSet hpartPos
  apply hfour.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · refine Eventually.of_forall fun first ↦ ?_
    by_cases hfirst : first ∈ part
    · have hnull := measure_eq_zero_iff_ae_notMem.mp (hzero (hpart hfirst).1)
      filter_upwards [hnull] with middle hmiddle
      intro hmem
      apply hmiddle
      refine ⟨hmem.2.1, ?_⟩
      change 2 * middle - first ∈ part
      simpa only [progressionReflection, ← two_mul] using hmem.2.2.1
    · exact Eventually.of_forall fun _ hmem ↦ hfirst hmem.1
  · have hmeas := hcompact.measurableSet
    exact ((hmeas.preimage measurable_fst).inter ((hmeas.preimage measurable_snd).inter
      ((hmeas.preimage (by unfold progressionReflection; fun_prop :
        Measurable fun pair : ℝ × ℝ ↦ progressionReflection pair.1 pair.2)).inter
      (hmeas.preimage (by unfold progressionReflection; fun_prop :
        Measurable fun pair : ℝ × ℝ ↦ progressionReflection pair.2 pair.1))))).compl

theorem measure_midpoint_image_inter_eq_zero_of_rank_ne {support : Set ℝ}
    (hsupport : MeasurableSet support) {rank : ℝ → ℝ} (hrank : Measurable rank)
    {lower upper endpoint value : ℝ} (hendpoint : endpoint ∈ Icc lower upper)
    (hboundary : endpoint ∈ ((volume : Measure ℝ).restrict
      {time ∈ support | rank time ≠ value}).support)
    (hconst : ∀ᵐ time ∂volume.restrict (support ∩ Ioo lower upper), rank time = value)
    (hreflect : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      pair.1 ∈ support → pair.2 ∈ support → 2 * pair.2 - pair.1 ∈ support →
        IsExtremalOrConstant (rank pair.1) (rank pair.2) (rank (2 * pair.2 - pair.1))) :
    volume (support ∩ (fun time : ℝ ↦ 2 * time - endpoint) ⁻¹'
      (support ∩ Ioo lower upper)) = 0 := by
  let source := support ∩ Ioo lower upper
  have hsource : MeasurableSet source := hsupport.inter measurableSet_Ioo
  have hfinite : volume ((fun time : ℝ ↦ 2 * time) ⁻¹' source) ≠ ∞ := by
    rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top <|
      ne_top_of_le_ne_top (by simp : volume (Ioo lower upper) ≠ ∞) (measure_mono inter_subset_right)
  have hconst' := (ae_restrict_iff' hsource).mp hconst
  have hbad : MeasurableSet {time ∈ support | rank time ≠ value} :=
    hsupport.inter (measurableSet_eq_fun hrank measurable_const).compl
  have hnull : volume (source ∩ (fun time : ℝ ↦ 2 * time - endpoint) ⁻¹' source) = 0 := by
    apply Measure.support_subset_of_isClosed
      (isClosed_setOf_measure_midpoint_inter_eq_zero (recipient := source) hsource hfinite) ?_
      hboundary
    apply (ae_restrict_iff' hbad).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod hreflect] with first hfirst hfirstRank
    apply measure_eq_zero_iff_ae_notMem.mpr
    have hmap : QuasiMeasurePreserving (fun time : ℝ ↦ 2 * time - first) volume volume :=
      quasiMeasurePreserving_smul_add (volume : Measure ℝ) (by norm_num : (2 : ℝ) ≠ 0) (-first)
    filter_upwards [hfirst, hconst', hmap.ae hconst'] with middle hmiddle hmidRank hlastRank
    intro hmem
    have heq := hmidRank hmem.1
    have heqLast := hlastRank hmem.2
    have hbadCompare := hmiddle hfirstRank.1 hmem.1.1 hmem.2.1
    rw [heq, heqLast, IsExtremalOrConstant] at hbadCompare
    rcases hbadCompare with hequal | hlt | hgt
    · exact hfirstRank.2 hequal.1
    · exact (lt_irrefl _ hlt.2).elim
    · exact (lt_irrefl _ hgt.2).elim
  refine measure_mono_null ?_ hnull
  intro middle hmem
  have hlast : 2 * middle - endpoint ∈ Ioo lower upper := hmem.2.2
  exact ⟨⟨hmem.1, by constructor <;> linarith [hlast.1, hlast.2, hendpoint.1, hendpoint.2]⟩,
    hmem.2⟩

theorem exists_rank_component_of_exists_lt_gt {support : Set ℝ}
    (hsupport : MeasurableSet support) {rank : ℝ → ℝ} {time value : ℝ}
    (houtside : time ∉
      ((volume : Measure ℝ).restrict {point ∈ support | rank point ≠ value}).support)
    (hbelow : ∃ point < time,
      point ∈ ((volume : Measure ℝ).restrict {point ∈ support | rank point ≠ value}).support)
    (habove : ∃ point > time,
      point ∈ ((volume : Measure ℝ).restrict {point ∈ support | rank point ≠ value}).support) :
    ∃ lower upper : ℝ, time ∈ Ioo lower upper ∧
      lower ∈ ((volume : Measure ℝ).restrict {point ∈ support | rank point ≠ value}).support ∧
      upper ∈ ((volume : Measure ℝ).restrict {point ∈ support | rank point ≠ value}).support ∧
      connectedComponentIn
        (((volume : Measure ℝ).restrict {point ∈ support | rank point ≠ value}).support)ᶜ time =
        Ioo lower upper ∧
      (∀ᵐ point ∂volume.restrict (support ∩ Ioo lower upper), rank point = value) := by
  let disagree := {point ∈ support | rank point ≠ value}
  let competing := ((volume : Measure ℝ).restrict disagree).support
  let below := competing ∩ Iic time
  let above := competing ∩ Ici time
  let lower := sSup below
  let upper := sInf above
  have hbelowNonempty : below.Nonempty := by
    obtain ⟨point, hlt, hmem⟩ := hbelow
    exact ⟨point, hmem, hlt.le⟩
  have haboveNonempty : above.Nonempty := by
    obtain ⟨point, hgt, hmem⟩ := habove
    exact ⟨point, hmem, hgt.le⟩
  have hboundedAbove : BddAbove below := ⟨time, fun _ hmem ↦ hmem.2⟩
  have hboundedBelow : BddBelow above := ⟨time, fun _ hmem ↦ hmem.2⟩
  have hleft : lower ∈ below :=
    (Measure.isClosed_support.inter isClosed_Iic).csSup_mem hbelowNonempty hboundedAbove
  have hright : upper ∈ above :=
    (Measure.isClosed_support.inter isClosed_Ici).csInf_mem haboveNonempty hboundedBelow
  have htime : time ∈ Ioo lower upper := by
    refine ⟨lt_of_le_of_ne hleft.2 ?_, lt_of_le_of_ne hright.2 ?_⟩
    · intro heq
      exact houtside (heq ▸ hleft.1)
    · intro heq
      exact houtside (heq.symm ▸ hright.1)
  have hband : Ioo lower upper ⊆ competingᶜ := by
    intro point hpoint hcompeting
    by_cases hle : point ≤ time
    · exact (not_le_of_gt hpoint.1) (le_csSup hboundedAbove ⟨hcompeting, hle⟩)
    · exact (not_le_of_gt hpoint.2) (csInf_le hboundedBelow ⟨hcompeting, (le_of_not_ge hle)⟩)
  refine ⟨lower, upper, htime, hleft.1, hright.1, ?_, ?_⟩
  · have hsub := connectedComponentIn_subset (competingᶜ) time
    have hpre := (isPreconnected_connectedComponentIn (F := competingᶜ) (x := time)).ordConnected
    refine Subset.antisymm (fun point hpoint ↦ ?_) (isPreconnected_Ioo.subset_connectedComponentIn
      htime hband)
    constructor
    · by_contra! hle
      exact hsub (hpre.out hpoint (mem_connectedComponentIn houtside) ⟨hle, htime.1.le⟩) hleft.1
    · by_contra! hle
      exact hsub (hpre.out (mem_connectedComponentIn houtside) hpoint ⟨htime.2.le, hle⟩) hright.1
  · apply (ae_restrict_iff' (hsupport.inter measurableSet_Ioo)).mpr
    have hnull : volume (Ioo lower upper ∩ disagree) = 0 := by
      rw [← Measure.restrict_apply measurableSet_Ioo]
      exact measure_mono_null hband Measure.measure_compl_support
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with point hpoint hmem
    by_contra hne
    exact hpoint ⟨hmem.2, hmem.1, hne⟩

theorem ae_exists_bounded_rank_component_on_flow_of_pos_measure_rank_eq {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {rank : Phase → ℝ}
    (hrank : Measurable rank)
    (hnoncommon : ¬ ∃ value : ℝ, ∀ᵐ phase ∂haar.restrict support, rank phase = value)
    (hreflection : ∀ᵐ seed ∂haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := seed + flow pair.1
      let middle := seed + flow pair.2
      let last := seed + flow (2 * pair.2 - pair.1)
      first ∈ support → middle ∈ support → last ∈ support →
        IsExtremalOrConstant (rank first) (rank middle) (rank last)) :
    ∀ᵐ seed ∂haar,
      let line := fun time : ℝ ↦ seed + flow time
      let sites := line ⁻¹' support
      let values := rank ∘ line
      ∀ᵐ time ∂volume.restrict sites,
        0 < volume {point ∈ sites | values point = values time} →
        ∃ lower upper : ℝ, time ∈ Ioo lower upper ∧
          connectedComponentIn ((volume.restrict
            {point ∈ sites | values point ≠ values time}).support)ᶜ time = Ioo lower upper ∧
          (∀ᵐ point ∂volume.restrict (sites ∩ Ioo lower upper), values point = values time) ∧
          (∀ endpoint ∈ ({lower, upper} : Set ℝ),
            volume (sites ∩ ((fun point ↦ (endpoint + point) / 2) ''
              (sites ∩ Ioo lower upper))) = 0) := by
  filter_upwards [ae_not_bddBelow_and_not_bddAbove_support_restrict_rank_ne_on_flow haar flow
    hflow hdense hsupport hrank hnoncommon, hreflection] with seed hcomp hreflect
  let line := fun time : ℝ ↦ seed + flow time
  let sites := line ⁻¹' support
  let values := rank ∘ line
  let atoms := {value : ℝ | 0 < volume {point ∈ sites | values point = value}}
  have hsites : MeasurableSet sites := hsupport.preimage (by fun_prop)
  have hvalues : Measurable values := hrank.comp (by fun_prop)
  let : Countable atoms := (countable_setOf_pos_measure_rank_eq hvalues).to_subtype
  have houtside (value : atoms) : ∀ᵐ time ∂(volume : Measure ℝ),
      time ∈ sites → values time = value.1 →
      time ∉ (volume.restrict {point ∈ sites | values point ≠ value.1}).support := by
    have hlevel := ae_notMem_support_restrict_rank_ne_of_ae_rank_reflection hsites hvalues
      value.1 hreflect
    have hmeas := hsites.inter (measurableSet_eq_fun hvalues (measurable_const (a := value.1)))
    filter_upwards [(ae_restrict_iff' hmeas).mp hlevel] with time htime hmem heq
    exact htime ⟨hmem, heq⟩
  apply (ae_restrict_iff' hsites).mpr
  filter_upwards [ae_all_iff.mpr houtside] with time htime hsite hpos
  have htimeOutside := htime ⟨values time, hpos⟩ hsite rfl
  obtain ⟨left, hleft, hlt⟩ := not_bddBelow_iff.mp (hcomp (values time)).1 time
  obtain ⟨right, hright, hgt⟩ := not_bddAbove_iff.mp (hcomp (values time)).2 time
  obtain ⟨lower, upper, hband, hlow, hupp, hcomponent, hconstant⟩ :=
    exists_rank_component_of_exists_lt_gt hsites htimeOutside ⟨left, hlt, hleft⟩
      ⟨right, hgt, hright⟩
  refine ⟨lower, upper, hband, hcomponent, hconstant, ?_⟩
  have havoid {endpoint : ℝ} (hendpoint : endpoint ∈ Icc lower upper)
      (hboundary : endpoint ∈
        (volume.restrict {point ∈ sites | values point ≠ values time}).support) :
      volume (sites ∩ ((fun point ↦ (endpoint + point) / 2) '' (sites ∩ Ioo lower upper))) = 0 := by
    refine measure_mono_null ?_ (measure_midpoint_image_inter_eq_zero_of_rank_ne hsites hvalues
      hendpoint hboundary hconstant hreflect)
    rintro middle ⟨hmem, source, hsource, rfl⟩
    refine ⟨hmem, ?_⟩
    change 2 * ((endpoint + source) / 2) - endpoint ∈ sites ∩ Ioo lower upper
    rwa [show 2 * ((endpoint + source) / 2) - endpoint = source by ring]
  intro endpoint hendpoint
  rcases mem_insert_iff.mp hendpoint with rfl | hupper
  · exact havoid ⟨le_rfl, (hband.1.trans hband.2).le⟩ hlow
  · obtain rfl := mem_singleton_iff.mp hupper
    exact havoid ⟨(hband.1.trans hband.2).le, le_rfl⟩ hupp

theorem measure_midpoint_images_inter_eq_zero_of_le {left right : Set ℝ}
    {first second leftUpper rightLower : ℝ} (hleft : left ⊆ Iic leftUpper)
    (hright : right ⊆ Ici rightLower) (horder : first + leftUpper ≤ second + rightLower) :
    volume (((fun time ↦ (first + time) / 2) '' left) ∩
      ((fun time ↦ (second + time) / 2) '' right)) = 0 := by
  refine measure_mono_null (t := {(first + leftUpper) / 2}) ?_ (measure_singleton _)
  rintro middle ⟨⟨leftTime, hleftTime, hleftEq⟩, rightTime, hrightTime, hrightEq⟩
  have hupper : leftTime ≤ leftUpper := hleft hleftTime
  have hlower : rightLower ≤ rightTime := hright hrightTime
  change middle = (first + leftUpper) / 2
  linarith

private theorem support_restrict_rank_component_subset_competing {support : Set ℝ}
    (hsupport : MeasurableSet support) {rank : ℝ → ℝ} {lower upper value other : ℝ}
    (hconstant : ∀ᵐ point ∂volume.restrict (support ∩ Ioo lower upper), rank point = value)
    (hne : value ≠ other) :
    (volume.restrict (support ∩ Ioo lower upper)).support ⊆
      (volume.restrict {point ∈ support | rank point ≠ other}).support := by
  apply Measure.support_mono (Measure.restrict_mono_ae ?_)
  filter_upwards [(ae_restrict_iff' (hsupport.inter measurableSet_Ioo)).mp hconstant]
    with point hpoint hmem
  exact ⟨hmem.1, (hpoint hmem).trans_ne hne⟩

private theorem disjoint_Ioo_of_endpoints_mem {region : Set ℝ}
    {leftLower leftUpper rightLower rightUpper : ℝ}
    (hleft : Ioo leftLower leftUpper ⊆ regionᶜ)
    (hright : Ioo rightLower rightUpper ⊆ regionᶜ)
    (hleftLower : leftLower ∈ region) (hleftUpper : leftUpper ∈ region)
    (hrightLower : rightLower ∈ region) (hrightUpper : rightUpper ∈ region)
    (hne : (leftLower, leftUpper) ≠ (rightLower, rightUpper)) :
    Disjoint (Ioo leftLower leftUpper) (Ioo rightLower rightUpper) := by
  apply disjoint_left.mpr
  intro point hleftPoint hrightPoint
  have hlower : leftLower = rightLower := by
    rcases lt_trichotomy leftLower rightLower with hlt | heq | hgt
    · exact (hleft ⟨hlt, hrightPoint.1.trans hleftPoint.2⟩ hrightLower).elim
    · exact heq
    · exact (hright ⟨hgt, hleftPoint.1.trans hrightPoint.2⟩ hleftLower).elim
  have hupper : leftUpper = rightUpper := by
    rcases lt_trichotomy leftUpper rightUpper with hlt | heq | hgt
    · exact (hright ⟨hrightPoint.1.trans hleftPoint.2, hlt⟩ hleftUpper).elim
    · exact heq
    · exact (hleft ⟨hleftPoint.1.trans hrightPoint.2, hgt⟩ hrightUpper).elim
  exact hne (Prod.ext hlower hupper)

theorem support_restrict_rank_components_ordered {support : Set ℝ}
    (hsupport : MeasurableSet support) {rank : ℝ → ℝ}
    {leftLower leftUpper rightLower rightUpper leftRank rightRank leftTime rightTime : ℝ}
    (hleftTime : leftTime ∈ Ioo leftLower leftUpper ∩
      (volume.restrict (support ∩ Ioo leftLower leftUpper)).support)
    (hrightTime : rightTime ∈ Ioo rightLower rightUpper ∩
      (volume.restrict (support ∩ Ioo rightLower rightUpper)).support)
    (horder : leftTime < rightTime)
    (hdistinct : (leftLower, leftUpper) ≠ (rightLower, rightUpper) ∨ leftRank ≠ rightRank)
    (hleftAvoid : Ioo leftLower leftUpper ⊆
      (volume.restrict {point ∈ support | rank point ≠ leftRank}).supportᶜ)
    (hrightAvoid : Ioo rightLower rightUpper ⊆
      (volume.restrict {point ∈ support | rank point ≠ rightRank}).supportᶜ)
    (hleftEnds : {leftLower, leftUpper} ⊆
      (volume.restrict {point ∈ support | rank point ≠ leftRank}).support)
    (hrightEnds : {rightLower, rightUpper} ⊆
      (volume.restrict {point ∈ support | rank point ≠ rightRank}).support)
    (hleftRank : ∀ᵐ point ∂volume.restrict (support ∩ Ioo leftLower leftUpper),
      rank point = leftRank)
    (hrightRank : ∀ᵐ point ∂volume.restrict (support ∩ Ioo rightLower rightUpper),
      rank point = rightRank) :
    (volume.restrict (support ∩ Ioo leftLower leftUpper)).support ⊆ Iic rightLower ∧
      (volume.restrict (support ∩ Ioo rightLower rightUpper)).support ⊆ Ici leftUpper := by
  let leftHull := (volume.restrict (support ∩ Ioo leftLower leftUpper)).support
  let rightHull := (volume.restrict (support ∩ Ioo rightLower rightUpper)).support
  have hleftHull : leftHull ⊆ Icc leftLower leftUpper := by
    apply Measure.support_subset_of_isClosed isClosed_Icc
    exact (ae_restrict_iff' (hsupport.inter measurableSet_Ioo)).mpr
      (Eventually.of_forall fun _ hpoint ↦ Ioo_subset_Icc_self hpoint.2)
  have hrightHull : rightHull ⊆ Icc rightLower rightUpper := by
    apply Measure.support_subset_of_isClosed isClosed_Icc
    exact (ae_restrict_iff' (hsupport.inter measurableSet_Ioo)).mpr
      (Eventually.of_forall fun _ hpoint ↦ Ioo_subset_Icc_self hpoint.2)
  by_cases hsame : leftRank = rightRank
  · subst rightRank
    have hdisjoint := disjoint_Ioo_of_endpoints_mem hleftAvoid hrightAvoid
      (hleftEnds (by simp)) (hleftEnds (by simp)) (hrightEnds (by simp)) (hrightEnds (by simp))
      (hdistinct.resolve_right (not_not_intro rfl))
    have hle : leftUpper ≤ rightLower := by
      by_contra! hlt
      let lower := max leftLower rightLower
      let upper := min leftUpper rightUpper
      have hgap : lower < upper := max_lt (lt_min (hleftTime.1.1.trans hleftTime.1.2)
        (hleftTime.1.1.trans (horder.trans hrightTime.1.2)))
        (lt_min hlt (hrightTime.1.1.trans hrightTime.1.2))
      obtain ⟨point, hlower, hupper⟩ := exists_between hgap
      exact disjoint_left.mp hdisjoint
        ⟨lt_of_le_of_lt (le_max_left _ _) hlower, hupper.trans_le (min_le_left _ _)⟩
        ⟨lt_of_le_of_lt (le_max_right _ _) hlower, hupper.trans_le (min_le_right _ _)⟩
    exact ⟨fun _ hmem ↦ (hleftHull hmem).2.trans hle,
      fun _ hmem ↦ hle.trans (hrightHull hmem).1⟩
  have hleftCross : leftHull ⊆ (Ioo rightLower rightUpper)ᶜ := by
    exact fun _ hmem hinside ↦ hrightAvoid hinside
      (support_restrict_rank_component_subset_competing hsupport hleftRank hsame hmem)
  have hrightCross : rightHull ⊆ (Ioo leftLower leftUpper)ᶜ := by
    exact fun _ hmem hinside ↦ hleftAvoid hinside
      (support_restrict_rank_component_subset_competing hsupport hrightRank (Ne.symm hsame) hmem)
  have hleftBefore : leftTime ≤ rightLower := le_of_not_gt fun hlt ↦
    hleftCross hleftTime.2 ⟨hlt, horder.trans hrightTime.1.2⟩
  have hrightAfter : leftUpper ≤ rightTime := le_of_not_gt fun hlt ↦
    hrightCross hrightTime.2 ⟨hleftTime.1.1.trans horder, hlt⟩
  refine ⟨fun point hmem ↦ le_of_not_gt fun hlt ↦ ?_,
    fun point hmem ↦ le_of_not_gt fun hlt ↦ ?_⟩
  · exact hleftCross hmem ⟨hlt, ((hleftHull hmem).2.trans hrightAfter).trans_lt hrightTime.1.2⟩
  · exact hrightCross hmem
      ⟨hleftTime.1.1.trans_le (hleftBefore.trans (hrightHull hmem).1), hlt⟩

theorem measure_iUnion_midpoint_images_eq {Component : Type*} [Countable Component]
    {source : Component → Set ℝ} (hsource : ∀ index, MeasurableSet (source index))
    (endpoint : Component × Bool → ℝ)
    (hdisjoint : Pairwise (fun left right : Component × Bool ↦ AEDisjoint volume
      ((fun time ↦ (endpoint left + time) / 2) '' source left.1)
      ((fun time ↦ (endpoint right + time) / 2) '' source right.1))) :
    volume (⋃ index : Component × Bool, (fun time ↦ (endpoint index + time) / 2) ''
      source index.1) = ∑' index, volume (source index) := by
  let images := fun index : Component × Bool ↦
    (fun time ↦ (endpoint index + time) / 2) '' source index.1
  have himage (index : Component × Bool) :
      images index = (fun time ↦ 2 * time - endpoint index) ⁻¹' source index.1 := by
    ext time
    constructor
    · rintro ⟨point, hpoint, rfl⟩
      change 2 * ((endpoint index + point) / 2) - endpoint index ∈ source index.1
      rwa [show 2 * ((endpoint index + point) / 2) - endpoint index = point by ring]
    · intro htime
      exact ⟨2 * time - endpoint index, htime, by ring⟩
  have hmeasurable (index : Component × Bool) : MeasurableSet (images index) := by
    rw [himage]
    exact (hsource index.1).preimage (by fun_prop)
  have hhalf (index : Component × Bool) :
      volume (images index) = (1 / 2 : ℝ≥0∞) * volume (source index.1) := by
    rw [himage, show (fun time : ℝ ↦ 2 * time - endpoint index) =
      ((· + -endpoint index) ∘ (2 * ·)) by ext; simp [sub_eq_add_neg], preimage_comp,
      Real.volume_preimage_mul_left (by norm_num), measure_preimage_add_right]
    congr 1
    rw [one_div, abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  change volume (⋃ index, images index) = _
  rw [measure_iUnion₀ (f := images) hdisjoint (fun index ↦ (hmeasurable index).nullMeasurableSet)]
  rw [tsum_prod']
  apply tsum_congr
  intro index
  have hunit : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    rw [ENNReal.div_add_div_same, show (1 + 1 : ℝ≥0∞) = 2 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  simp only [hhalf, tsum_fintype, Fintype.sum_bool, ← add_mul, hunit, one_mul]

private theorem lintegral_measure_inter_preimage_add_flow {Phase : Type*}
    [AddCommGroup Phase] [MeasurableSpace Phase] [MeasurableAdd₂ Phase]
    (haar : Measure Phase) [IsFiniteMeasure haar] [haar.IsAddRightInvariant]
    {flow : ℝ → Phase} (hflow : Measurable flow) {region : Set Phase}
    (hregion : MeasurableSet region) (window : Set ℝ) :
    ∫⁻ seed, volume (window ∩ (fun time ↦ seed + flow time) ⁻¹' region) ∂haar =
      volume window * haar region := by
  let event := {pair : Phase × ℝ | pair.1 + flow pair.2 ∈ region}
  let timeMeasure := (volume : Measure ℝ).restrict window
  have hevent : MeasurableSet event := hregion.preimage (measurable_fst.add
    (hflow.comp measurable_snd))
  calc
    _ = (haar.prod timeMeasure) event := by
      rw [Measure.prod_apply hevent]
      apply lintegral_congr
      intro seed
      change volume (window ∩ (fun time ↦ seed + flow time) ⁻¹' region) =
        (volume.restrict window) ((fun time ↦ seed + flow time) ⁻¹' region)
      have hsection : Measurable (fun time ↦ seed + flow time) := measurable_const.add hflow
      rw [Measure.restrict_apply (hregion.preimage hsection), inter_comm]
    _ = (∫⁻ _ : ℝ, haar region ∂timeMeasure) := by
      rw [Measure.prod_apply_symm hevent]
      apply lintegral_congr
      intro time
      change haar ((fun seed ↦ seed + flow time) ⁻¹' region) = haar region
      exact (measurePreserving_add_right haar (flow time)).measure_preimage
        hregion.nullMeasurableSet
    _ = _ := by simp only [lintegral_const, timeMeasure, Measure.restrict_apply_univ, mul_comm]

theorem measure_le_of_ae_measure_Icc_inter_preimage_add_flow_le {Phase : Type*}
    [AddCommGroup Phase] [MeasurableSpace Phase] [MeasurableAdd₂ Phase]
    (haar : Measure Phase) [IsFiniteMeasure haar] [haar.IsAddRightInvariant]
    {flow : ℝ → Phase} (hflow : Measurable flow) {source recipient : Set Phase}
    (hsource : MeasurableSet source) (hrecipient : MeasurableSet recipient)
    {displacement : ℝ} (hdisplacement : 0 ≤ displacement)
    (hcompare : ∀ radius : ℕ, ∀ᵐ seed ∂haar,
      volume (Icc (-(radius : ℝ)) (radius : ℝ) ∩ (fun time ↦ seed + flow time) ⁻¹' source) ≤
        volume (Icc (-(radius : ℝ) - displacement) ((radius : ℝ) + displacement) ∩
          (fun time ↦ seed + flow time) ⁻¹' recipient)) :
    haar source ≤ haar recipient := by
  by_contra! hnot
  have hlt := (ENNReal.toReal_lt_toReal (measure_ne_top haar recipient)
    (measure_ne_top haar source)).mpr hnot
  obtain ⟨radius, hradius⟩ := exists_nat_gt
    (displacement * (haar recipient).toReal / ((haar source).toReal - (haar recipient).toReal))
  have hstrict := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hradius
  have hin := lintegral_mono_ae (hcompare radius)
  rw [lintegral_measure_inter_preimage_add_flow haar hflow hsource,
    lintegral_measure_inter_preimage_add_flow haar hflow hrecipient] at hin
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (measure_ne_top haar recipient)) hin
  have hradiusNonneg : 0 ≤ (radius : ℝ) := Nat.cast_nonneg radius
  simp only [Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (show 0 ≤ (radius : ℝ) - -(radius : ℝ) by linarith), ENNReal.toReal_ofReal
    (show 0 ≤ (radius : ℝ) + displacement - (-(radius : ℝ) - displacement) by linarith)] at hreal
  nlinarith only [hreal, hstrict]

private theorem endpoints_mem_of_connectedComponentIn_compl_eq_Ioo {region : Set ℝ}
    {time lower upper : ℝ} (htime : time ∈ Ioo lower upper)
    (hcomponent : connectedComponentIn regionᶜ time = Ioo lower upper) :
    ({lower, upper} : Set ℝ) ⊆ region := by
  have hinside : Ioo lower upper ⊆ regionᶜ :=
    hcomponent ▸ connectedComponentIn_subset regionᶜ time
  intro endpoint hendpoint
  rcases mem_insert_iff.mp hendpoint with heq | hendpoint
  · subst endpoint
    by_contra hnot
    have hsub : Ico lower upper ⊆ regionᶜ := fun point hp ↦ by
      rcases hp.1.eq_or_lt with heq | hlt
      · exact heq ▸ hnot
      · exact hinside ⟨hlt, hp.2⟩
    have hmem := (convex_Ico lower upper).isPreconnected.subset_connectedComponentIn
      (show time ∈ Ico lower upper from ⟨htime.1.le, htime.2⟩) hsub
      (show lower ∈ Ico lower upper from ⟨le_rfl, htime.1.trans htime.2⟩)
    rw [hcomponent] at hmem
    exact (lt_irrefl lower) hmem.1
  · have heq := mem_singleton_iff.mp hendpoint
    subst endpoint
    by_contra hnot
    have hsub : Ioc lower upper ⊆ regionᶜ := fun point hp ↦ by
      rcases hp.2.eq_or_lt with heq | hlt
      · exact heq.symm ▸ hnot
      · exact hinside ⟨hp.1, hlt⟩
    have hmem := (convex_Ioc lower upper).isPreconnected.subset_connectedComponentIn
      (show time ∈ Ioc lower upper from ⟨htime.1, htime.2.le⟩) hsub
      (show upper ∈ Ioc lower upper from ⟨htime.1.trans htime.2, le_rfl⟩)
    rw [hcomponent] at hmem
    exact (lt_irrefl upper) hmem.2

private theorem exists_mem_support_inter_of_measure_restrict_inter_pos {region window : Set ℝ}
    (hwindow : MeasurableSet window)
    (hpos : 0 < volume (region ∩ window)) :
    (((volume : Measure ℝ).restrict region).support ∩ window).Nonempty := by
  by_contra! hempty
  have hzero : (volume.restrict region) window = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [Measure.support_mem_ae (μ := volume.restrict region)] with point hpoint
    exact fun hmem ↦ notMem_empty point (hempty ▸ (⟨hpoint, hmem⟩ :
      point ∈ (volume.restrict region).support ∩ window))
  rw [Measure.restrict_apply hwindow, inter_comm] at hzero
  exact hpos.ne' hzero

private def competingSites (sites : Set ℝ) (values : ℝ → ℝ) (value : ℝ) : Set ℝ :=
  {point ∈ sites | values point ≠ value}

private def rankMidpointRecipients (sites : Set ℝ) (values : ℝ → ℝ) : Set ℝ :=
  {middle | ∃ lower upper value : ℝ,
    let competing := (volume.restrict (competingSites sites values value)).support
    let band := Ioo lower upper
    lower ∈ competing ∧ upper ∈ competing ∧ band ⊆ competingᶜ ∧
      0 < volume {witness ∈ sites ∩ band | values witness = value} ∧
      (2 * middle - lower ∈ sites ∩ band ∨ 2 * middle - upper ∈ sites ∩ band)}

private theorem countable_rankComponents {sites : Set ℝ} {values : ℝ → ℝ}
    (hvalues : Measurable values)
    {components : Set (ℝ × ℝ × ℝ)} (hcomponents : ∀ index ∈ components,
      let competing := (volume.restrict (competingSites sites values index.1)).support
      index.2.1 < index.2.2 ∧ index.2.1 ∈ competing ∧ index.2.2 ∈ competing ∧
        Ioo index.2.1 index.2.2 ⊆ competingᶜ ∧
        0 < volume {point ∈ sites | values point = index.1}) :
    Countable components := by
  let competing := fun value ↦ (volume.restrict (competingSites sites values value)).support
  let atoms := {value : ℝ | 0 < volume {point ∈ sites | values point = value}}
  let : Countable atoms := (countable_setOf_pos_measure_rank_eq hvalues).to_subtype
  have hband (index : components) : Ioo index.1.2.1 index.1.2.2 ⊆ (competing index.1.1)ᶜ :=
    (hcomponents _ index.2).2.2.2.1
  have hends (index : components) : index.1.2.1 ∈ competing index.1.1 ∧
      index.1.2.2 ∈ competing index.1.1 :=
    ⟨(hcomponents _ index.2).2.1, (hcomponents _ index.2).2.2.1⟩
  have hrat (index : components) : ∃ pivot : ℚ, (pivot : ℝ) ∈ Ioo index.1.2.1 index.1.2.2 :=
    exists_rat_btwn (hcomponents _ index.2).1
  let code : components → atoms × ℚ := fun index ↦
    (⟨index.1.1, (hcomponents _ index.2).2.2.2.2⟩, (hrat index).choose)
  apply Function.Injective.countable (f := code)
  intro left right heq
  have hrank : left.1.1 = right.1.1 := congrArg (fun entry : atoms × ℚ ↦ entry.1.1) heq
  have hpivot : (hrat left).choose = (hrat right).choose := congrArg Prod.snd heq
  apply Subtype.ext
  refine Prod.ext hrank (not_not.mp fun hne ↦ ?_)
  have hdisjoint := disjoint_Ioo_of_endpoints_mem (region := competing left.1.1)
    (hband left) (by rw [hrank]; exact hband right)
    (hends left).1 (hends left).2 (hrank ▸ (hends right).1) (hrank ▸ (hends right).2) hne
  exact disjoint_left.mp hdisjoint (hrat left).choose_spec (hpivot ▸ (hrat right).choose_spec)

private theorem rankMidpointRecipients_ae_subset_compl {sites : Set ℝ}
    (hsites : MeasurableSet sites) {values : ℝ → ℝ} (hvalues : Measurable values)
    (hreflect : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      pair.1 ∈ sites → pair.2 ∈ sites → 2 * pair.2 - pair.1 ∈ sites →
        IsExtremalOrConstant (values pair.1) (values pair.2) (values (2 * pair.2 - pair.1))) :
    rankMidpointRecipients sites values ≤ᵐ[volume] sitesᶜ := by
  let competing := fun value ↦ (volume.restrict (competingSites sites values value)).support
  let components := {index : ℝ × ℝ × ℝ | index.2.1 < index.2.2 ∧
    index.2.1 ∈ competing index.1 ∧ index.2.2 ∈ competing index.1 ∧
    Ioo index.2.1 index.2.2 ⊆ (competing index.1)ᶜ ∧
    0 < volume {point ∈ sites | values point = index.1}}
  let : Countable components := countable_rankComponents hvalues (fun _ hindex ↦ hindex)
  have hnull (index : components) : ∀ᵐ middle ∂(volume : Measure ℝ), middle ∈ sites →
      2 * middle - index.1.2.1 ∉ sites ∩ Ioo index.1.2.1 index.1.2.2 ∧
      2 * middle - index.1.2.2 ∉ sites ∩ Ioo index.1.2.1 index.1.2.2 := by
    let band := Ioo index.1.2.1 index.1.2.2
    have hconst : ∀ᵐ point ∂volume.restrict (sites ∩ band), values point = index.1.1 := by
      have hzero : volume (band ∩ competingSites sites values index.1.1) = 0 := by
        rw [← Measure.restrict_apply measurableSet_Ioo]
        exact measure_mono_null index.2.2.2.2.1 Measure.measure_compl_support
      apply (ae_restrict_iff' (hsites.inter measurableSet_Ioo)).mpr
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with point hpoint hmem
      by_contra hne
      exact hpoint ⟨hmem.2, hmem.1, hne⟩
    have hleft := measure_midpoint_image_inter_eq_zero_of_rank_ne hsites hvalues
      ⟨le_rfl, index.2.1.le⟩ index.2.2.1 hconst hreflect
    have hright := measure_midpoint_image_inter_eq_zero_of_rank_ne hsites hvalues
      ⟨index.2.1.le, le_rfl⟩ index.2.2.2.1 hconst hreflect
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hleft,
      measure_eq_zero_iff_ae_notMem.mp hright] with middle hl hr hsite
    exact ⟨fun h ↦ hl ⟨hsite, h⟩, fun h ↦ hr ⟨hsite, h⟩⟩
  filter_upwards [ae_all_iff.mpr hnull] with middle hforall hmem hsite
  obtain ⟨lower, upper, value, hl, hu, hband, hpos, hsource⟩ := hmem
  have horder : lower < upper := by
    rcases hsource with h | h <;> exact h.2.1.trans h.2.2
  have hmass : 0 < volume {point ∈ sites | values point = value} :=
    hpos.trans_le (measure_mono fun _ h ↦ ⟨h.1.1, h.2⟩)
  let index : components := ⟨(value, lower, upper), horder, hl, hu, hband, hmass⟩
  exact hsource.elim (hforall index hsite).1 (hforall index hsite).2

private theorem measure_rank_component_sources_le {sites : Set ℝ} (hsites : MeasurableSet sites)
    {values : ℝ → ℝ} (hvalues : Measurable values)
    (hreflect : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      pair.1 ∈ sites → pair.2 ∈ sites → 2 * pair.2 - pair.1 ∈ sites →
        IsExtremalOrConstant (values pair.1) (values pair.2) (values (2 * pair.2 - pair.1)))
    {source recipient : Set ℝ} (hsource : MeasurableSet source) {radius displacement : ℝ}
    (himages : rankMidpointRecipients sites values ≤ᵐ[volume] recipient)
    (hdisplacement : 0 ≤ displacement)
    (hwindow : source ⊆ Icc (-radius) radius)
    (hcover : ∀ᵐ time ∂volume.restrict source, ∃ lower upper value : ℝ,
      let band := Ioo lower upper
      let competing := (volume.restrict {point ∈ sites | values point ≠ value}).support
      time ∈ sites ∩ band ∧ lower ∈ competing ∧ upper ∈ competing ∧ band ⊆ competingᶜ ∧
      0 < volume {point ∈ sites | values point = value} ∧
      (∀ᵐ point ∂volume.restrict (sites ∩ band), values point = value) ∧
      time - lower ≤ displacement ∧ upper - time ≤ displacement) :
    volume source ≤ volume (Icc (-radius - displacement) (radius + displacement) ∩
      (recipient ∩ sitesᶜ)) := by
  let competing := fun value : ℝ ↦ (volume.restrict {point ∈ sites | values point ≠ value}).support
  let components := {data : ℝ × ℝ × ℝ | data.2.1 < data.2.2 ∧
    data.2.1 ∈ competing data.1 ∧ data.2.2 ∈ competing data.1 ∧
    Ioo data.2.1 data.2.2 ⊆ (competing data.1)ᶜ ∧
    0 < volume {point ∈ sites | values point = data.1} ∧
    ∀ᵐ point ∂volume.restrict (sites ∩ Ioo data.2.1 data.2.2), values point = data.1}
  let : Countable components := countable_rankComponents hvalues fun _ index ↦
    ⟨index.1, index.2.1, index.2.2.1, index.2.2.2.1, index.2.2.2.2.1⟩
  let band := fun index : components ↦ Ioo index.1.2.1 index.1.2.2
  let hull := fun index : components ↦ (volume.restrict (sites ∩ band index)).support
  let part := fun index : components ↦
    source ∩ (sites ∩ band index) ∩ hull index ∩
      Icc (index.1.2.2 - displacement) (index.1.2.1 + displacement)
  let endpoint := fun index : components × Bool ↦ if index.2 then index.1.1.2.2 else index.1.1.2.1
  let image := fun index : components × Bool ↦
    (fun time ↦ (endpoint index + time) / 2) '' part index.1
  have hpart (index : components) : MeasurableSet (part index) :=
    ((hsource.inter (hsites.inter measurableSet_Ioo)).inter
      Measure.isClosed_support.measurableSet).inter measurableSet_Icc
  have hband (index : components) : band index ⊆ (competing index.1.1)ᶜ := index.2.2.2.2.1
  have hends (index : components) : {index.1.2.1, index.1.2.2} ⊆ competing index.1.1 := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨index.2.2.1, index.2.2.2.1⟩
  have hconst (index : components) :
      ∀ᵐ point ∂volume.restrict (sites ∩ band index), values point = index.1.1 := index.2.2.2.2.2.2
  have hpartMem {index : components} {time : ℝ} (hmem : time ∈ part index) :
      time ∈ band index ∩ hull index := ⟨hmem.1.1.2.2, hmem.1.2⟩
  have hdistinct {left right : components} (hne : left ≠ right) :
      left.1.2 ≠ right.1.2 ∨ left.1.1 ≠ right.1.1 := by
    by_contra! h
    exact hne (Subtype.ext (Prod.ext h.2 h.1))
  have hsourceDisjoint {left right : components} (hne : left ≠ right) :
      Disjoint (part left) (part right) := by
    apply disjoint_left.mpr
    intro time hleft hright
    by_cases heq : left.1.1 = right.1.1
    · exact disjoint_left.mp (disjoint_Ioo_of_endpoints_mem
        (hband left) (by rw [heq]; exact hband right) (hends left (by simp))
        (hends left (by simp)) (heq ▸ hends right (by simp)) (heq ▸ hends right (by simp))
        ((hdistinct hne).resolve_right (not_not_intro heq)))
        (hpartMem hleft).1 (hpartMem hright).1
    · exact hband right (hpartMem hright).1
        (support_restrict_rank_component_subset_competing hsites (hconst left) heq
          (hpartMem hleft).2)
  have hendpointLower (index : components × Bool) : index.1.1.2.1 ≤ endpoint index := by
    rcases index with ⟨index, flag⟩; cases flag <;> simp [endpoint, index.2.1.le]
  have hendpointUpper (index : components × Bool) : endpoint index ≤ index.1.1.2.2 := by
    rcases index with ⟨index, flag⟩; cases flag <;> simp [endpoint, index.2.1.le]
  have hordered {left right : components × Bool} {first last : ℝ} (hne : left.1 ≠ right.1)
      (hfirst : first ∈ part left.1) (hlast : last ∈ part right.1) (hlt : first < last) :
      volume (image left ∩ image right) = 0 := by
    obtain ⟨hleft, hright⟩ := support_restrict_rank_components_ordered hsites
      (hpartMem hfirst) (hpartMem hlast) hlt (hdistinct hne) (hband _) (hband _)
      (hends _) (hends _) (hconst _) (hconst _)
    exact measure_midpoint_images_inter_eq_zero_of_le
      (fun _ hmem ↦ hleft (hpartMem hmem).2) (fun _ hmem ↦ hright (hpartMem hmem).2)
      (by linarith [hendpointUpper left, hendpointLower right])
  have hdisjoint : Pairwise (fun left right : components × Bool ↦
      AEDisjoint volume (image left) (image right)) := by
    intro left right hne
    change volume (image left ∩ image right) = 0
    by_cases heq : left.1 = right.1
    · obtain ⟨left, leftFlag⟩ := left
      obtain ⟨right, rightFlag⟩ := right
      dsimp only at heq
      subst right
      cases leftFlag <;> cases rightFlag
      · exact (hne rfl).elim
      · exact measure_midpoint_images_inter_eq_zero_of_le
          (fun _ hmem ↦ (hpartMem hmem).1.2.le) (fun _ hmem ↦ (hpartMem hmem).1.1.le)
          (by dsimp [endpoint]; linarith)
      · rw [inter_comm]
        exact measure_midpoint_images_inter_eq_zero_of_le
          (fun _ hmem ↦ (hpartMem hmem).1.2.le) (fun _ hmem ↦ (hpartMem hmem).1.1.le)
          (by dsimp [endpoint]; linarith)
      · exact (hne rfl).elim
    · by_cases hl : (part left.1).Nonempty
      swap
      · simp [image, not_nonempty_iff_eq_empty.mp hl]
      by_cases hr : (part right.1).Nonempty
      swap
      · simp [image, not_nonempty_iff_eq_empty.mp hr]
      obtain ⟨first, hfirst⟩ := hl
      obtain ⟨last, hlast⟩ := hr
      have hnePoint : first ≠ last := fun heqPoint ↦
        disjoint_left.mp (hsourceDisjoint heq) hfirst (heqPoint.symm ▸ hlast)
      rcases lt_or_gt_of_ne hnePoint with hlt | hgt
      · exact hordered heq hfirst hlast hlt
      · rw [inter_comm]
        exact hordered (Ne.symm heq) hlast hfirst hgt
  have hcover' : source ≤ᵐ[volume] ⋃ index, part index := by
    have hinside (index : components) : ∀ᵐ time ∂(volume : Measure ℝ),
        time ∈ sites ∩ band index → time ∈ hull index :=
      (ae_restrict_iff' (hsites.inter measurableSet_Ioo)).mp (Measure.support_mem_ae (μ :=
        volume.restrict (sites ∩ band index)))
    filter_upwards [(ae_restrict_iff' hsource).mp hcover, ae_all_iff.mpr hinside]
      with time htime hfull hmem
    obtain ⟨lower, upper, value, hin, hlow, hupp, havoid, hpos, hrank, hlo, hhi⟩ := htime hmem
    let index : components := ⟨(value, lower, upper), hin.2.1.trans hin.2.2, hlow, hupp,
      havoid, hpos, hrank⟩
    have hnear : time ∈ Icc (upper - displacement) (lower + displacement) :=
      ⟨by linarith, by linarith⟩
    exact mem_iUnion.mpr ⟨index, ⟨⟨⟨hmem, hin⟩, hfull index hin⟩, hnear⟩⟩
  have hnull (index : components × Bool) : volume (sites ∩ image index) = 0 := by
    refine measure_mono_null (inter_subset_inter_right _ (image_mono (fun _ hmem ↦ hmem.1.1.2))) ?_
    have hboundary : endpoint index ∈ competing index.1.1.1 := hends _ (by
      rcases index with ⟨index, flag⟩; cases flag <;> simp [endpoint])
    refine measure_mono_null ?_ (measure_midpoint_image_inter_eq_zero_of_rank_ne hsites hvalues
      ⟨hendpointLower index, hendpointUpper index⟩ hboundary (hconst _) hreflect)
    rintro time ⟨hsite, point, hpoint, rfl⟩
    refine ⟨hsite, ?_⟩
    change 2 * ((endpoint index + point) / 2) - endpoint index ∈ sites ∩ band index.1
    rwa [show 2 * ((endpoint index + point) / 2) - endpoint index = point by ring]
  have hrecipient : (⋃ index, image index) ≤ᵐ[volume]
      Icc (-radius - displacement) (radius + displacement) ∩ (recipient ∩ sitesᶜ) := by
    have hforall := ae_all_iff.mpr (fun index ↦ measure_eq_zero_iff_ae_notMem.mp (hnull index))
    filter_upwards [hforall, himages] with time htime himage hmem
    obtain ⟨index, point, hpoint, rfl⟩ := mem_iUnion.mp hmem
    have hbound := hwindow hpoint.1.1.1
    have hleft := hpoint.2.1
    have hright := hpoint.2.2
    refine ⟨⟨?_, ?_⟩, ?_, fun hsite ↦ htime index ⟨hsite, ⟨point, hpoint, rfl⟩⟩⟩
    · change -radius - displacement ≤ (endpoint index + point) / 2
      have hend : -radius - displacement ≤ endpoint index :=
        ((sub_le_sub_right hbound.1 _).trans ((sub_le_iff_le_add).2 hright)).trans
          (hendpointLower index)
      linarith only [hend, hbound.1, hdisplacement]
    · change (endpoint index + point) / 2 ≤ radius + displacement
      have hend : endpoint index ≤ radius + displacement := (hendpointUpper index).trans
        (((sub_le_iff_le_add).1 hleft).trans (add_le_add_left hbound.2 _))
      linarith only [hend, hbound.2, hdisplacement]
    · apply himage
      have hne : 0 < volume (sites ∩ band index.1) := by
        have hpos := (Measure.mem_support_iff_forall point).mp (hpartMem hpoint).2
          univ univ_mem
        simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hpos
      have hmass : 0 < volume {time ∈ sites ∩ band index.1 | values time = index.1.1.1} := by
        have heq : {time ∈ sites ∩ band index.1 | values time = index.1.1.1} =ᵐ[volume]
            sites ∩ band index.1 := by
          filter_upwards [(ae_restrict_iff' (hsites.inter measurableSet_Ioo)).mp (hconst index.1)]
            with time htime
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htime h⟩⟩
        rwa [measure_congr heq]
      refine ⟨index.1.1.2.1, index.1.1.2.2, index.1.1.1, hends _ (by simp), hends _ (by simp),
        hband _, hmass, ?_⟩
      have hsourceMem :
          2 * ((endpoint index + point) / 2) - endpoint index ∈ sites ∩ band index.1 := by
        rw [show 2 * ((endpoint index + point) / 2) - endpoint index = point by ring]
        exact hpoint.1.1.2
      rcases index with ⟨index, flag⟩
      cases flag
      · exact Or.inl hsourceMem
      · exact Or.inr hsourceMem
  calc
    volume source ≤ volume (⋃ index, part index) := measure_mono_ae hcover'
    _ ≤ ∑' index, volume (part index) := measure_iUnion_le _
    _ = volume (⋃ index, image index) := (measure_iUnion_midpoint_images_eq hpart _ hdisjoint).symm
    _ ≤ _ := measure_mono_ae hrecipient

private theorem measurableSet_measure_preimage_flow_rank_pos {Phase : Type*}
    [AddCommGroup Phase] [MeasurableSpace Phase] [MeasurableAdd₂ Phase]
    {flow : ℝ → Phase} (hflow : Measurable flow) {support : Set Phase}
    (hsupport : MeasurableSet support) {rank : Phase → ℝ} (hrank : Measurable rank)
    {window : Set ℝ} (hwindow : MeasurableSet window) {relation : Set (ℝ × ℝ)}
    (hrelation : MeasurableSet relation) :
    MeasurableSet {phase | 0 < volume {offset ∈ window |
      phase + flow offset ∈ support ∧ (rank (phase + flow offset), rank phase) ∈ relation}} := by
  have hshift : Measurable (fun pair : Phase × ℝ ↦ pair.1 + flow pair.2) :=
    measurable_fst.add (hflow.comp measurable_snd)
  exact measurableSet_lt measurable_const (measurable_measure_prodMk_left
    ((hwindow.preimage measurable_snd).inter ((hsupport.preimage hshift).inter
      (hrelation.preimage ((hrank.comp hshift).prodMk (hrank.comp measurable_fst))))))

private theorem measure_rank_atom_on_flow_le_of_rankMidpointRecipients {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {rank : Phase → ℝ}
    (hrank : Measurable rank)
    (hnoncommon : ¬ ∃ value : ℝ, ∀ᵐ phase ∂haar.restrict support, rank phase = value)
    (hreflection : ∀ᵐ seed ∂haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := seed + flow pair.1
      let middle := seed + flow pair.2
      let last := seed + flow (2 * pair.2 - pair.1)
      first ∈ support → middle ∈ support → last ∈ support →
        IsExtremalOrConstant (rank first) (rank middle) (rank last))
    {recipient : Set Phase} (hrecipient : MeasurableSet recipient)
    (himages : ∀ᵐ seed ∂haar,
      let line := fun time : ℝ ↦ seed + flow time
      rankMidpointRecipients (line ⁻¹' support) (rank ∘ line) ≤ᵐ[volume] line ⁻¹' recipient) :
    haar {phase ∈ support | 0 < volume
      {offset | phase + flow offset ∈ support ∧ rank (phase + flow offset) = rank phase}} ≤
      haar (recipient ∩ supportᶜ) := by
  let level := fun phase : Phase ↦
    {offset | phase + flow offset ∈ support ∧ rank (phase + flow offset) = rank phase}
  let disagree := fun phase : Phase ↦
    {offset | phase + flow offset ∈ support ∧ rank (phase + flow offset) ≠ rank phase}
  let atomic := {phase ∈ support | 0 < volume (level phase)}
  let truncated := fun distance : ℕ ↦ {phase ∈ atomic |
    0 < volume (disagree phase ∩ Ioo (-(distance : ℝ)) 0) ∧
    0 < volume (disagree phase ∩ Ioo 0 (distance : ℝ))}
  have hatomic : MeasurableSet atomic := by
    have hlevel (phase : Phase) :
        {offset ∈ (univ : Set ℝ) | phase + flow offset ∈ support ∧
          (rank (phase + flow offset), rank phase) ∈ {pair : ℝ × ℝ | pair.1 = pair.2}} =
          level phase := by
      ext offset
      exact ⟨fun hmem ↦ hmem.2, fun hmem ↦ ⟨mem_univ _, hmem⟩⟩
    have hpositive : MeasurableSet {phase | 0 < volume (level phase)} := by
      simpa only [hlevel] using
        (measurableSet_measure_preimage_flow_rank_pos hflow.measurable hsupport hrank
          MeasurableSet.univ (measurableSet_eq_fun (f := Prod.fst) (g := Prod.snd)
            measurable_fst measurable_snd))
    exact hsupport.inter hpositive
  have hdisagree (window : Set ℝ) (hwindow : MeasurableSet window) :
      MeasurableSet {phase | 0 < volume (disagree phase ∩ window)} := by
    have hmeasure := measurableSet_measure_preimage_flow_rank_pos hflow.measurable hsupport hrank
      hwindow (measurableSet_eq_fun (f := Prod.fst) (g := Prod.snd)
        measurable_fst measurable_snd).compl
    convert hmeasure using 1
    ext phase
    change (0 < volume (disagree phase ∩ window)) ↔ (0 < volume {offset | _ ∧ _})
    rw [inter_comm (disagree phase) window]
    rfl
  have htrunc (distance : ℕ) : MeasurableSet (truncated distance) :=
    hatomic.inter ((hdisagree _ measurableSet_Ioo).inter (hdisagree _ measurableSet_Ioo))
  have hmono : Monotone truncated := by
    intro first last hle phase hphase
    have hreal : (first : ℝ) ≤ last := Nat.cast_le.mpr hle
    exact ⟨hphase.1, hphase.2.1.trans_le (measure_mono
      (inter_subset_inter_right _ (Ioo_subset_Ioo_left (neg_le_neg hreal)))),
      hphase.2.2.trans_le (measure_mono (inter_subset_inter_right _ (Ioo_subset_Ioo_right hreal)))⟩
  have hshift (time : ℝ) (region : Set ℝ) :
      volume {offset | offset + time ∈ region} = volume region := by
    rw [show {offset | offset + time ∈ region} = (· + time) ⁻¹' region from rfl,
      measure_preimage_add_right]
  have hunion : atomic ≤ᵐ[haar] ⋃ distance, truncated distance := by
    filter_upwards [ae_not_bddBelow_and_not_bddAbove_support_restrict_rank_ne_on_flow
      haar flow hflow hdense hsupport hrank hnoncommon] with phase hphase hmem
    obtain ⟨left, hleft, hneg⟩ := not_bddBelow_iff.mp (hphase (rank phase)).1 0
    obtain ⟨right, hright, hpos⟩ := not_bddAbove_iff.mp (hphase (rank phase)).2 0
    obtain ⟨distance, hdist⟩ := exists_nat_gt (max (-left) right)
    have hleftWindow : left ∈ Ioo (-(distance : ℝ)) 0 :=
      ⟨by linarith only [(le_max_left (-left) right).trans_lt hdist], hneg⟩
    have hrightWindow : right ∈ Ioo 0 (distance : ℝ) :=
      ⟨hpos, (le_max_right _ _).trans_lt hdist⟩
    have hleft' : left ∈ (volume.restrict (disagree phase)).support := by
      simpa only [map_zero, add_zero] using hleft
    have hright' : right ∈ (volume.restrict (disagree phase)).support := by
      simpa only [map_zero, add_zero] using hright
    refine mem_iUnion.mpr ⟨distance, hmem, ?_, ?_⟩
    · have h := (Measure.mem_support_iff_forall left).mp hleft' _
        (Ioo_mem_nhds hleftWindow.1 hleftWindow.2)
      rwa [Measure.restrict_apply measurableSet_Ioo, inter_comm] at h
    · have h := (Measure.mem_support_iff_forall right).mp hright' _
        (Ioo_mem_nhds hrightWindow.1 hrightWindow.2)
      rwa [Measure.restrict_apply measurableSet_Ioo, inter_comm] at h
  have hbound (distance : ℕ) : haar (truncated distance) ≤ haar (recipient ∩ supportᶜ) := by
    apply measure_le_of_ae_measure_Icc_inter_preimage_add_flow_le haar hflow.measurable
      (htrunc distance) (hrecipient.inter hsupport.compl) (Nat.cast_nonneg distance)
    intro radius
    filter_upwards [ae_exists_bounded_rank_component_on_flow_of_pos_measure_rank_eq haar flow
      hflow hdense hsupport hrank hnoncommon hreflection, hreflection, himages]
      with seed hcomponent hreflect hrecipient
    let line := fun time : ℝ ↦ seed + flow time
    let sites := line ⁻¹' support
    let values := rank ∘ line
    let source := Icc (-(radius : ℝ)) (radius : ℝ) ∩ line ⁻¹' truncated distance
    have hline : Measurable line := measurable_const.add hflow.measurable
    have hsites := hsupport.preimage hline
    have hsource : MeasurableSet source :=
      measurableSet_Icc.inter ((htrunc distance).preimage hline)
    change ∀ᵐ time ∂volume.restrict sites, _ at hcomponent
    refine measure_rank_component_sources_le hsites (hrank.comp hline) hreflect hsource hrecipient
      (Nat.cast_nonneg distance) inter_subset_left ?_
    apply (ae_restrict_iff' hsource).mpr
    filter_upwards [(ae_restrict_iff' hsites).mp hcomponent] with time htime hmem
    have ht : line time ∈ truncated distance := hmem.2
    have hsite : time ∈ sites := ht.1.1
    have hlineAdd (offset : ℝ) : line (offset + time) = line time + flow offset := by
      change seed + flow (offset + time) = seed + flow time + flow offset
      rw [add_comm offset time, map_add, ← add_assoc]
    have hlevel :
        volume (level (line time)) = volume {point ∈ sites | values point = values time} := by
      rw [show level (line time) = {offset | offset + time ∈ {point ∈ sites |
          values point = values time}} by
        ext offset
        change (_ ∈ support ∧ _ = _) ↔
          (line (offset + time) ∈ support ∧ rank (line (offset + time)) = rank (line time))
        rw [hlineAdd]]
      exact hshift time _
    have hpos : 0 < volume {point ∈ sites | values point = values time} := hlevel ▸ ht.1.2
    obtain ⟨lower, upper, hin, hc, hconst, _⟩ := htime hsite hpos
    let region := {point ∈ sites | values point ≠ values time}
    let competing := (volume.restrict region).support
    have havoids : Ioo lower upper ⊆ competingᶜ :=
      hc ▸ connectedComponentIn_subset competingᶜ time
    have hends : ({lower, upper} : Set ℝ) ⊆ competing :=
      endpoints_mem_of_connectedComponentIn_compl_eq_Ioo hin hc
    have htranslate (window : Set ℝ) :
        volume (disagree (line time) ∩ window) = volume (region ∩ (· + -time) ⁻¹' window) := by
      rw [show disagree (line time) ∩ window =
          {offset | offset + time ∈ region ∩ (· + -time) ⁻¹' window} by
        ext offset
        change ((_ ∈ support ∧ _ ≠ _) ∧ offset ∈ window) ↔
          ((line (offset + time) ∈ support ∧ rank (line (offset + time)) ≠ rank (line time)) ∧
            offset + time + -time ∈ window)
        rw [hlineAdd, add_neg_cancel_right]]
      exact hshift time _
    have hleftPos := ht.2.1
    have hrightPos := ht.2.2
    rw [htranslate] at hleftPos hrightPos
    obtain ⟨left, hleft, hlwin⟩ := exists_mem_support_inter_of_measure_restrict_inter_pos
      (measurableSet_Ioo.preimage (measurable_id.add_const (-time))) hleftPos
    obtain ⟨right, hright, hrwin⟩ := exists_mem_support_inter_of_measure_restrict_inter_pos
      (measurableSet_Ioo.preimage (measurable_id.add_const (-time))) hrightPos
    have hlwin' : left + -time ∈ Ioo (-(distance : ℝ)) 0 := hlwin
    have hrwin' : right + -time ∈ Ioo 0 (distance : ℝ) := hrwin
    have hle : left ≤ lower := le_of_not_gt fun hgt ↦
      havoids ⟨hgt, by linarith only [hlwin'.2, hin.2]⟩ hleft
    have hge : upper ≤ right := le_of_not_gt fun hlt ↦
      havoids ⟨by linarith only [hrwin'.1, hin.1], hlt⟩ hright
    exact ⟨lower, upper, values time, ⟨hsite, hin⟩, hends (by simp), hends (by simp), havoids,
      hpos, hconst, by linarith only [hle, hlwin'.1], by linarith only [hge, hrwin'.2]⟩
  calc
    haar atomic ≤ haar (⋃ distance, truncated distance) := measure_mono_ae hunion
    _ = ⨆ distance, haar (truncated distance) := hmono.measure_iUnion
    _ ≤ _ := iSup_le hbound

private noncomputable def competingRadius (sites : Set ℝ) : ℝ≥0∞ :=
  ⨆ distance : ℚ, if volume (sites ∩ Ioo 0 (distance : ℝ)) = 0 then
    ENNReal.ofReal (distance : ℝ) else 0

private theorem ofReal_le_competingRadius_iff {sites : Set ℝ} {distance : ℝ}
    (hdistance : 0 < distance) :
    ENNReal.ofReal distance ≤ competingRadius sites ↔ volume (sites ∩ Ioo 0 distance) = 0 := by
  constructor
  · intro hle
    by_contra hne
    have hcover : sites ∩ Ioo 0 distance ⊆
        ⋃ bound : ℚ, ⋃ _ : (bound : ℝ) < distance, sites ∩ Ioo 0 (bound : ℝ) := by
      intro point hpoint
      obtain ⟨bound, hbounds⟩ := exists_rat_btwn hpoint.2.2
      exact mem_iUnion.mpr ⟨bound, mem_iUnion.mpr ⟨hbounds.2, hpoint.1, hpoint.2.1, hbounds.1⟩⟩
    obtain ⟨bound, hbound, hpositive⟩ : ∃ bound : ℚ, (bound : ℝ) < distance ∧
        volume (sites ∩ Ioo 0 (bound : ℝ)) ≠ 0 := by
      by_contra! h
      exact hne (measure_mono_null hcover (measure_iUnion_null fun bound ↦
        measure_iUnion_null (h bound)))
    have hupper : competingRadius sites ≤ ENNReal.ofReal (bound : ℝ) := by
      refine iSup_le fun other ↦ ?_
      split_ifs with hzero
      · apply ENNReal.ofReal_le_ofReal
        exact le_of_not_gt fun hlt ↦ hpositive (measure_mono_null
          (inter_subset_inter_right _ (Ioo_subset_Ioo_right hlt.le)) hzero)
      · exact zero_le
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hdistance).mpr hbound)) (hle.trans hupper)
  · intro hzero
    by_contra! hlt
    have hfinite : competingRadius sites ≠ ⊤ := (hlt.trans_le le_top).ne
    have hlt' : (competingRadius sites).toReal < distance := by
      rwa [← ENNReal.ofReal_toReal hfinite, ENNReal.ofReal_lt_ofReal_iff hdistance] at hlt
    obtain ⟨bound, hbounds⟩ := exists_rat_btwn hlt'
    have hnull := measure_mono_null
      (inter_subset_inter_right sites (Ioo_subset_Ioo_right hbounds.2.le)) hzero
    have hterm : ENNReal.ofReal (bound : ℝ) ≤ competingRadius sites := by
      have := le_iSup (fun other : ℚ ↦ if volume (sites ∩ Ioo 0 (other : ℝ)) = 0 then
        ENNReal.ofReal (other : ℝ) else 0) bound
      simpa only [ite_eq_left hnull, competingRadius] using this
    have hbound : 0 < (bound : ℝ) := ENNReal.toReal_nonneg.trans_lt hbounds.1
    rw [← ENNReal.ofReal_toReal hfinite] at hterm
    exact ((not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hbound).mpr hbounds.1)) hterm)

private theorem competingRadius_eq_of_mem_support {sites : Set ℝ} {endpoint : ℝ}
    (hendpoint : 0 < endpoint) (hboundary : endpoint ∈ (volume.restrict sites).support)
    (havoid : Ioo 0 endpoint ⊆ (volume.restrict sites).supportᶜ) :
    competingRadius sites = ENNReal.ofReal endpoint := by
  apply le_antisymm _ ((ofReal_le_competingRadius_iff hendpoint).2 ?_)
  · by_contra! hlt
    obtain ⟨distance, _, hgt, hlt'⟩ :=
      ENNReal.lt_iff_exists_real_btwn.mp hlt
    have hdistance : endpoint < distance := lt_of_not_ge fun hle ↦
      (not_le_of_gt hgt) (ENNReal.ofReal_le_ofReal hle)
    have hpos := (Measure.mem_support_iff_forall endpoint).mp hboundary _
      (Ioo_mem_nhds hendpoint hdistance)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_comm,
      (ofReal_le_competingRadius_iff (hendpoint.trans hdistance)).mp hlt'.le] at hpos
    exact (lt_irrefl _ hpos)
  · rw [inter_comm, ← Measure.restrict_apply measurableSet_Ioo]
    exact measure_mono_null havoid Measure.measure_compl_support

private theorem measurable_competingRadius {Param : Type*} [MeasurableSpace Param]
    {sites : Set (Param × ℝ)} (hsites : MeasurableSet sites) :
    Measurable (fun param : Param ↦ competingRadius {offset | (param, offset) ∈ sites}) := by
  unfold competingRadius
  apply Measurable.iSup
  intro distance
  have hsection : Measurable (fun param : Param ↦
      volume ({offset | (param, offset) ∈ sites} ∩ Ioo 0 (distance : ℝ))) :=
    measurable_measure_prodMk_left (hsites.inter (measurableSet_Ioo.preimage measurable_snd))
  exact measurable_const.piecewise (measurableSet_eq_fun hsection measurable_const) measurable_const

private theorem mem_support_restrict_preimage_iff (frame : ℝ ≃ₜ ℝ)
    (hframe : MeasurePreserving frame volume volume) {sites : Set ℝ} {point : ℝ} :
    point ∈ (volume.restrict (frame ⁻¹' sites)).support ↔
      frame point ∈ (volume.restrict sites).support := by
  have heq (region : Set ℝ) : volume (frame ⁻¹' region) = volume region := by
    calc
      _ = (Measure.map frame volume) region :=
        (frame.toMeasurableEquiv.measurableEmbedding.map_apply _ _).symm
      _ = volume region := congrArg (fun measure : Measure ℝ ↦ measure region) hframe.map_eq
  simp only [Measure.mem_support_iff_forall]
  constructor
  · intro hpoint region hregion
    obtain ⟨openRegion, hsub, hopen, hmem⟩ := mem_nhds_iff.mp hregion
    refine (hpoint _ (hopen.preimage frame.continuous |>.mem_nhds hmem)).trans_le ?_
    rw [Measure.restrict_apply ((hopen.preimage frame.continuous).measurableSet), ← preimage_inter,
      heq, ← Measure.restrict_apply hopen.measurableSet]
    exact measure_mono hsub
  · intro hpoint region hregion
    obtain ⟨openRegion, hsub, hopen, hmem⟩ := mem_nhds_iff.mp hregion
    have himage : IsOpen (frame '' openRegion) := frame.isOpenMap _ hopen
    refine (hpoint _ (himage.mem_nhds (mem_image_of_mem _ hmem))).trans_le ?_
    rw [Measure.restrict_apply himage.measurableSet, ← heq, preimage_inter,
      frame.injective.preimage_image, ← Measure.restrict_apply hopen.measurableSet]
    exact measure_mono hsub

private noncomputable def leftCompetingRadius (sites : Set ℝ) : ℝ≥0∞ :=
  competingRadius ((fun offset : ℝ ↦ -offset) ⁻¹' sites)

private theorem mem_Ioo_of_competingRadii {sites : Set ℝ}
    (hleft : 0 < (leftCompetingRadius sites).toReal)
    (hright : 0 < (competingRadius sites).toReal) :
    (0 : ℝ) ∈ Ioo (-(leftCompetingRadius sites).toReal) (competingRadius sites).toReal ∧
      -(leftCompetingRadius sites).toReal ∈ (volume.restrict sites).support ∧
      (competingRadius sites).toReal ∈ (volume.restrict sites).support ∧
      Ioo (-(leftCompetingRadius sites).toReal) (competingRadius sites).toReal ⊆
        (volume.restrict sites).supportᶜ := by
  let left := (leftCompetingRadius sites).toReal
  let right := (competingRadius sites).toReal
  have hleftFinite : leftCompetingRadius sites ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hleft).2.ne
  have hrightFinite : competingRadius sites ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hright).2.ne
  have hneg (distance : ℝ) :
      volume (((fun offset : ℝ ↦ -offset) ⁻¹' sites) ∩ Ioo 0 distance) =
        volume (sites ∩ Ioo (-distance) 0) := by
    rw [show ((fun offset : ℝ ↦ -offset) ⁻¹' sites) ∩ Ioo 0 distance =
        (fun offset : ℝ ↦ -offset) ⁻¹' (sites ∩ Ioo (-distance) 0) by
      ext offset
      simp only [mem_inter_iff, mem_preimage, mem_Ioo, neg_lt_neg_iff, neg_lt_zero]
      exact and_congr_right fun _ ↦ and_comm]
    exact Measure.measure_preimage_neg volume _
  have hzeroLeft : volume (sites ∩ Ioo (-left) 0) = 0 := by
    rw [← hneg]
    exact (ofReal_le_competingRadius_iff hleft).mp (ENNReal.ofReal_toReal hleftFinite).le
  have hzeroRight : volume (sites ∩ Ioo 0 right) = 0 :=
    (ofReal_le_competingRadius_iff hright).mp (ENNReal.ofReal_toReal hrightFinite).le
  have hband : Ioo (-left) right ⊆ (volume.restrict sites).supportᶜ := by
    have hzero : (volume.restrict sites) (Ioo (-left) right) = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_comm]
      apply measure_mono_null (t := (sites ∩ Ioo (-left) 0) ∪
        ((sites ∩ Ioo 0 right) ∪ {0}))
      · intro point hpoint
        rcases lt_trichotomy point 0 with hlt | heq | hgt
        · exact Or.inl ⟨hpoint.1, hpoint.2.1, hlt⟩
        · exact Or.inr (Or.inr heq)
        · exact Or.inr (Or.inl ⟨hpoint.1, hgt, hpoint.2.2⟩)
      · exact measure_union_null hzeroLeft (measure_union_null hzeroRight (measure_singleton 0))
    intro point hpoint hmem
    exact ((Measure.mem_support_iff_forall point).mp hmem _
      (Ioo_mem_nhds hpoint.1 hpoint.2)).ne' hzero
  have hleftMem : -left ∈ (volume.restrict sites).support := by
    rw [← (Measure.isClosed_support (μ := volume.restrict sites)).closure_eq,
      Metric.mem_closure_iff]
    intro epsilon hepsilon
    have hdist : 0 < left + epsilon := add_pos hleft hepsilon
    have hpos : 0 < volume (sites ∩ Ioo (-(left + epsilon)) 0) := by
      rw [← hneg, pos_iff_ne_zero, Ne, ← ofReal_le_competingRadius_iff hdist]
      change ¬ ENNReal.ofReal (left + epsilon) ≤ leftCompetingRadius sites
      have hfinite := ENNReal.ofReal_toReal hleftFinite
      change ENNReal.ofReal left = _ at hfinite
      rw [← hfinite]
      exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hdist).mpr (by linarith))
    obtain ⟨point, hpoint, hwindow⟩ :=
      exists_mem_support_inter_of_measure_restrict_inter_pos measurableSet_Ioo hpos
    refine ⟨point, hpoint, ?_⟩
    have hle : point ≤ -left := le_of_not_gt fun hgt ↦
      hband ⟨hgt, hwindow.2.trans hright⟩ hpoint
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith [hwindow.1]⟩
  have hrightMem : right ∈ (volume.restrict sites).support := by
    rw [← (Measure.isClosed_support (μ := volume.restrict sites)).closure_eq,
      Metric.mem_closure_iff]
    intro epsilon hepsilon
    have hdist : 0 < right + epsilon := add_pos hright hepsilon
    have hpos : 0 < volume (sites ∩ Ioo 0 (right + epsilon)) := by
      rw [pos_iff_ne_zero, Ne, ← ofReal_le_competingRadius_iff hdist]
      have hfinite := ENNReal.ofReal_toReal hrightFinite
      change ENNReal.ofReal right = _ at hfinite
      rw [← hfinite]
      exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hdist).mpr (by linarith))
    obtain ⟨point, hpoint, hwindow⟩ :=
      exists_mem_support_inter_of_measure_restrict_inter_pos measurableSet_Ioo hpos
    refine ⟨point, hpoint, ?_⟩
    have hle : right ≤ point := le_of_not_gt fun hlt ↦
      hband ⟨by linarith [hwindow.1], hlt⟩ hpoint
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hwindow.2], by linarith⟩
  exact ⟨⟨neg_lt_zero.mpr hleft, hright⟩, hleftMem, hrightMem, hband⟩

private noncomputable def rankMidpointWitnesses (sites : Set ℝ) (values : ℝ → ℝ) : Set ℝ :=
  {witness ∈ sites |
    let competing := competingSites sites values (values witness)
    let left := (leftCompetingRadius competing).toReal
    let right := (competingRadius competing).toReal
    let band := Ioo (-left) right
    0 < left ∧ 0 < right ∧ 0 < volume {point ∈ sites ∩ band | values point = values witness} ∧
      witness ∈ band ∧ (left ∈ sites ∩ band ∨ -right ∈ sites ∩ band)}

private theorem measurableSet_rankMidpointWitness_test {Param : Type*}
    [MeasurableSpace Param] {sites : Set (Param × ℝ)} (hsites : MeasurableSet sites)
    {values left right : Param × ℝ → ℝ} (hvalues : Measurable values)
    (hleft : Measurable left) (hright : Measurable right) :
    MeasurableSet {entry ∈ sites | 0 < left entry ∧ 0 < right entry ∧
      0 < volume {point | ((entry.1, point) ∈ sites ∧ point ∈ Ioo (-left entry) (right entry)) ∧
        values (entry.1, point) = values entry} ∧ entry.2 ∈ Ioo (-left entry) (right entry) ∧
      (((entry.1, left entry) ∈ sites ∧ left entry ∈ Ioo (-left entry) (right entry)) ∨
        ((entry.1, -right entry) ∈ sites ∧ -right entry ∈ Ioo (-left entry) (right entry)))} := by
  have hband {point : Param × ℝ → ℝ} (hpoint : Measurable point) :
      MeasurableSet {entry | point entry ∈ Ioo (-left entry) (right entry)} :=
    (measurableSet_lt hleft.neg hpoint).inter (measurableSet_lt hpoint hright)
  have hsiteBand {point : Param × ℝ → ℝ} (hpoint : Measurable point) :
      MeasurableSet {entry | (entry.1, point entry) ∈ sites ∧
        point entry ∈ Ioo (-left entry) (right entry)} :=
    (hsites.preimage (measurable_fst.prodMk hpoint)).inter (hband hpoint)
  have hlaw : MeasurableSet {entry : Param × ℝ | 0 < volume {point |
      ((entry.1, point) ∈ sites ∧ point ∈ Ioo (-left entry) (right entry)) ∧
        values (entry.1, point) = values entry}} := by
    have hpair : Measurable (fun item : (Param × ℝ) × ℝ ↦ (item.1.1, item.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    exact measurableSet_lt measurable_const (measurable_measure_prodMk_left
      (((hsites.preimage hpair).inter
        ((measurableSet_lt (hleft.neg.comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd (hright.comp measurable_fst)))).inter
        (measurableSet_eq_fun (hvalues.comp hpair) (hvalues.comp measurable_fst))))
  have htest := (hband measurable_snd).inter ((hsiteBand hleft).union (hsiteBand hright.neg))
  have hzero : Measurable (fun _ : Param × ℝ ↦ (0 : ℝ)) := measurable_const
  have hpositive := (measurableSet_lt hzero hleft).inter
    ((measurableSet_lt hzero hright).inter (hlaw.inter htest))
  exact hsites.inter hpositive

private theorem measurableSet_volume_rankMidpointWitnesses_pos {Param : Type*}
    [MeasurableSpace Param] {sites : Set (Param × ℝ)} (hsites : MeasurableSet sites)
    {values : Param × ℝ → ℝ} (hvalues : Measurable values) :
    MeasurableSet {param : Param | 0 < volume (rankMidpointWitnesses
      {point | (param, point) ∈ sites} (fun point ↦ values (param, point)))} := by
  let competing := fun param : Param × ℝ ↦
    competingSites {point | (param.1, point) ∈ sites} (fun point ↦ values (param.1, point))
      (values param)
  let left := fun param ↦ (leftCompetingRadius (competing param)).toReal
  let right := fun param ↦ (competingRadius (competing param)).toReal
  have hcompete {offset : (Param × ℝ) × ℝ → ℝ} (hoffset : Measurable offset) :
      MeasurableSet {entry | offset entry ∈ competing entry.1} := by
    have hpair : Measurable (fun entry : (Param × ℝ) × ℝ ↦ (entry.1.1, offset entry)) :=
      measurable_fst.fst.prodMk hoffset
    exact (hsites.preimage hpair).inter
      (measurableSet_eq_fun (hvalues.comp hpair) (hvalues.comp measurable_fst)).compl
  let leftSites : Set ((Param × ℝ) × ℝ) := {entry | -entry.2 ∈ competing entry.1}
  let rightSites : Set ((Param × ℝ) × ℝ) := {entry | entry.2 ∈ competing entry.1}
  have hleftSites : MeasurableSet leftSites := hcompete measurable_snd.neg
  have hrightSites : MeasurableSet rightSites := hcompete measurable_snd
  have hleft : Measurable left := ENNReal.measurable_toReal.comp
    (measurable_competingRadius (sites := leftSites) hleftSites)
  have hright : Measurable right := ENNReal.measurable_toReal.comp
    (measurable_competingRadius (sites := rightSites) hrightSites)
  have htest := measurableSet_rankMidpointWitness_test hsites hvalues hleft hright
  have hmeasure := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) htest
  change Measurable (fun param : Param ↦ volume (rankMidpointWitnesses
    {point | (param, point) ∈ sites} (fun point ↦ values (param, point)))) at hmeasure
  exact measurableSet_lt measurable_const hmeasure

private theorem zero_mem_rankMidpointRecipients_iff {sites : Set ℝ} {values : ℝ → ℝ} :
    0 ∈ rankMidpointRecipients sites values ↔ 0 < volume (rankMidpointWitnesses sites values) := by
  constructor
  · rintro ⟨lower, upper, value, hl, hu, hband, hpos, hsource⟩
    simp only [mul_zero, zero_sub] at hsource
    have hzero : (0 : ℝ) ∈ Ioo lower upper := by
      rcases hsource with hsource | hsource
      · exact ⟨by linarith [hsource.2.1], by linarith [hsource.2.1, hsource.2.2]⟩
      · exact ⟨by linarith [hsource.2.1, hsource.2.2], by linarith [hsource.2.2]⟩
    let competing := competingSites sites values value
    let negation := Homeomorph.neg ℝ
    have hneg : MeasurePreserving negation volume volume := Measure.measurePreserving_neg volume
    have hleft : leftCompetingRadius competing = ENNReal.ofReal (-lower) := by
      refine competingRadius_eq_of_mem_support (neg_pos.mpr hzero.1) ?_ ?_
      · apply (mem_support_restrict_preimage_iff negation hneg).mpr
        change -(-lower) ∈ (volume.restrict competing).support
        simpa only [neg_neg] using hl
      · intro point hpoint hmem
        have hnegMem := (mem_support_restrict_preimage_iff negation hneg).mp hmem
        change -point ∈ (volume.restrict competing).support at hnegMem
        exact hband (show -point ∈ Ioo lower upper from
          ⟨by linarith [hpoint.2], by linarith [hpoint.1, hzero.2]⟩) hnegMem
    have hright : competingRadius competing = ENNReal.ofReal upper :=
      competingRadius_eq_of_mem_support hzero.2 hu (fun _ hpoint ↦
        hband ⟨hzero.1.trans hpoint.1, hpoint.2⟩)
    refine hpos.trans_le (measure_mono ?_)
    intro witness hwitness
    change witness ∈ sites ∧ _
    refine ⟨hwitness.1.1, ?_⟩
    dsimp only
    rw [hwitness.2, hleft, hright, ENNReal.toReal_ofReal (neg_nonneg.mpr hzero.1.le),
      ENNReal.toReal_ofReal hzero.2.le, neg_neg]
    exact ⟨neg_pos.mpr hzero.1, hzero.2, hpos, hwitness.1.2, hsource⟩
  · intro hpos
    have hnonempty : (rankMidpointWitnesses sites values).Nonempty := by
      contrapose! hpos
      rw [hpos, measure_empty]
    obtain ⟨witness, _, hleft, hright, hlaw, _, hsource⟩ := hnonempty
    let value := values witness
    let competing := competingSites sites values value
    let lower := -(leftCompetingRadius competing).toReal
    let upper := (competingRadius competing).toReal
    obtain ⟨_, hl, hu, hband⟩ := mem_Ioo_of_competingRadii hleft hright
    refine ⟨lower, upper, value, hl, hu, hband, hlaw, ?_⟩
    simpa only [mul_zero, zero_sub, lower, upper, neg_neg] using hsource

private theorem add_mem_rankMidpointRecipients {sites : Set ℝ} {values : ℝ → ℝ}
    {middle shift : ℝ}
    (hmem : middle ∈ rankMidpointRecipients ((· + shift) ⁻¹' sites)
      (fun point ↦ values (point + shift))) :
    middle + shift ∈ rankMidpointRecipients sites values := by
  obtain ⟨lower, upper, value, hl, hu, hband, hpos, hsource⟩ := hmem
  let frame := Homeomorph.addRight shift
  have hframe : MeasurePreserving frame volume volume := measurePreserving_add_right volume shift
  have hsupport := fun point : ℝ ↦ mem_support_restrict_preimage_iff frame hframe
    (sites := competingSites sites values value) (point := point)
  have htranslate (point : ℝ) : point + shift ∈ Ioo (lower + shift) (upper + shift) ↔
      point ∈ Ioo lower upper := by simp
  refine ⟨lower + shift, upper + shift, value, (hsupport lower).mp hl, (hsupport upper).mp hu,
    ?_, ?_, ?_⟩
  · intro point hpoint hmem
    have hshift : point - shift + shift = point := sub_add_cancel point shift
    have hpoint' : point - shift + shift ∈ Ioo (lower + shift) (upper + shift) :=
      by simpa only [hshift] using hpoint
    apply hband ((htranslate (point - shift)).mp hpoint')
    apply (hsupport (point - shift)).mpr
    change point - shift + shift ∈ (volume.restrict (competingSites sites values value)).support
    rwa [hshift]
  · rw [← measure_preimage_add_right volume shift
      {point ∈ sites ∩ Ioo (lower + shift) (upper + shift) | values point = value}]
    convert hpos using 2
    ext point
    exact and_congr (and_congr_right fun _ ↦ htranslate point) Iff.rfl
  · have hsourceShift (endpoint : ℝ)
        (h : 2 * middle - endpoint ∈ ((· + shift) ⁻¹' sites) ∩ Ioo lower upper) :
        2 * (middle + shift) - (endpoint + shift) ∈
          sites ∩ Ioo (lower + shift) (upper + shift) := by
      rw [show 2 * (middle + shift) - (endpoint + shift) = (2 * middle - endpoint) + shift by ring]
      exact ⟨h.1, (htranslate _).mpr h.2⟩
    exact hsource.imp (hsourceShift lower) (hsourceShift upper)

private theorem mem_rankMidpointRecipients_add_iff {sites : Set ℝ} {values : ℝ → ℝ}
    {middle shift : ℝ} :
    middle ∈ rankMidpointRecipients ((· + shift) ⁻¹' sites) (fun point ↦ values (point + shift)) ↔
      middle + shift ∈ rankMidpointRecipients sites values := by
  refine ⟨add_mem_rankMidpointRecipients, fun h ↦ ?_⟩
  have hsites : ((· + -shift) ⁻¹' ((· + shift) ⁻¹' sites)) = sites := by
    ext point
    simp only [mem_preimage, neg_add_cancel_right]
  have hvalues : (fun point ↦ values (point + -shift + shift)) = values := by
    funext point
    rw [neg_add_cancel_right]
  have hshift : middle + shift ∈ rankMidpointRecipients
      ((· + -shift) ⁻¹' ((· + shift) ⁻¹' sites)) (fun point ↦ values (point + -shift + shift)) := by
    rwa [hsites, hvalues]
  have hresult := add_mem_rankMidpointRecipients (sites := (· + shift) ⁻¹' sites)
    (values := fun point ↦ values (point + shift)) (shift := -shift) hshift
  rwa [add_neg_cancel_right] at hresult

private def rankMidpointRecipientsOnFlow {Phase : Type*} [AddCommGroup Phase]
    (flow : ℝ →+ Phase) (support : Set Phase) (rank : Phase → ℝ) : Set Phase :=
  {seed | 0 ∈ rankMidpointRecipients ((fun time ↦ seed + flow time) ⁻¹' support)
    (fun time ↦ rank (seed + flow time))}

private theorem measurableSet_rankMidpointRecipientsOnFlow {Phase : Type*} [AddCommGroup Phase]
    [MeasurableSpace Phase] [MeasurableAdd₂ Phase] {flow : ℝ →+ Phase} (hflow : Measurable flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {rank : Phase → ℝ}
    (hrank : Measurable rank) : MeasurableSet (rankMidpointRecipientsOnFlow flow support rank) := by
  have hline : Measurable (fun point : Phase × ℝ ↦ point.1 + flow point.2) :=
    measurable_fst.add (hflow.comp measurable_snd)
  convert measurableSet_volume_rankMidpointWitnesses_pos (hsupport.preimage hline)
    (hrank.comp hline) using 1
  ext seed
  exact zero_mem_rankMidpointRecipients_iff

private theorem preimage_rankMidpointRecipientsOnFlow {Phase : Type*} [AddCommGroup Phase]
    (flow : ℝ →+ Phase) (support : Set Phase) (rank : Phase → ℝ) (seed : Phase) :
    let line := fun time : ℝ ↦ seed + flow time
    line ⁻¹' rankMidpointRecipientsOnFlow flow support rank =
      rankMidpointRecipients (line ⁻¹' support) (rank ∘ line) := by
  ext time
  have heq (offset : ℝ) : seed + flow time + flow offset = seed + flow (offset + time) := by
    rw [add_comm offset time, map_add, add_assoc]
  change (0 ∈ rankMidpointRecipients ((fun offset ↦ seed + flow time + flow offset) ⁻¹' support)
      (fun offset ↦ rank (seed + flow time + flow offset))) ↔
    time ∈ rankMidpointRecipients ((fun offset ↦ seed + flow offset) ⁻¹' support)
      (fun offset ↦ rank (seed + flow offset))
  simpa only [heq, ← preimage_comp, Function.comp_def, zero_add] using
    (mem_rankMidpointRecipients_add_iff (sites := (fun offset ↦ seed + flow offset) ⁻¹' support)
      (values := fun offset ↦ rank (seed + flow offset)) (middle := 0) (shift := time))

private theorem measure_rank_atom_on_flow_le_rankMidpointRecipients {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {rank : Phase → ℝ}
    (hrank : Measurable rank)
    (hnoncommon : ¬ ∃ value : ℝ, ∀ᵐ phase ∂haar.restrict support, rank phase = value)
    (hreflection : ∀ᵐ seed ∂haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := seed + flow pair.1
      let middle := seed + flow pair.2
      let last := seed + flow (2 * pair.2 - pair.1)
      first ∈ support → middle ∈ support → last ∈ support →
        IsExtremalOrConstant (rank first) (rank middle) (rank last)) :
    haar {phase ∈ support | 0 < volume
      {offset | phase + flow offset ∈ support ∧ rank (phase + flow offset) = rank phase}} ≤
      haar (rankMidpointRecipientsOnFlow flow support rank ∩ supportᶜ) := by
  apply measure_rank_atom_on_flow_le_of_rankMidpointRecipients haar flow hflow hdense hsupport
    hrank hnoncommon hreflection
    (measurableSet_rankMidpointRecipientsOnFlow hflow.measurable hsupport hrank)
  exact Eventually.of_forall fun seed ↦
    (preimage_rankMidpointRecipientsOnFlow flow support rank seed).ge.eventuallySubset

theorem measure_rank_atom_on_flow_le_compl_of_ae_rank_reflection {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {rank : Phase → ℝ}
    (hrank : Measurable rank)
    (hnoncommon : ¬ ∃ value : ℝ, ∀ᵐ phase ∂haar.restrict support, rank phase = value)
    (hreflection : ∀ᵐ seed ∂haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := seed + flow pair.1
      let middle := seed + flow pair.2
      let last := seed + flow (2 * pair.2 - pair.1)
      first ∈ support → middle ∈ support → last ∈ support →
        IsExtremalOrConstant (rank first) (rank middle) (rank last)) :
    haar {phase ∈ support | 0 < volume
      {offset | phase + flow offset ∈ support ∧ rank (phase + flow offset) = rank phase}} ≤
      haar supportᶜ :=
  (measure_rank_atom_on_flow_le_rankMidpointRecipients haar flow hflow hdense hsupport hrank
    hnoncommon hreflection).trans (measure_mono inter_subset_right)

private theorem ae_rankMidpointRecipients_eq_compl_of_measure_le_rank_atom {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {rank : Phase → ℝ}
    (hrank : Measurable rank)
    (hnoncommon : ¬ ∃ value : ℝ, ∀ᵐ phase ∂haar.restrict support, rank phase = value)
    (hreflection : ∀ᵐ seed ∂haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := seed + flow pair.1
      let middle := seed + flow pair.2
      let last := seed + flow (2 * pair.2 - pair.1)
      first ∈ support → middle ∈ support → last ∈ support →
        IsExtremalOrConstant (rank first) (rank middle) (rank last))
    (hmass : haar supportᶜ ≤ haar {phase ∈ support | 0 < volume
      {offset | phase + flow offset ∈ support ∧ rank (phase + flow offset) = rank phase}}) :
    ∀ᵐ seed ∂haar,
      let line := fun time : ℝ ↦ seed + flow time
      rankMidpointRecipients (line ⁻¹' support) (rank ∘ line) =ᵐ[volume] (line ⁻¹' support)ᶜ := by
  let recipient := rankMidpointRecipientsOnFlow flow support rank
  have hrecipient : MeasurableSet recipient :=
    measurableSet_rankMidpointRecipientsOnFlow hflow.measurable hsupport hrank
  have hle := measure_rank_atom_on_flow_le_rankMidpointRecipients haar flow hflow hdense
    hsupport hrank hnoncommon hreflection
  have hfull : recipient ∩ supportᶜ =ᵐ[haar] supportᶜ :=
    ae_eq_of_subset_of_measure_ge inter_subset_right (hmass.trans hle)
      (hrecipient.inter hsupport.compl).nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [hreflection, ae_ae_flow_add haar hflow.measurable hfull] with seed hreflect hcover
  let line := fun time : ℝ ↦ seed + flow time
  have hline : Measurable line := measurable_const.add hflow.measurable
  have hsub := rankMidpointRecipients_ae_subset_compl (hsupport.preimage hline)
    (hrank.comp hline) hreflect
  refine hsub.antisymm ?_
  rw [← preimage_rankMidpointRecipientsOnFlow flow support rank seed]
  filter_upwards [hcover] with time htime hmem
  exact (htime.mpr hmem).1

private theorem ae_mem_support_of_mem {sites : Set ℝ} (hsites : MeasurableSet sites) :
    ∀ᵐ time ∂(volume : Measure ℝ), time ∈ sites → time ∈ (volume.restrict sites).support :=
  (ae_restrict_iff' hsites).mp Measure.support_mem_ae

private theorem ae_mem_rankMidpointRecipients_iff_of_mem_component_window {sites : Set ℝ}
    (hsites : MeasurableSet sites) {values : ℝ → ℝ} (hvalues : Measurable values)
    {lower upper value : ℝ}
    (hends : {lower, upper} ⊆ (volume.restrict (competingSites sites values value)).support)
    (hband : Ioo lower upper ⊆ (volume.restrict (competingSites sites values value)).supportᶜ)
    (hmass : 0 < volume {time ∈ sites ∩ Ioo lower upper | values time = value}) :
    let hull := (volume.restrict (sites ∩ Ioo lower upper)).support
    ∀ᵐ time ∂(volume : Measure ℝ),
      time ∈ Ioo ((lower + sInf hull) / 2) ((upper + sSup hull) / 2) →
      (time ∈ rankMidpointRecipients sites values ↔
        2 * time - lower ∈ sites ∩ Ioo lower upper ∨
        2 * time - upper ∈ sites ∩ Ioo lower upper) := by
  let competing := fun level ↦ (volume.restrict (competingSites sites values level)).support
  let band := fun index : ℝ × ℝ × ℝ ↦ Ioo index.2.1 index.2.2
  let hull := fun index ↦ (volume.restrict (sites ∩ band index)).support
  let components := {index : ℝ × ℝ × ℝ | index.2.1 < index.2.2 ∧
    {index.2.1, index.2.2} ⊆ competing index.1 ∧ band index ⊆ (competing index.1)ᶜ ∧
    0 < volume {time ∈ sites ∩ band index | values time = index.1}}
  let : Countable components := countable_rankComponents hvalues fun _ hindex ↦
    ⟨hindex.1, hindex.2.1 (by simp), hindex.2.1 (by simp), hindex.2.2.1,
      hindex.2.2.2.trans_le (measure_mono fun _ htime ↦ ⟨htime.1.1, htime.2⟩)⟩
  have hlt : lower < upper := by
    by_contra! hle
    simp [Ioo_eq_empty_of_le hle] at hmass
  let current : components := ⟨(value, lower, upper), hlt, hends, hband, hmass⟩
  have hconst (index : components) : ∀ᵐ time ∂volume.restrict (sites ∩ band index.1),
      values time = index.1.1 := by
    have hzero : volume (band index.1 ∩ competingSites sites values index.1.1) = 0 := by
      rw [← Measure.restrict_apply measurableSet_Ioo]
      exact measure_mono_null index.2.2.2.1 Measure.measure_compl_support
    apply (ae_restrict_iff' (hsites.inter measurableSet_Ioo)).mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with time htime hmem
    by_contra hne
    exact htime ⟨hmem.2, hmem.1, hne⟩
  obtain ⟨pivot, hpivotHull, hpivotBand⟩ := exists_mem_support_inter_of_measure_restrict_inter_pos
    (region := sites ∩ band current.1) (window := band current.1) measurableSet_Ioo
    (hmass.trans_le (measure_mono fun _ htime ↦ ⟨htime.1, htime.1.2⟩))
  have hn : (hull current.1).Nonempty := ⟨pivot, hpivotHull⟩
  have hdifferent {left right : components} (hne : left ≠ right) :
      left.1.2 ≠ right.1.2 ∨ left.1.1 ≠ right.1.1 := by
    by_contra! heq
    exact hne (Subtype.ext (Prod.ext heq.2 heq.1))
  have horder {left right : components} {first last : ℝ}
      (hne : left ≠ right) (hfirst : first ∈ band left.1 ∩ hull left.1)
      (hlast : last ∈ band right.1 ∩ hull right.1) (hbefore : first < last) :
      hull left.1 ⊆ Iic right.1.2.1 ∧ hull right.1 ⊆ Ici left.1.2.2 :=
    support_restrict_rank_components_ordered hsites hfirst hlast hbefore (hdifferent hne)
      left.2.2.2.1 right.2.2.2.1 left.2.2.1 right.2.2.1 (hconst left) (hconst right)
  have hseparate {index : components} (hne : index ≠ current) {point : ℝ}
      (hpoint : point ∈ band index.1 ∩ hull index.1) : point ≠ pivot := by
    rintro rfl
    rcases eq_or_ne index.1.1 current.1.1 with heq | hrank
    · have hleft : current.1.2.1 ∈ competing current.1.1 := current.2.2.1 (by simp)
      have hright : current.1.2.2 ∈ competing current.1.1 := current.2.2.1 (by simp)
      have hd := disjoint_Ioo_of_endpoints_mem index.2.2.2.1
        (by rw [heq]; exact current.2.2.2.1)
        (index.2.2.1 (by simp)) (index.2.2.1 (by simp))
        (heq ▸ hleft) (heq ▸ hright)
        ((hdifferent hne).resolve_right (not_not_intro heq))
      exact disjoint_left.mp hd hpoint.1 hpivotBand
    · exact current.2.2.2.1 hpivotBand
        (support_restrict_rank_component_subset_competing hsites (hconst index) hrank hpoint.2)
  have hinverse (index : components) (endpoint : ℝ) :
      ∀ᵐ time ∂(volume : Measure ℝ), 2 * time - endpoint ∈ sites ∩ band index.1 →
        2 * time - endpoint ∈ band index.1 ∩ hull index.1 := by
    have hmap := quasiMeasurePreserving_smul_add (volume : Measure ℝ)
      (by norm_num : (2 : ℝ) ≠ 0) (-endpoint)
    filter_upwards [hmap.ae (ae_mem_support_of_mem (hsites.inter
      (measurableSet_Ioo (a := index.1.2.1) (b := index.1.2.2))))] with time htime hmem
    exact ⟨hmem.2, htime hmem⟩
  have hall := ae_all_iff.mpr fun index : components ↦
    (hinverse index index.1.2.1).and (hinverse index index.1.2.2)
  filter_upwards [hall] with time htime hwindow
  constructor
  · rintro ⟨otherLower, otherUpper, otherValue, hotherLeft, hotherRight, hotherBand, hotherMass,
      hrecipient⟩
    have hotherLt : otherLower < otherUpper := by
      by_contra! hle
      simp [Ioo_eq_empty_of_le hle] at hotherMass
    let index : components := ⟨(otherValue, otherLower, otherUpper), hotherLt,
      by simpa only [insert_subset_iff, singleton_subset_iff] using
        And.intro hotherLeft hotherRight,
      hotherBand, hotherMass⟩
    suffices index = current by
      change 2 * time - index.1.2.1 ∈ sites ∩ band index.1 ∨
        2 * time - index.1.2.2 ∈ sites ∩ band index.1 at hrecipient
      rwa [this] at hrecipient
    by_contra hne
    have hnot {endTime : ℝ} (hendLeft : index.1.2.1 ≤ endTime) (hendRight : endTime ≤ index.1.2.2)
        (hmem : 2 * time - endTime ∈ band index.1 ∩ hull index.1) : False := by
      rcases lt_or_gt_of_ne (hseparate hne hmem) with hbefore | hafter
      · obtain ⟨hleft, hright⟩ := horder hne hmem ⟨hpivotBand, hpivotHull⟩ hbefore
        have hpoint : 2 * time - endTime ≤ lower := hleft hmem.2
        have hbound : index.1.2.2 ≤ sInf (hull current.1) := le_csInf hn fun _ h ↦ hright h
        linarith only [hwindow.1, hpoint, hbound, hendRight]
      · obtain ⟨hleft, hright⟩ := horder (Ne.symm hne) ⟨hpivotBand, hpivotHull⟩ hmem hafter
        have hpoint : upper ≤ 2 * time - endTime := hright hmem.2
        have hbound : sSup (hull current.1) ≤ index.1.2.1 := csSup_le hn fun _ h ↦ hleft h
        linarith only [hwindow.2, hpoint, hbound, hendLeft]
    rcases hrecipient with hleft | hright
    · exact hnot le_rfl hotherLt.le ((htime index).1 hleft)
    · exact hnot hotherLt.le le_rfl ((htime index).2 hright)
  · exact fun h ↦ ⟨lower, upper, value, hends (by simp), hends (by simp), hband, hmass, h⟩

private theorem ae_mem_rankComponent_window_iff {sites : Set ℝ} (hsites : MeasurableSet sites)
    {values : ℝ → ℝ} (hvalues : Measurable values) {lower upper value : ℝ}
    (hlt : lower < upper)
    (hends : {lower, upper} ⊆ (volume.restrict (competingSites sites values value)).support)
    (hband : Ioo lower upper ⊆ (volume.restrict (competingSites sites values value)).supportᶜ)
    (hmass : 0 < volume {time ∈ sites ∩ Ioo lower upper | values time = value})
    (hfull : rankMidpointRecipients sites values =ᵐ[volume] sitesᶜ) :
    let source := sites ∩ Ioo lower upper
    let hull := (volume.restrict source).support
    ∀ᵐ time ∂(volume : Measure ℝ),
      (time ∈ Ioo ((lower + sInf hull) / 2) ((upper + sSup hull) / 2) ↔
        time ∈ source ∨ 2 * time - lower ∈ source ∨ 2 * time - upper ∈ source) ∧
      (time ∈ source → 2 * time - lower ∉ source ∧ 2 * time - upper ∉ source) := by
  let source := sites ∩ Ioo lower upper
  let hull := (volume.restrict source).support
  let left := (lower + sInf hull) / 2
  let right := (upper + sSup hull) / 2
  have hsource : MeasurableSet source := hsites.inter measurableSet_Ioo
  have hhull : hull ⊆ Icc lower upper := by
    apply Measure.support_subset_of_isClosed isClosed_Icc
    exact (ae_restrict_iff' hsource).mpr (Eventually.of_forall fun _ h ↦ Ioo_subset_Icc_self h.2)
  have hn : hull.Nonempty := by
    obtain ⟨point, hpoint, _⟩ := exists_mem_support_inter_of_measure_restrict_inter_pos
      (region := source) (window := Ioo lower upper) measurableSet_Ioo
      (hmass.trans_le (measure_mono fun _ h ↦ ⟨h.1, h.1.2⟩))
    exact ⟨point, hpoint⟩
  have ha : lower ≤ sInf hull := le_csInf hn fun _ h ↦ (hhull h).1
  have hb : sSup hull ≤ upper := csSup_le hn fun _ h ↦ (hhull h).2
  have hhullBounds {point : ℝ} (hpoint : point ∈ hull) : sInf hull ≤ point ∧ point ≤ sSup hull :=
    ⟨csInf_le ⟨lower, fun _ h ↦ (hhull h).1⟩ hpoint,
      le_csSup ⟨upper, fun _ h ↦ (hhull h).2⟩ hpoint⟩
  have hnull (endpoint : ℝ) : ∀ᵐ time ∂(volume : Measure ℝ),
      2 * time - endpoint ∈ source → 2 * time - endpoint ∈ hull := by
    simpa only [smul_eq_mul, sub_eq_add_neg] using
      (quasiMeasurePreserving_smul_add (volume : Measure ℝ)
        (by norm_num : (2 : ℝ) ≠ 0) (-endpoint)).ae (ae_mem_support_of_mem hsource)
  have hboundary (endpoint : ℝ) : ∀ᵐ time ∂(volume : Measure ℝ), time ≠ endpoint :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton endpoint)
  filter_upwards [ae_mem_rankMidpointRecipients_iff_of_mem_component_window
    hsites hvalues hends hband hmass, hfull, ae_mem_support_of_mem hsource, hnull lower,
    hnull upper, hboundary left, hboundary right] with time hrec hcomp hh hleft hright hnl hnr
  have hmemRecipient (hmem : 2 * time - lower ∈ source ∨ 2 * time - upper ∈ source) :
      time ∈ rankMidpointRecipients sites values :=
    ⟨lower, upper, value, hends (by simp), hends (by simp), hband, hmass, hmem⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hwindow
    by_cases htime : time ∈ sites
    · have hwin : left < time ∧ time < right := hwindow
      dsimp only [left, right] at hwin
      left
      refine ⟨htime, ?_, ?_⟩
      · linarith only [hwin.1, ha]
      · linarith only [hwin.2, hb]
    · exact Or.inr ((hrec hwindow).mp (hcomp.mpr htime))
  · intro htime
    have hclosed : left ≤ time ∧ time ≤ right := by
      dsimp only [left, right]
      rcases htime with hmem | hmem | hmem
      · have hbounds := hhullBounds (hh hmem)
        constructor <;> linarith only [hbounds.1, hbounds.2, ha, hb]
      · have hbounds := hhullBounds (hleft hmem)
        constructor <;> linarith only [hbounds.1, hbounds.2, hlt]
      · have hbounds := hhullBounds (hright hmem)
        constructor <;> linarith only [hbounds.1, hbounds.2, hlt]
    exact ⟨lt_of_le_of_ne hclosed.1 (Ne.symm hnl), lt_of_le_of_ne hclosed.2 hnr⟩
  · exact fun htime ↦ ⟨fun hmem ↦ (hcomp.mp (hmemRecipient (Or.inl hmem))) htime.1,
      fun hmem ↦ (hcomp.mp (hmemRecipient (Or.inr hmem))) htime.1⟩

private theorem ae_rankComponent_normalized_doubling_eq {sites : Set ℝ}
    (hsites : MeasurableSet sites) {values : ℝ → ℝ} (hvalues : Measurable values)
    {lower upper value : ℝ} (hlt : lower < upper)
    (hends : {lower, upper} ⊆ (volume.restrict (competingSites sites values value)).support)
    (hband : Ioo lower upper ⊆ (volume.restrict (competingSites sites values value)).supportᶜ)
    (hmass : 0 < volume {time ∈ sites ∩ Ioo lower upper | values time = value})
    (hfull : rankMidpointRecipients sites values =ᵐ[volume] sitesᶜ) :
    let source := sites ∩ Ioo lower upper
    let hull := (volume.restrict source).support
    let frame := fun time : ℝ ↦ (upper - lower) * time + lower
    let left := (sInf hull - lower) / (2 * (upper - lower))
    let right := (upper + sSup hull - 2 * lower) / (2 * (upper - lower))
    let supported := (frame ⁻¹' source).indicator (fun _ ↦ (1 : ℝ))
    0 ≤ left ∧ right ≤ 1 ∧ 1 / 2 < right - left ∧
      ∀ᵐ time ∂volume.restrict (Ioo (0 : ℝ) 1),
        supported time + supported (if time < 1 / 2 then 2 * time else 2 * time - 1) =
          (Ioo left right).indicator (fun _ ↦ (1 : ℝ)) time := by
  classical
  let source := sites ∩ Ioo lower upper
  let hull := (volume.restrict source).support
  let width := upper - lower
  let frame := fun time : ℝ ↦ width * time + lower
  let left := (sInf hull - lower) / (2 * width)
  let right := (upper + sSup hull - 2 * lower) / (2 * width)
  let normalized := frame ⁻¹' source
  have hwidth : 0 < width := sub_pos.mpr hlt
  have hdenom : 0 < 2 * width := by positivity
  have hsource : MeasurableSet source := hsites.inter measurableSet_Ioo
  have hhull : hull ⊆ Icc lower upper := by
    apply Measure.support_subset_of_isClosed isClosed_Icc
    exact (ae_restrict_iff' hsource).mpr (Eventually.of_forall fun _ h ↦ Ioo_subset_Icc_self h.2)
  have hpos : 0 < volume source := hmass.trans_le (measure_mono fun _ h ↦ h.1)
  have hne : hull.Nonempty := by
    obtain ⟨point, hpoint, _⟩ := exists_mem_support_inter_of_measure_restrict_inter_pos
      (region := source) (window := Ioo lower upper) measurableSet_Ioo
      (hmass.trans_le (measure_mono fun _ h ↦ ⟨h.1, h.1.2⟩))
    exact ⟨point, hpoint⟩
  have hlow : BddBelow hull := ⟨lower, fun _ h ↦ (hhull h).1⟩
  have hupp : BddAbove hull := ⟨upper, fun _ h ↦ (hhull h).2⟩
  have hstrict : sInf hull < sSup hull := by
    by_contra! hle
    apply hpos.ne'
    have hsingle : source ≤ᵐ[volume] ({sInf hull} : Set ℝ) := by
      filter_upwards [ae_mem_support_of_mem hsource] with point hpoint hmem
      exact ((le_csSup hupp (hpoint hmem)).trans hle).antisymm (csInf_le hlow (hpoint hmem))
    exact le_antisymm ((measure_mono_ae hsingle).trans_eq (measure_singleton _)) bot_le
  have ha : lower ≤ sInf hull := le_csInf hne fun _ h ↦ (hhull h).1
  have hleftBound : 0 ≤ left := div_nonneg (sub_nonneg.mpr ha) hdenom.le
  have hrightBound : right ≤ 1 := by
    apply (div_le_iff₀ hdenom).2
    have hb : sSup hull ≤ upper := csSup_le hne fun _ h ↦ (hhull h).2
    dsimp only [width]
    linarith only [hb]
  have hspan : 1 / 2 < right - left := by
    rw [show right - left = (upper - lower + (sSup hull - sInf hull)) / (2 * width) by
      dsimp only [left, right]
      rw [← sub_div]
      congr 1
      ring]
    apply (lt_div_iff₀ hdenom).2
    dsimp only [width]
    linarith only [hstrict]
  refine ⟨hleftBound, hrightBound, hspan, ?_⟩
  have hmap : QuasiMeasurePreserving frame volume volume :=
    quasiMeasurePreserving_smul_add (volume : Measure ℝ) hwidth.ne' lower
  have hscaled {time : ℝ} :
      frame time ∈ Ioo ((lower + sInf hull) / 2) ((upper + sSup hull) / 2) ↔
        time ∈ Ioo left right := by
    constructor
    · rintro ⟨hleft, hright⟩
      refine ⟨(div_lt_iff₀ hdenom).2 ?_, (lt_div_iff₀ hdenom).2 ?_⟩
      · change (lower + sInf hull) / 2 < width * time + lower at hleft
        rw [mul_comm time]
        linarith only [hleft]
      · change width * time + lower < (upper + sSup hull) / 2 at hright
        rw [mul_comm time]
        linarith only [hright]
    · rintro ⟨hleft, hright⟩
      have hleft' := (div_lt_iff₀ hdenom).1 hleft
      have hright' := (lt_div_iff₀ hdenom).1 hright
      rw [mul_comm time] at hleft' hright'
      constructor
      · change (lower + sInf hull) / 2 < width * time + lower
        linarith only [hleft']
      · change width * time + lower < (upper + sSup hull) / 2
        linarith only [hright']
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  have hevent := ae_mem_rankComponent_window_iff hsites hvalues hlt hends hband hmass hfull
  filter_upwards [hmap.ae hevent] with time htime _
  let double := if time < 1 / 2 then 2 * time else 2 * time - 1
  have hdouble : double ∈ normalized ↔
      2 * frame time - lower ∈ source ∨ 2 * frame time - upper ∈ source := by
    by_cases hltHalf : time < 1 / 2
    · have heq : frame double = 2 * frame time - lower := by
        simp only [double, ite_eq_left hltHalf, frame]
        ring
      have hout : 2 * frame time - upper ∉ source := by
        have hmul := mul_lt_mul_of_pos_left hltHalf (show 0 < 2 * width by positivity)
        intro hmem
        have hlow : lower < 2 * frame time - upper := hmem.2.1
        dsimp [frame, width] at hlow hmul
        linarith only [hlow, hmul]
      change frame double ∈ source ↔ _
      rw [heq, or_iff_left hout]
    · have heq : frame double = 2 * frame time - upper := by
        simp only [double, ite_eq_right hltHalf, frame, width]
        ring
      have hout : 2 * frame time - lower ∉ source := by
        have hmul := mul_le_mul_of_nonneg_left (le_of_not_gt hltHalf) hdenom.le
        intro hmem
        have hupp : 2 * frame time - lower < upper := hmem.2.2
        dsimp [frame, width] at hupp hmul
        linarith only [hupp, hmul]
      change frame double ∈ source ↔ _
      rw [heq, or_iff_right hout]
  have hequiv : time ∈ Ioo left right ↔ time ∈ normalized ∨ double ∈ normalized :=
    hscaled.symm.trans (htime.1.trans (or_congr Iff.rfl hdouble.symm))
  have hdisjoint (hmem : time ∈ normalized) : double ∉ normalized :=
    fun hother ↦ (hdouble.mp hother).elim (htime.2 hmem).1 (htime.2 hmem).2
  change normalized.indicator (fun _ ↦ (1 : ℝ)) time +
    normalized.indicator (fun _ ↦ (1 : ℝ)) double =
      (Ioo left right).indicator (fun _ ↦ (1 : ℝ)) time
  by_cases hfirst : time ∈ normalized
  · simp [hfirst, hdisjoint hfirst, hequiv.mpr (Or.inl hfirst)]
  · by_cases hsecond : double ∈ normalized
    · simp [hfirst, hsecond, hequiv.mpr (Or.inr hsecond)]
    · have hout : time ∉ Ioo left right := fun h ↦ (hequiv.mp h).elim hfirst hsecond
      simp [hfirst, hsecond, hout]

private theorem not_ae_indicator_add_double_eq_one {source : Set ℝ}
    (hsource : MeasurableSet source) :
    ¬ ∀ᵐ time ∂volume.restrict (Ioo (0 : ℝ) 1),
      source.indicator (fun _ ↦ (1 : ℝ)) time +
        source.indicator (fun _ ↦ (1 : ℝ)) (if time < 1 / 2 then 2 * time else 2 * time - 1) =
          1 := by
  classical
  intro heq
  let Circle := AddCircle (1 : ℝ)
  let repr : Circle → ℝ := fun phase ↦ AddCircle.equivIoc (1 : ℝ) 0 phase
  let arc := repr ⁻¹' source
  let double : Circle → Circle := fun phase ↦ 2 • phase
  have harc : MeasurableSet arc := hsource.preimage (measurable_subtype_coe.comp
    (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable)
  have hpres : MeasurePreserving ((↑) : ℝ → Circle) (volume.restrict (Ioo 0 1)) volume := by
    have hset : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1 : ℝ))] with time htime
      exact ⟨fun hmem ↦ ⟨hmem.1, hmem.2.le⟩,
        fun hmem ↦ ⟨hmem.1, lt_of_le_of_ne hmem.2 htime⟩⟩
    rw [Measure.restrict_congr_set hset]
    simpa only [zero_add] using AddCircle.measurePreserving_mk (1 : ℝ) 0
  have hdouble : MeasurePreserving double (volume : Measure Circle) volume :=
    (AddCircle.ergodic_nsmul (T := (1 : ℝ)) (by decide : 1 < (2 : ℕ))).toMeasurePreserving
  have hflip : ∀ᵐ phase ∂(volume : Measure Circle), double phase ∈ arc ↔ phase ∉ arc := by
    rw [← hpres.map_eq]
    refine (ae_map_iff hpres.aemeasurable
      ((harc.preimage hdouble.measurable).iff harc.compl)).mpr ?_
    simp only [ae_restrict_iff' measurableSet_Ioo] at heq ⊢
    filter_upwards [heq, measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1 / 2 : ℝ))]
      with time htime hne hmem
    let next := if time < 1 / 2 then 2 * time else 2 * time - 1
    have hnext : next ∈ Ioo (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [show next = 2 * time by exact ite_eq_left hlt]
        exact ⟨by linarith only [hmem.1], by linarith only [hlt]⟩
      · rw [show next = 2 * time - 1 by exact ite_eq_right (not_lt_of_gt hgt)]
        exact ⟨by linarith only [hgt], by linarith only [hmem.2]⟩
    have hrepr {point : ℝ} (hpoint : point ∈ Ioo (0 : ℝ) 1) : repr (point : Circle) = point :=
      AddCircle.equivIoc_coe_of_mem (a := 0) (p := (1 : ℝ))
        (by simpa only [zero_add] using Ioo_subset_Ioc_self hpoint)
    have hcast : (next : Circle) = double (time : Circle) := by
      change (next : AddCircle (1 : ℝ)) = 2 • (time : AddCircle (1 : ℝ))
      have hmul : ((2 * time : ℝ) : AddCircle (1 : ℝ)) = 2 • (time : AddCircle (1 : ℝ)) := by
        simpa only [nsmul_eq_mul, Nat.cast_ofNat] using
          (AddCircle.coe_nsmul (p := (1 : ℝ)) (n := 2) (x := time))
      by_cases hlt : time < 1 / 2
      · simpa only [next, ite_eq_left hlt] using hmul
      · dsimp only [next]
        rw [ite_eq_right hlt, AddCircle.coe_sub, AddCircle.coe_period, sub_zero, hmul]
    change repr (double (time : Circle)) ∈ source ↔ repr (time : Circle) ∉ source
    rw [← hcast, hrepr hnext, hrepr hmem]
    have hsum := htime hmem
    change source.indicator (fun _ ↦ (1 : ℝ)) time +
      source.indicator (fun _ ↦ (1 : ℝ)) next = 1 at hsum
    by_cases hfirst : time ∈ source <;> by_cases hsecond : next ∈ source
    · norm_num [hfirst, hsecond] at hsum
    · simp [hfirst, hsecond]
    · simp [hfirst, hsecond]
    · norm_num [hfirst, hsecond] at hsum
  have hfour : (fun phase : Circle ↦ 4 • phase) ⁻¹' arc =ᵐ[volume] arc := by
    filter_upwards [hflip, hdouble.quasiMeasurePreserving.ae hflip] with phase hphase hnext
    change (4 • phase ∈ arc) ↔ (phase ∈ arc)
    rw [show (4 : ℕ) • phase = double (double phase) by
      change (2 * 2 : ℕ) • phase = 2 • (2 • phase)
      rw [mul_smul]]
    exact hnext.trans (not_congr hphase) |>.trans not_not
  have hergodic := AddCircle.ergodic_nsmul (T := (1 : ℝ)) (by decide : 1 < (4 : ℕ))
  have hfalse : ∀ᵐ _ : Circle ∂volume, False := by
    rcases hergodic.toPreErgodic.ae_mem_or_ae_notMem harc.nullMeasurableSet hfour with h | h
    · filter_upwards [h, hdouble.quasiMeasurePreserving.ae h, hflip] with phase hphase hd hf
      exact (hf.mp hd) hphase
    · filter_upwards [h, hdouble.quasiMeasurePreserving.ae h, hflip] with phase hphase hd hf
      exact hd (hf.mpr hphase)
  exact hfalse.exists.choose_spec

private theorem ae_rankComponent_normalized_doubling_eq_on_flow {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {rank : Phase → ℝ}
    (hrank : Measurable rank)
    (hnoncommon : ¬ ∃ value : ℝ, ∀ᵐ phase ∂haar.restrict support, rank phase = value)
    (hreflection : ∀ᵐ seed ∂haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := seed + flow pair.1
      let middle := seed + flow pair.2
      let last := seed + flow (2 * pair.2 - pair.1)
      first ∈ support → middle ∈ support → last ∈ support →
        IsExtremalOrConstant (rank first) (rank middle) (rank last))
    (hmass : haar supportᶜ ≤ haar {phase ∈ support | 0 < volume
      {offset | phase + flow offset ∈ support ∧ rank (phase + flow offset) = rank phase}}) :
    ∀ᵐ seed ∂haar, ∀ lower upper value : ℝ,
      let line := fun time : ℝ ↦ seed + flow time
      let sites := line ⁻¹' support
      let competing := (volume.restrict (competingSites sites (rank ∘ line) value)).support
      let source := sites ∩ Ioo lower upper
      let hull := (volume.restrict source).support
      let frame := fun time : ℝ ↦ (upper - lower) * time + lower
      let left := (sInf hull - lower) / (2 * (upper - lower))
      let right := (upper + sSup hull - 2 * lower) / (2 * (upper - lower))
      let supported := (frame ⁻¹' source).indicator (fun _ ↦ (1 : ℝ))
      lower < upper → {lower, upper} ⊆ competing → Ioo lower upper ⊆ competingᶜ →
      0 < volume {time ∈ source | rank (line time) = value} →
      0 ≤ left ∧ right ≤ 1 ∧ 1 / 2 < right - left ∧
        right - left < 1 ∧
        ∀ᵐ time ∂volume.restrict (Ioo (0 : ℝ) 1),
          supported time + supported (if time < 1 / 2 then 2 * time else 2 * time - 1) =
            (Ioo left right).indicator (fun _ ↦ (1 : ℝ)) time := by
  filter_upwards [ae_rankMidpointRecipients_eq_compl_of_measure_le_rank_atom haar flow hflow hdense
    hsupport hrank hnoncommon hreflection hmass] with seed hseed
  intro lower upper value line sites competing source hull frame left right supported
    hlt hends hband hpositive
  have hline : Measurable (fun time : ℝ ↦ seed + flow time) :=
    measurable_const.add hflow.measurable
  obtain ⟨hleft, hright, hspan, heq⟩ := ae_rankComponent_normalized_doubling_eq
    (hsupport.preimage hline) (hrank.comp hline) hlt hends hband hpositive hseed
  change 0 ≤ left at hleft
  change right ≤ 1 at hright
  refine ⟨hleft, hright, hspan, ?_, heq⟩
  by_contra! hle
  have hstart : left = 0 := by linarith only [hleft, hright, hle]
  have hend : right = 1 := by linarith only [hleft, hright, hle]
  have hsource : MeasurableSet (frame ⁻¹' source) :=
    ((hsupport.preimage hline).inter measurableSet_Ioo).preimage (by
      dsimp only [frame]
      fun_prop)
  apply not_ae_indicator_add_double_eq_one hsource
  filter_upwards [heq, ae_restrict_mem measurableSet_Ioo] with time htime hmem
  change supported time + supported (if time < 1 / 2 then 2 * time else 2 * time - 1) =
    (Ioo left right).indicator (fun _ ↦ (1 : ℝ)) time at htime
  rwa [hstart, hend, indicator_of_mem hmem] at htime

private theorem ae_rankComponent_eq_middle_third_on_flow {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {rank : Phase → ℝ}
    (hrank : Measurable rank)
    (hnoncommon : ¬ ∃ value : ℝ, ∀ᵐ phase ∂haar.restrict support, rank phase = value)
    (hreflection : ∀ᵐ seed ∂haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := seed + flow pair.1
      let middle := seed + flow pair.2
      let last := seed + flow (2 * pair.2 - pair.1)
      first ∈ support → middle ∈ support → last ∈ support →
        IsExtremalOrConstant (rank first) (rank middle) (rank last))
    (hmass : haar supportᶜ ≤ haar {phase ∈ support | 0 < volume
      {offset | phase + flow offset ∈ support ∧ rank (phase + flow offset) = rank phase}}) :
    ∀ᵐ seed ∂haar, ∀ lower upper value : ℝ,
      let line := fun time : ℝ ↦ seed + flow time
      let sites := line ⁻¹' support
      let competing := (volume.restrict (competingSites sites (rank ∘ line) value)).support
      let source := sites ∩ Ioo lower upper
      let width := (upper - lower) / 3
      lower < upper → {lower, upper} ⊆ competing → Ioo lower upper ⊆ competingᶜ →
      0 < volume {time ∈ source | rank (line time) = value} →
      source =ᵐ[volume] Ioo (lower + width) (upper - width) := by
  filter_upwards [ae_rankComponent_normalized_doubling_eq_on_flow haar flow hflow hdense
    hsupport hrank hnoncommon hreflection hmass] with seed hseed
  intro lower upper value line sites competing source width hlt hends hband hpos
  obtain ⟨hleft, hright, hwide, hnarrow, hdoubling⟩ := hseed lower upper value hlt hends hband hpos
  let scale := upper - lower
  let frame := fun time : ℝ ↦ scale * time + lower
  have hscale : 0 < scale := sub_pos.mpr hlt
  have hsub : frame ⁻¹' source ⊆ Ioo (0 : ℝ) 1 := by
    intro time htime
    have hlo : 0 < scale * time := by
      have hmem : lower < scale * time + lower := htime.2.1
      linarith only [hmem]
    have hhi : scale * time < scale * 1 := by
      have hmem : scale * time + lower < upper := htime.2.2
      rw [mul_one]
      dsimp only [scale]
      linarith only [hmem]
    constructor
    · by_contra! htime
      exact (not_le_of_gt hlo) (mul_nonpos_of_nonneg_of_nonpos hscale.le htime)
    · by_contra! htime
      have hnonneg := mul_nonneg hscale.le (sub_nonneg.mpr htime)
      nlinarith only [hnonneg, hhi]
  obtain ⟨_, _, hsource⟩ := eq_middle_third_of_ae_indicator_add_double_eq hsub
    hleft hright hwide hnarrow hdoubling
  have hinverse : QuasiMeasurePreserving
      (fun time : ℝ ↦ (time - lower) / scale) volume volume := by
    convert quasiMeasurePreserving_smul_add (volume : Measure ℝ)
      (inv_ne_zero hscale.ne') (-(scale⁻¹ * lower)) using 1
    funext time
    rw [div_eq_mul_inv, smul_eq_mul]
    ring
  filter_upwards [hinverse.ae hsource] with time htime
  have hframe : frame ((time - lower) / scale) = time := by
    dsimp only [frame]
    field_simp
    ring
  change (frame ((time - lower) / scale) ∈ source) ↔
    ((time - lower) / scale ∈ Ioo (1 / 3 : ℝ) (2 / 3)) at htime
  rw [hframe] at htime
  apply htime.trans
  rw [mem_Ioo, mem_Ioo, lt_div_iff₀ hscale, div_lt_iff₀ hscale]
  dsimp only [scale, width]
  constructor <;> intro h <;> exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private theorem exists_adjacent_middleThirds {Index : Type*} {essential : Set ℝ}
    {start width : Index → ℝ} (hwidth : ∀ index, 0 < width index)
    (horder : ∀ ⦃left right⦄, left ≠ right →
      (start left + width left ≤ start right - width right ∧
        start left + 2 * width left ≤ start right) ∨
      (start right + width right ≤ start left - width left ∧
        start right + 2 * width right ≤ start left))
    (hboundary : ∀ index, start index - width index ∈ essential ∧
      start index + 2 * width index ∈ essential)
    (hgap : ∀ index, Ioo (start index - width index) (start index) ⊆ essentialᶜ ∧
      Ioo (start index + width index) (start index + 2 * width index) ⊆ essentialᶜ)
    (hcover : ∀ᵐ time ∂(volume : Measure ℝ), time ∉ essential → ∃ index,
      time ∈ Ioo (start index - width index / 2) (start index) ∨
      time ∈ Ioo (start index + width index) (start index + 3 * width index / 2))
    (index : Index) :
    (∃ previous, start previous = start index - 2 * width index ∧
      width previous = width index) ∧
    (∃ next, start next = start index + 2 * width index ∧ width next = width index) := by
  have hchoose {lower upper : ℝ} (hlt : lower < upper) : ∃ time ∈ Ioo lower upper,
      time ∉ essential → ∃ other,
        time ∈ Ioo (start other - width other / 2) (start other) ∨
        time ∈ Ioo (start other + width other) (start other + 3 * width other / 2) := by
    have : NeBot (ae ((volume : Measure ℝ).restrict (Ioo lower upper))) :=
      ae_restrict_neBot.mpr (by simpa [Real.volume_Ioo] using hlt)
    obtain ⟨time, htime, hgood⟩ :=
      (ae_restrict_mem (measurableSet_Ioo (a := lower) (b := upper)) |>.and
        (ae_restrict_of_ae hcover)).exists
    exact ⟨time, htime, hgood⟩
  have hpos := hwidth index
  constructor
  · obtain ⟨time, ht, htime⟩ := hchoose (show start index - width index <
        start index - width index / 2 by linarith only [hpos])
    obtain ⟨other, hother⟩ := htime ((hgap index).1
      ⟨ht.1, by linarith only [ht.2, hpos]⟩)
    have hposOther := hwidth other
    have hne : other ≠ index := by
      rintro rfl
      rcases hother with hind | hind <;> linarith [hind.1, ht.2]
    rcases horder hne with hbefore | hafter
    · have hrecipient : time ∈ Ioo (start other + width other)
          (start other + 3 * width other / 2) := by
        refine hother.resolve_left fun hbad ↦ ?_
        linarith only [hbad.2, hbefore.1, ht.1, hposOther]
      have hright : start other + 2 * width other = start index := by
        by_contra hneRight
        exact (hgap index).1
          ⟨by linarith only [hrecipient.2, ht.1, hposOther],
            lt_of_le_of_ne hbefore.2 hneRight⟩ (hboundary other).2
      have hleft : start other + width other = start index - width index := by
        by_contra hneLeft
        exact (hgap other).2
          ⟨lt_of_le_of_ne hbefore.1 hneLeft, by linarith only [hright, hpos]⟩
          (hboundary index).1
      exact ⟨other, by linarith only [hleft, hright], by linarith only [hleft, hright]⟩
    · exfalso
      rcases hother with hind | hind <;> linarith only [hind.1, hafter.1, ht.2, hpos, hposOther]
  · obtain ⟨time, ht, htime⟩ := hchoose (show start index + 3 * width index / 2 <
        start index + 2 * width index by linarith only [hpos])
    obtain ⟨other, hother⟩ := htime ((hgap index).2
      ⟨by linarith only [ht.1, hpos], ht.2⟩)
    have hposOther := hwidth other
    have hne : other ≠ index := by
      rintro rfl
      rcases hother with hind | hind <;> linarith [hind.2, ht.1]
    rcases horder hne with hbefore | hafter
    · exfalso
      rcases hother with hind | hind <;> linarith only [hind.2, hbefore.2, ht.1, hpos, hposOther]
    · have hrecipient : time ∈ Ioo (start other - width other / 2) (start other) := by
        refine hother.resolve_right fun hbad ↦ ?_
        linarith only [hbad.1, hafter.2, ht.2, hposOther]
      have hleft : start other - width other = start index + width index := by
        by_contra hneLeft
        exact (hgap index).2
          ⟨lt_of_le_of_ne hafter.1 (Ne.symm hneLeft),
            by linarith only [hrecipient.1, ht.2, hposOther]⟩ (hboundary other).1
      have hright : start other = start index + 2 * width index := by
        by_contra hneRight
        exact (hgap other).1
          ⟨by linarith only [hleft, hpos], lt_of_le_of_ne hafter.2 (Ne.symm hneRight)⟩
          (hboundary index).2
      exact ⟨other, hright, by linarith only [hleft, hright]⟩

private theorem ae_eq_iUnion_Ioo_of_rankComponents_middleThirds {sites : Set ℝ}
    (hsites : MeasurableSet sites) {values : ℝ → ℝ} (hvalues : Measurable values)
    (hsaturation : rankMidpointRecipients sites values =ᵐ[volume] sitesᶜ)
    (hpos : volume sitesᶜ ≠ 0)
    (hthird : ∀ lower upper value : ℝ,
      let competing := (volume.restrict (competingSites sites values value)).support
      let source := sites ∩ Ioo lower upper
      let width := (upper - lower) / 3
      lower < upper → {lower, upper} ⊆ competing → Ioo lower upper ⊆ competingᶜ →
      0 < volume {time ∈ source | values time = value} →
      source =ᵐ[volume] Ioo (lower + width) (upper - width)) :
    ∃ origin width : ℝ, 0 < width ∧ sites =ᵐ[volume]
      ⋃ index : ℤ, Ioo (origin + index * (2 * width)) (origin + index * (2 * width) + width) := by
  let competing := fun value ↦ (volume.restrict (competingSites sites values value)).support
  let components := {index : ℝ × ℝ × ℝ | index.2.1 < index.2.2 ∧
    {index.2.1, index.2.2} ⊆ competing index.1 ∧ Ioo index.2.1 index.2.2 ⊆ (competing index.1)ᶜ ∧
    0 < volume {time ∈ sites ∩ Ioo index.2.1 index.2.2 | values time = index.1}}
  let : Countable components := countable_rankComponents hvalues fun _ hindex ↦
    ⟨hindex.1, hindex.2.1 (by simp), hindex.2.1 (by simp), hindex.2.2.1,
      hindex.2.2.2.trans_le (measure_mono fun _ htime ↦ ⟨htime.1.1, htime.2⟩)⟩
  let lower (index : components) := index.1.2.1
  let upper (index : components) := index.1.2.2
  let width (index : components) := (upper index - lower index) / 3
  let start (index : components) := lower index + width index
  let band (index : components) := Ioo (lower index) (upper index)
  let essential := (volume.restrict sites).support
  have hw (index : components) : 0 < width index := div_pos (sub_pos.mpr index.2.1) (by norm_num)
  have hl (index : components) : lower index = start index - width index := by dsimp [start]; ring
  have hu (index : components) : upper index = start index + 2 * width index := by
    dsimp [start, width]; ring
  have hshape (index : components) : sites ∩ band index =ᵐ[volume]
      Ioo (start index) (start index + width index) := by
    have heq : upper index - width index = start index + width index := by linarith [hu index]
    rw [← heq]
    exact hthird (lower index) (upper index) index.1.1 index.2.1 index.2.2.1
      index.2.2.2.1 index.2.2.2.2
  have hboundary (index : components) : start index - width index ∈ essential ∧
      start index + 2 * width index ∈ essential := by
    rw [← hl, ← hu]
    have hsub : competing index.1.1 ⊆ essential :=
      Measure.support_mono (Measure.restrict_mono_set _ fun _ hmem ↦ hmem.1)
    exact ⟨hsub (index.2.2.1 (by simp [lower])), hsub (index.2.2.1 (by simp [upper]))⟩
  have hgap (index : components) : Ioo (start index - width index) (start index) ⊆ essentialᶜ ∧
      Ioo (start index + width index) (start index + 2 * width index) ⊆ essentialᶜ := by
    rw [← hl, ← hu]
    have hnull {left right : ℝ} (hsub : Ioo left right ⊆ band index)
        (hdisj : Disjoint (Ioo left right) (Ioo (start index) (start index + width index))) :
        Ioo left right ⊆ essentialᶜ := by
      apply Measure.subset_compl_support_of_isOpen isOpen_Ioo
      rw [Measure.restrict_apply measurableSet_Ioo]
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hshape index] with time htime hmem
      exact disjoint_left.mp hdisj hmem.1 (htime.mp ⟨hmem.2, hsub hmem.1⟩)
    have hp := hw index
    have hlow := hl index
    have hhigh := hu index
    exact ⟨hnull (fun _ h ↦ ⟨h.1, by linarith [h.2]⟩)
      (disjoint_left.mpr fun _ hfirst hsecond ↦ hfirst.2.not_ge hsecond.1.le),
      hnull (fun _ h ↦ ⟨by linarith [h.1], h.2⟩)
      (disjoint_left.mpr fun _ hfirst hsecond ↦ hfirst.1.not_ge hsecond.2.le)⟩
  have hconst (index : components) : ∀ᵐ time ∂volume.restrict (sites ∩ band index),
      values time = index.1.1 := by
    have hzero : volume (band index ∩ competingSites sites values index.1.1) = 0 := by
      rw [← Measure.restrict_apply measurableSet_Ioo]
      exact measure_mono_null index.2.2.2.1 Measure.measure_compl_support
    apply (ae_restrict_iff' (hsites.inter measurableSet_Ioo)).mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with time htime hmem
    by_contra hne
    exact htime ⟨hmem.2, hmem.1, hne⟩
  have hhull (index : components) :
      (volume.restrict (sites ∩ band index)).support =
        Icc (start index) (start index + width index) := by
    rw [Measure.restrict_congr_set (hshape index), ← closure_Ioo (by linarith [hw index])]
    apply Subset.antisymm (Measure.support_restrict_subset.trans inter_subset_left)
    apply closure_minimal _ Measure.isClosed_support
    intro time htime
    exact Measure.interior_inter_support (by rwa [isOpen_Ioo.interior_eq, Measure.support_eq_univ,
      inter_univ])
  have hpivot (index : components) : start index ∈ band index ∩
      (volume.restrict (sites ∩ band index)).support := by
    rw [hhull]
    refine ⟨⟨?_, ?_⟩, le_rfl, by linarith [hw index]⟩
    · linarith [hl index, hw index]
    · linarith [hu index, hw index]
  have horder ⦃left right : components⦄ (hne : left ≠ right) :
      (start left + width left ≤ start right - width right ∧
        start left + 2 * width left ≤ start right) ∨
      (start right + width right ≤ start left - width left ∧
        start right + 2 * width right ≤ start left) := by
    have hdifferent : left.1.2 ≠ right.1.2 ∨ left.1.1 ≠ right.1.1 := by
      by_contra! hsame
      exact hne (Subtype.ext (Prod.ext hsame.2 hsame.1))
    have hordered {first last : components} (hneq : first.1.2 ≠ last.1.2 ∨ first.1.1 ≠ last.1.1)
        (hbefore : start first < start last) : start first + width first ≤ start last - width last ∧
          start first + 2 * width first ≤ start last := by
      obtain ⟨hleft, hright⟩ := support_restrict_rank_components_ordered hsites
        (hpivot first) (hpivot last) hbefore hneq first.2.2.2.1 last.2.2.2.1
        first.2.2.1 last.2.2.1 (hconst first) (hconst last)
      change (volume.restrict (sites ∩ band first)).support ⊆ Iic (lower last) at hleft
      change (volume.restrict (sites ∩ band last)).support ⊆ Ici (upper first) at hright
      rw [hhull, hl] at hleft
      rw [hhull, hu] at hright
      exact ⟨hleft ⟨by linarith [hw first], le_rfl⟩, hright ⟨le_rfl, by linarith [hw last]⟩⟩
    rcases lt_trichotomy (start left) (start right) with hlt | heq | hgt
    · exact Or.inl (hordered hdifferent hlt)
    · exfalso
      rcases eq_or_ne left.1.1 right.1.1 with hsame | hrank
      · have hd := disjoint_Ioo_of_endpoints_mem left.2.2.2.1
          (by rw [hsame]; exact right.2.2.2.1)
          (left.2.2.1 (by simp)) (left.2.2.1 (by simp))
          (hsame ▸ right.2.2.1 (by simp)) (hsame ▸ right.2.2.1 (by simp))
          (hdifferent.resolve_right fun h ↦ h hsame)
        exact disjoint_left.mp hd (hpivot left).1 (heq ▸ (hpivot right).1)
      · exact right.2.2.2.1 (hpivot right).1
          (support_restrict_rank_component_subset_competing hsites (hconst left) hrank
            (heq ▸ (hpivot left).2))
    · exact Or.inr (hordered (hdifferent.imp Ne.symm Ne.symm) hgt)
  have hinverse (index : components) (endpoint : ℝ) : ∀ᵐ time ∂(volume : Measure ℝ),
      2 * time - endpoint ∈ sites ∩ band index →
      2 * time - endpoint ∈ Ioo (start index) (start index + width index) := by
    have hmap := quasiMeasurePreserving_smul_add (volume : Measure ℝ)
      (by norm_num : (2 : ℝ) ≠ 0) (-endpoint)
    filter_upwards [hmap.ae (hshape index)] with time htime hmem
    exact htime.mp hmem
  have hinverses := ae_all_iff.mpr fun index : components ↦
    (hinverse index (lower index)).and (hinverse index (upper index))
  have hwitness {time : ℝ} (htime : time ∈ rankMidpointRecipients sites values) :
      ∃ index : components, 2 * time - lower index ∈ sites ∩ band index ∨
        2 * time - upper index ∈ sites ∩ band index := by
    obtain ⟨left, right, value, hleft, hright, hband, hmass, hmem⟩ := htime
    have hlt : left < right := hmem.elim (fun h ↦ h.2.1.trans h.2.2) (fun h ↦ h.2.1.trans h.2.2)
    have hends : {left, right} ⊆ competing value := by
      simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hleft hright
    exact ⟨⟨(value, left, right), hlt, hends, hband, hmass⟩, hmem⟩
  have hcover : ∀ᵐ time ∂(volume : Measure ℝ), time ∉ essential → ∃ index : components,
      time ∈ Ioo (start index - width index / 2) (start index) ∨
      time ∈ Ioo (start index + width index) (start index + 3 * width index / 2) := by
    filter_upwards [hsaturation, hinverses, ae_mem_support_of_mem hsites] with time hs hi ht hnot
    obtain ⟨index, hindex⟩ := hwitness (hs.mpr (fun hmem ↦ hnot (ht hmem)))
    refine ⟨index, ?_⟩
    rcases hindex with hleft | hright
    · obtain ⟨hlo, hhi⟩ := (hi index).1 hleft
      exact Or.inl ⟨by linarith [hl index], by linarith [hl index]⟩
    · obtain ⟨hlo, hhi⟩ := (hi index).2 hright
      exact Or.inr ⟨by linarith [hu index], by linarith [hu index]⟩
  have : NeBot (ae ((volume : Measure ℝ).restrict sitesᶜ)) := ae_restrict_neBot.mpr hpos
  obtain ⟨time, htime, hsat⟩ := (ae_restrict_mem hsites.compl |>.and
    (ae_restrict_of_ae hsaturation)).exists
  obtain ⟨initial, _⟩ := hwitness (hsat.mpr htime)
  let origin := start initial
  let tileWidth := width initial
  have hpositive : 0 < tileWidth := hw initial
  refine ⟨origin, tileWidth, hpositive, ?_⟩
  have hall (index : ℤ) : ∃ window : components,
      start window = origin + index * (2 * tileWidth) ∧ width window = tileWidth := by
    refine Int.inductionOn' (motive := fun index ↦ ∃ window : components,
      start window = origin + index * (2 * tileWidth) ∧ width window = tileWidth) index 0 ?_ ?_ ?_
    · exact ⟨initial, by simp [origin], rfl⟩
    · intro index _ ih
      obtain ⟨window, hstart, hwidth⟩ := ih
      obtain ⟨next, hnext, hnextWidth⟩ :=
        (exists_adjacent_middleThirds hw horder hboundary hgap hcover window).2
      exact ⟨next, by rw [hnext, hstart, hwidth, Int.cast_add, Int.cast_one]; ring,
        hnextWidth.trans hwidth⟩
    · intro index _ ih
      obtain ⟨window, hstart, hwidth⟩ := ih
      obtain ⟨prev, hprev, hprevWidth⟩ :=
        (exists_adjacent_middleThirds hw horder hboundary hgap hcover window).1
      exact ⟨prev, by rw [hprev, hstart, hwidth, Int.cast_sub, Int.cast_one]; ring,
        hprevWidth.trans hwidth⟩
  filter_upwards [ae_all_iff.mpr hshape] with time htime
  constructor
  · intro hmem
    let index := ⌊(time - origin) / (2 * tileWidth)⌋
    have hperiod : 0 < 2 * tileWidth := by positivity
    have hlow := (le_div_iff₀ hperiod).mp (Int.floor_le ((time - origin) / (2 * tileWidth)))
    have hhigh := (div_lt_iff₀ hperiod).mp
      (Int.lt_floor_add_one ((time - origin) / (2 * tileWidth)))
    obtain ⟨window, hstart, hwidth⟩ := hall index
    have hwindow : time ∈ band window := by
      change time ∈ Ioo (lower window) (upper window)
      rw [hl, hu, hstart, hwidth]
      exact ⟨by linarith only [hlow, hpositive], by linarith only [hhigh]⟩
    have hin := (htime window).mp ⟨hmem, hwindow⟩
    exact mem_iUnion.mpr ⟨index, by simpa only [hstart, hwidth] using hin⟩
  · intro hmem
    obtain ⟨index, hindex⟩ := mem_iUnion.mp hmem
    obtain ⟨window, hstart, hwidth⟩ := hall index
    exact ((htime window).mpr (by simpa only [hstart, hwidth] using hindex)).1

private theorem ae_eq_iUnion_Ioo_on_flow_of_measure_le_rank_atom {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {rank : Phase → ℝ}
    (hrank : Measurable rank)
    (hnoncommon : ¬ ∃ value : ℝ, ∀ᵐ phase ∂haar.restrict support, rank phase = value)
    (hreflection : ∀ᵐ seed ∂haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := seed + flow pair.1
      let middle := seed + flow pair.2
      let last := seed + flow (2 * pair.2 - pair.1)
      first ∈ support → middle ∈ support → last ∈ support →
        IsExtremalOrConstant (rank first) (rank middle) (rank last))
    (hpos : 0 < haar supportᶜ)
    (hmass : haar supportᶜ ≤ haar {phase ∈ support | 0 < volume
      {offset | phase + flow offset ∈ support ∧ rank (phase + flow offset) = rank phase}}) :
    ∀ᵐ seed ∂haar, ∃ origin width : ℝ, 0 < width ∧
      (fun time ↦ seed + flow time) ⁻¹' support =ᵐ[volume]
        ⋃ index : ℤ, Ioo (origin + index * (2 * width)) (origin + index * (2 * width) + width) := by
  filter_upwards [ae_rankMidpointRecipients_eq_compl_of_measure_le_rank_atom haar flow hflow hdense
    hsupport hrank hnoncommon hreflection hmass,
    ae_rankComponent_eq_middle_third_on_flow haar flow hflow hdense hsupport hrank hnoncommon
      hreflection hmass,
    ae_measure_pos_Ioi_inter_preimage_add_flow haar flow hflow hdense hsupport.compl hpos]
    with seed hsat hthird hvisit
  exact ae_eq_iUnion_Ioo_of_rankComponents_middleThirds (hsupport.preimage (by fun_prop))
    (hrank.comp (by fun_prop)) hsat
    (ne_of_gt ((hvisit 0).trans_le (measure_mono inter_subset_right))) hthird

private theorem ae_eq_rank_atom_of_ae_line_rank_atom {Phase : Type*}
    [AddCommGroup Phase] [MeasurableSpace Phase] [MeasurableAdd₂ Phase]
    (haar : Measure Phase) [IsProbabilityMeasure haar] [haar.IsAddRightInvariant]
    (flow : ℝ →+ Phase) (hflow : Measurable flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {rank : Phase → ℝ}
    (hrank : Measurable rank)
    (hatomic : ∀ᵐ seed ∂haar, ∀ᵐ time ∂volume.restrict ((fun time ↦ seed + flow time) ⁻¹' support),
      0 < volume {point | seed + flow point ∈ support ∧
        rank (seed + flow point) = rank (seed + flow time)}) :
    {phase ∈ support | 0 < volume {offset | phase + flow offset ∈ support ∧
      rank (phase + flow offset) = rank phase}} =ᵐ[haar] support := by
  let level (phase : Phase) := {offset | phase + flow offset ∈ support ∧
    rank (phase + flow offset) = rank phase}
  let atomic := {phase ∈ support | 0 < volume (level phase)}
  have hlevel (phase : Phase) :
      {offset ∈ (univ : Set ℝ) | phase + flow offset ∈ support ∧
        (rank (phase + flow offset), rank phase) ∈ {pair : ℝ × ℝ | pair.1 = pair.2}} =
        level phase :=
    ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
  have hpositive : MeasurableSet {phase | 0 < volume (level phase)} := by
    simpa only [hlevel] using measurableSet_measure_preimage_flow_rank_pos hflow hsupport hrank
      MeasurableSet.univ (measurableSet_eq_fun (f := Prod.fst) (g := Prod.snd)
        measurable_fst measurable_snd)
  have hatom : MeasurableSet atomic := hsupport.inter hpositive
  let good := {pair : Phase × ℝ | pair.1 + flow pair.2 ∈ support →
    pair.1 + flow pair.2 ∈ atomic}
  have hshift : Measurable (fun pair : Phase × ℝ ↦ pair.1 + flow pair.2) :=
    measurable_fst.add (hflow.comp measurable_snd)
  have hgood : MeasurableSet good := (hsupport.preimage hshift).imp (hatom.preimage hshift)
  have hae : ∀ᵐ pair ∂haar.prod (volume : Measure ℝ), pair ∈ good := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hgood).mpr
    filter_upwards [hatomic] with seed hseed
    let line : ℝ → Phase := fun time ↦ seed + flow time
    have hline : Measurable line := measurable_const.add hflow
    filter_upwards [(ae_restrict_iff' (hsupport.preimage hline)).mp hseed] with time ht
    intro hmem
    refine ⟨hmem, ?_⟩
    let levelOnLine := {point | line point ∈ support ∧ rank (line point) = rank (line time)}
    have hlevelOnLine : MeasurableSet levelOnLine := (hsupport.preimage hline).inter
      (measurableSet_eq_fun (hrank.comp hline) measurable_const)
    have hpre : (fun offset : ℝ ↦ offset + time) ⁻¹' levelOnLine = level (line time) := by
      ext offset
      simp only [levelOnLine, level, line, mem_preimage, mem_ofPred_eq, map_add,
        add_comm offset time, add_assoc]
    change 0 < volume (level (line time))
    rw [← hpre,
      (measurePreserving_add_right volume time).measure_preimage hlevelOnLine.nullMeasurableSet]
    exact ht hmem
  obtain ⟨time, ht⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae)).exists
  change atomic =ᵐ[haar] support
  filter_upwards [(measurePreserving_add_right haar (-flow time)).quasiMeasurePreserving.ae ht]
    with phase hphase
  change (phase + -flow time + flow time ∈ support →
    phase + -flow time + flow time ∈ atomic) at hphase
  rw [add_assoc, neg_add_cancel, add_zero] at hphase
  exact ⟨fun hmem ↦ hmem.1, hphase⟩

private theorem measure_le_half_of_measure_le_compl {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {region : Set α} (hregion : MeasurableSet region)
    (hmass : μ region ≤ μ regionᶜ) : μ region ≤ 1 / 2 := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).mpr
  rw [mul_two, ← prob_add_prob_compl (μ := μ) hregion]
  exact add_le_add le_rfl hmass

private def alternatingTiles (origin width : ℝ) : Set ℝ :=
  ⋃ index : ℤ, Ioo (origin + index * (2 * width)) (origin + index * (2 * width) + width)

private theorem add_int_mul_mem_alternatingTiles (origin width time : ℝ) (shift : ℤ) :
    time + shift * (2 * width) ∈ alternatingTiles origin width ↔
      time ∈ alternatingTiles origin width := by
  simp only [alternatingTiles, mem_iUnion, mem_Ioo]
  constructor
  · rintro ⟨index, hleft, hright⟩
    refine ⟨index - shift, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨index, hleft, hright⟩
    refine ⟨index + shift, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem notMem_alternatingTiles_of_mem_gap {origin width time : ℝ} (hw : 0 < width)
    (ht : time ∈ Ioo (origin + width) (origin + 2 * width)) :
    time ∉ alternatingTiles origin width := by
  simp only [alternatingTiles, mem_iUnion, mem_Ioo]
  rintro ⟨index, hleft, hright⟩
  rcases le_or_gt index 0 with hindex | hindex
  · have hmul := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hindex : (index : ℝ) ≤ 0)
      (show 0 ≤ 2 * width by positivity)
    linarith [ht.1]
  · have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ (index : ℝ) by exact_mod_cast hindex)
      (show 0 ≤ 2 * width by positivity)
    linarith [ht.2]

private theorem ae_mem_alternatingTiles_Ioo_length_le {origin width lower upper : ℝ}
    (hw : 0 < width) (hu : lower < upper)
    (hinside : ∀ᵐ time ∂volume.restrict (Ioo lower upper),
      time ∈ alternatingTiles origin width) : upper - lower ≤ width := by
  have hhit : ∃ time ∈ Ioo lower upper, time ∈ alternatingTiles origin width := by
    let : NeZero (volume.restrict (Ioo lower upper) : Measure ℝ) :=
      ⟨fun hzero ↦ by
        have hnull := Measure.restrict_eq_zero.mp hzero
        rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hnull
        exact hu.not_ge hnull⟩
    exact ((ae_restrict_mem measurableSet_Ioo).and hinside).exists
  obtain ⟨time, htime, htile⟩ := hhit
  obtain ⟨index, hindex⟩ := mem_iUnion.mp htile
  let left := origin + (index : ℝ) * (2 * width)
  have htime' : time ∈ Ioo left (left + width) := hindex
  have hgapRight : Disjoint (Ioo (left + width) (left + 2 * width))
      (alternatingTiles origin width) := by
    refine disjoint_left.mpr fun point hpoint hmem ↦ ?_
    have hmem' : point - (index : ℝ) * (2 * width) ∈ alternatingTiles origin width :=
      (add_int_mul_mem_alternatingTiles origin width _ index).mp (by simpa using hmem)
    exact notMem_alternatingTiles_of_mem_gap hw
      ⟨by linarith [hpoint.1], by linarith [hpoint.2]⟩ hmem'
  have hgapLeft : Disjoint (Ioo (left - width) left) (alternatingTiles origin width) := by
    refine disjoint_left.mpr fun point hpoint hmem ↦ ?_
    have hmem' := (add_int_mul_mem_alternatingTiles origin width point 1).mpr hmem
    simp only [Int.cast_one, one_mul] at hmem'
    exact disjoint_left.mp hgapRight
      (show point + 2 * width ∈ Ioo (left + width) (left + 2 * width) from
        ⟨by linarith [hpoint.1], by linarith [hpoint.2]⟩) hmem'
  have hexclude {lo hi : ℝ} (hsub : Ioo lo hi ⊆ Ioo lower upper)
      (hdisjoint : Disjoint (Ioo lo hi) (alternatingTiles origin width)) : hi ≤ lo := by
    have hnull : volume (Ioo lo hi) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hinside] with point hpoint hmem
      exact disjoint_left.mp hdisjoint hmem (hpoint (hsub hmem))
    simpa only [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] using hnull
  have hlow : left ≤ lower := by
    by_contra! hbad
    have hle := hexclude (show Ioo (max lower (left - width)) left ⊆ Ioo lower upper from
      fun _ h ↦ ⟨(le_max_left _ _).trans_lt h.1, h.2.trans (htime'.1.trans htime.2)⟩)
      (hgapLeft.mono_left (Ioo_subset_Ioo (le_max_right _ _) le_rfl))
    exact (not_le.mpr (max_lt hbad (by linarith))) hle
  have hhigh : upper ≤ left + width := by
    by_contra! hbad
    have hle := hexclude (show Ioo (left + width) (min upper (left + 2 * width)) ⊆
        Ioo lower upper from fun _ h ↦
      ⟨(htime.1.trans htime'.2).trans h.1, h.2.trans_le (min_le_left _ _)⟩)
      (hgapRight.mono_left (Ioo_subset_Ioo le_rfl (min_le_right _ _)))
    exact (not_le.mpr (lt_min hbad (by linarith))) hle
  linarith

private theorem ae_period_alternatingTiles_iff {origin width : ℝ} (hw : 0 < width)
    (shift : ℝ) :
    (∀ᵐ time ∂(volume : Measure ℝ),
      time + shift ∈ alternatingTiles origin width ↔ time ∈ alternatingTiles origin width) ↔
      (shift : AddCircle (2 * width)) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · intro hperiod
    have hsmall {delta : ℝ} (hpos : 0 < delta) (hle : delta ≤ width)
        (hdelta : ∀ᵐ time ∂(volume : Measure ℝ), time + delta ∈ alternatingTiles origin width ↔
          time ∈ alternatingTiles origin width) : False := by
      have hnull : volume (Ioo (origin + width - delta) (origin + width)) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hdelta] with time ht htime
        have hmem : time ∈ alternatingTiles origin width := by
          apply mem_iUnion.mpr
          refine ⟨0, ?_⟩
          simp only [Int.cast_zero, zero_mul, add_zero]
          exact ⟨by linarith [htime.1], htime.2⟩
        exact notMem_alternatingTiles_of_mem_gap hw
          ⟨by linarith [htime.1], by linarith [htime.2]⟩ (ht.mpr hmem)
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hnull
      linarith
    let index := ⌊shift / (2 * width)⌋
    let delta := shift - (index : ℝ) * (2 * width)
    have hnonneg : 0 ≤ delta := by
      have h := (le_div_iff₀ (show 0 < 2 * width by positivity)).mp
        (Int.floor_le (shift / (2 * width)))
      exact sub_nonneg.mpr h
    have hlt : delta < 2 * width := by
      have h := (div_lt_iff₀ (show 0 < 2 * width by positivity)).mp
        (Int.lt_floor_add_one (shift / (2 * width)))
      dsimp [delta, index] at *
      linarith
    have hdelta : ∀ᵐ time ∂(volume : Measure ℝ), time + delta ∈ alternatingTiles origin width ↔
        time ∈ alternatingTiles origin width := by
      filter_upwards [hperiod] with time ht
      rw [← add_int_mul_mem_alternatingTiles origin width (time + delta) index]
      simpa only [delta, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] using ht
    refine ⟨index, ?_⟩
    rw [zsmul_eq_mul]
    suffices delta = 0 by exact sub_eq_zero.mp this |>.symm
    by_contra hne
    have hpos := lt_of_le_of_ne hnonneg (Ne.symm hne)
    rcases le_or_gt delta width with hle | hgt
    · exact hsmall hpos hle hdelta
    · refine hsmall (sub_pos.mpr hlt) (by linarith) ?_
      have hp := measurePreserving_add_right volume (2 * width - delta)
      filter_upwards [hp.quasiMeasurePreserving.ae
        hdelta] with time ht
      change time + (2 * width - delta) + delta ∈ alternatingTiles origin width ↔ _ at ht
      rw [add_assoc, sub_add_cancel] at ht
      simpa only [Int.cast_one, one_mul] using
        ((add_int_mul_mem_alternatingTiles origin width time 1).symm.trans (by
          simpa only [Int.cast_one, one_mul] using ht)).symm
  · rintro ⟨index, rfl⟩
    exact Eventually.of_forall fun time ↦ by
      simpa only [zsmul_eq_mul] using add_int_mul_mem_alternatingTiles origin width time index

private theorem ae_of_ae_ae_flow_add {Phase : Type*} [AddCommGroup Phase]
    [MeasurableSpace Phase] [MeasurableAdd₂ Phase] (haar : Measure Phase)
    [IsProbabilityMeasure haar] [haar.IsAddRightInvariant] {path : ℝ → Phase}
    (hpath : Measurable path) {region : Set Phase} (hregion : MeasurableSet region)
    (hline : ∀ᵐ seed ∂haar, ∀ᵐ time ∂(volume : Measure ℝ), seed + path time ∈ region) :
    ∀ᵐ phase ∂haar, phase ∈ region := by
  have hprod : ∀ᵐ pair ∂haar.prod (volume : Measure ℝ), pair.1 + path pair.2 ∈ region :=
    (Measure.ae_prod_iff_ae_ae (hregion.preimage (measurable_fst.add
      (hpath.comp measurable_snd)))).mpr hline
  obtain ⟨time, htime⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)).exists
  filter_upwards [(measurePreserving_add_right haar (-path time)).quasiMeasurePreserving.ae htime]
    with phase hphase
  change phase + -path time + path time ∈ region at hphase
  simpa only [neg_add_cancel_right] using hphase

private theorem ae_pos_preimage_add_flow_iff {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {region : Set Phase} (hregion : MeasurableSet region) :
    ∀ᵐ seed ∂haar, 0 < volume ((fun time ↦ seed + flow time) ⁻¹' region) ↔ 0 < haar region := by
  by_cases hpos : 0 < haar region
  · filter_upwards [ae_measure_pos_Ioi_inter_preimage_add_flow haar flow hflow hdense hregion
      hpos] with seed hseed
    exact iff_of_true ((hseed 0).trans_le (measure_mono inter_subset_right)) hpos
  · have hnull := nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    filter_upwards [ae_ae_flow_add haar hflow.measurable (measure_eq_zero_iff_ae_notMem.mp hnull)]
      with seed hseed
    exact iff_of_false (by simpa only [not_lt, nonpos_iff_eq_zero, measure_eq_zero_iff_ae_notMem,
      mem_preimage] using hseed) hpos

private theorem exists_pos_ae_eq_alternatingTiles_fixedWidth {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support)
    (htiling : ∀ᵐ seed ∂haar, ∃ origin width : ℝ, 0 < width ∧
      (fun time ↦ seed + flow time) ⁻¹' support =ᵐ[volume] alternatingTiles origin width) :
    ∃ width : ℝ, 0 < width ∧ ∀ᵐ seed ∂haar, ∃ origin : ℝ,
      (fun time ↦ seed + flow time) ⁻¹' support =ᵐ[volume] alternatingTiles origin width := by
  let window (length : ℚ) := (volume : Measure ℝ).restrict (Ioo 0 (length : ℝ))
  let test (length : ℚ) := {seed : Phase | window length
    ((fun time ↦ seed + flow time) ⁻¹' supportᶜ) = 0}
  have htest (length : ℚ) : MeasurableSet (test length) :=
    measurableSet_eq_fun (measurable_measure_prodMk_left (ν := window length)
      (hsupport.compl.preimage (show Measurable (fun pair : Phase × ℝ ↦ pair.1 + flow pair.2)
        from measurable_fst.add (hflow.measurable.comp measurable_snd)))) measurable_const
  have htest_iff (length : ℚ) (seed : Phase) : seed ∈ test length ↔
      ∀ᵐ time ∂window length, seed + flow time ∈ support := by
    change window length ((fun time ↦ seed + flow time) ⁻¹' supportᶜ) = 0 ↔ _
    simp only [measure_eq_zero_iff_ae_notMem, mem_preimage, mem_compl_iff, not_not]
  have hcompare {seed : Phase} {origin width : ℝ} (hw : 0 < width)
      (hline : (fun time ↦ seed + flow time) ⁻¹' support =ᵐ[volume]
        alternatingTiles origin width)
      (htests : ∀ length : ℚ, 0 < volume ((fun start ↦ seed + flow start) ⁻¹' test length) ↔
        0 < haar (test length)) (length : ℚ) (hlen : 0 < (length : ℝ)) :
      ((length : ℝ) < width → 0 < haar (test length)) ∧
        (0 < haar (test length) → (length : ℝ) ≤ width) := by
    have hshift (start : ℝ) : ∀ᵐ time ∂window length,
        seed + flow start + flow time ∈ support ↔ time + start ∈ alternatingTiles origin width := by
      apply ae_restrict_of_ae
      filter_upwards [(measurePreserving_add_right volume start).quasiMeasurePreserving.ae hline]
        with time ht
      change (seed + flow (time + start) ∈ support) ↔ _ at ht
      rw [add_comm time start, map_add, ← add_assoc] at ht
      simpa only [add_comm start time] using ht
    constructor
    · intro hlt
      apply (htests length).mp
      refine (show 0 < volume (Ioo origin (origin + width - (length : ℝ))) by
        rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith).trans_le (measure_mono ?_)
      intro start hstart
      apply (htest_iff length _).mpr
      filter_upwards [hshift start, ae_restrict_mem (μ := volume) (s := Ioo 0 (length : ℝ))
        measurableSet_Ioo] with time htime hoffset
      apply htime.mpr
      refine mem_iUnion.mpr ⟨0, ?_⟩
      simp only [Int.cast_zero, zero_mul, add_zero]
      exact ⟨by linarith [hstart.1, hoffset.1], by linarith [hstart.2, hoffset.2]⟩
    · intro hpos
      obtain ⟨start, hstart⟩ := nonempty_of_measure_ne_zero ((htests length).mpr hpos).ne'
      have hinside : ∀ᵐ time ∂window length, time + start ∈ alternatingTiles origin width := by
        filter_upwards [hshift start, (htest_iff length _).mp hstart] with time ht hmem
        exact ht.mp hmem
      have hmove := (measurePreserving_add_right volume (-start)).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_Ioo).mp hinside)
      have hcontained : ∀ᵐ time ∂volume.restrict (Ioo start (start + (length : ℝ))),
          time ∈ alternatingTiles origin width := by
        apply (ae_restrict_iff' measurableSet_Ioo).mpr
        filter_upwards [hmove] with time ht hmem
        change time + -start ∈ Ioo (0 : ℝ) (length : ℝ) →
          time + -start + start ∈ alternatingTiles origin width at ht
        rw [neg_add_cancel_right] at ht
        exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hle := ae_mem_alternatingTiles_Ioo_length_le hw (by linarith) hcontained
      linarith
  have htests := ae_all_iff.mpr fun length : ℚ ↦
    ae_pos_preimage_add_flow_iff haar flow hflow hdense (htest length)
  obtain ⟨seed, ⟨origin, width, hw, hline⟩, hseed⟩ := (htiling.and htests).exists
  refine ⟨width, hw, ?_⟩
  filter_upwards [htiling, htests] with phase hphase hall
  obtain ⟨start, other, hother, hotherLine⟩ := hphase
  suffices other = width by exact ⟨start, this ▸ hotherLine⟩
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨length, hlo, hhi⟩ := exists_rat_btwn hlt
    exact (not_le.mpr hlo) ((hcompare hw hline hseed length (hw.trans hlo)).2
      ((hcompare hother hotherLine hall length (hw.trans hlo)).1 hhi))
  · by_contra! hlt
    obtain ⟨length, hlo, hhi⟩ := exists_rat_btwn hlt
    exact (not_le.mpr hlo) ((hcompare hother hotherLine hall length (hother.trans hlo)).2
      ((hcompare hw hline hseed length (hother.trans hlo)).1 hhi))

private theorem exists_character_of_ae_eq_alternatingTiles_fixedWidth {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [T2Space Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {width : ℝ} (hw : 0 < width)
    (htiling : ∀ᵐ seed ∂haar, ∃ origin : ℝ,
      (fun time ↦ seed + flow time) ⁻¹' support =ᵐ[volume] alternatingTiles origin width) :
    ∃ character : Phase →+ AddCircle (1 : ℝ), Continuous character ∧
      Function.Surjective character ∧ ∀ time : ℝ,
        character (flow time) = (((2 * width)⁻¹ * time : ℝ) : AddCircle (1 : ℝ)) := by
  let periods : AddSubgroup Phase :=
    { carrier := {shift | (fun phase ↦ phase + shift) ⁻¹' support =ᵐ[haar] support}
      zero_mem' := by
        change (fun phase : Phase ↦ phase + 0) ⁻¹' support =ᵐ[haar] support
        exact Eventually.of_forall fun phase ↦ by simp
      add_mem' := fun {first second} hfirst hsecond ↦ by
        change (fun phase ↦ phase + first) ⁻¹' support =ᵐ[haar] support at hfirst
        change (fun phase ↦ phase + second) ⁻¹' support =ᵐ[haar] support at hsecond
        change (fun phase ↦ phase + (first + second)) ⁻¹' support =ᵐ[haar] support
        filter_upwards [(measurePreserving_add_right haar first).quasiMeasurePreserving.ae hsecond,
          hfirst] with phase hs hf
        change (phase + first + second ∈ support) ↔ (phase + first ∈ support) at hs
        change (phase + first ∈ support) ↔ (phase ∈ support) at hf
        change (phase + (first + second) ∈ support) ↔ (phase ∈ support)
        rw [← add_assoc, hs, hf]
      neg_mem' := fun {shift} hshift ↦ by
        change (fun phase ↦ phase + shift) ⁻¹' support =ᵐ[haar] support at hshift
        change (fun phase ↦ phase + -shift) ⁻¹' support =ᵐ[haar] support
        have hp := (measurePreserving_add_right haar (-shift)).quasiMeasurePreserving.ae hshift
        filter_upwards [hp] with phase hp
        change (phase + -shift + shift ∈ support) ↔ (phase + -shift ∈ support) at hp
        rw [neg_add_cancel_right] at hp
        exact hp.symm }
  have hclosed : IsClosed (periods : Set Phase) := by
    let translate : C(Phase × Phase, Phase) := ⟨fun pair ↦ pair.2 + pair.1, by fun_prop⟩
    exact isClosed_setOfPred_preimage_ae_eq translate.curry.continuous
      (measurePreserving_add_right haar) support hsupport.nullMeasurableSet (measure_ne_top _ _)
  let : IsClosed (periods : Set Phase) := hclosed
  have hperiod (shift : ℝ) : flow shift ∈ periods ↔ (shift : AddCircle (2 * width)) = 0 := by
    let region := {phase | (phase + flow shift ∈ support) ↔ phase ∈ support}
    have hregion : MeasurableSet region := by
      let moved := (fun phase : Phase ↦ phase + flow shift) ⁻¹' support
      have hmoved : MeasurableSet moved := hsupport.preimage (measurable_id.add_const _)
      convert (hmoved.inter hsupport).union (hmoved.compl.inter hsupport.compl) using 1
      ext phase
      simp only [region, moved, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff,
        mem_preimage]
      tauto
    have hline {seed : Phase} {origin : ℝ}
        (hseed : (fun time ↦ seed + flow time) ⁻¹' support =ᵐ[volume]
          alternatingTiles origin width) :
        (∀ᵐ time ∂(volume : Measure ℝ), seed + flow time ∈ region) ↔
          (∀ᵐ time ∂(volume : Measure ℝ), time + shift ∈ alternatingTiles origin width ↔
            time ∈ alternatingTiles origin width) := by
      refine eventually_congr ?_
      filter_upwards [hseed,
        (measurePreserving_add_right volume shift).quasiMeasurePreserving.ae hseed]
        with time ht hs
      change (seed + flow time ∈ support) ↔ _ at ht
      change (seed + flow (time + shift) ∈ support) ↔ _ at hs
      change ((seed + flow time + flow shift ∈ support) ↔ seed + flow time ∈ support) ↔ _
      rw [add_assoc, ← map_add, ht, hs]
    constructor
    · intro hshift
      change (fun phase ↦ phase + flow shift) ⁻¹' support =ᵐ[haar] support at hshift
      have hmem : ∀ᵐ phase ∂haar, phase ∈ region := hshift
      obtain ⟨seed, ⟨origin, hseed⟩, hregionLine⟩ :=
        (htiling.and (ae_ae_flow_add haar hflow.measurable hmem)).exists
      exact (ae_period_alternatingTiles_iff (origin := origin) hw shift).mp
        ((hline hseed).mp hregionLine)
    · intro hshift
      change (fun phase ↦ phase + flow shift) ⁻¹' support =ᵐ[haar] support
      have hmem := ae_of_ae_ae_flow_add haar hflow.measurable hregion (by
        filter_upwards [htiling] with seed hseed
        obtain ⟨origin, hseed⟩ := hseed
        exact (hline hseed).mpr ((ae_period_alternatingTiles_iff (origin := origin) hw shift).mpr
          hshift))
      exact hmem
  let quotient := QuotientAddGroup.mk' periods
  let wrapped : AddCircle (2 * width) →+ Phase ⧸ periods :=
    QuotientAddGroup.lift _ (quotient.comp flow) fun shift hshift ↦
      (QuotientAddGroup.eq_zero_iff _).mpr
        ((hperiod shift).mpr ((QuotientAddGroup.eq_zero_iff _).mpr hshift))
  have hwrapped : Continuous wrapped := by
    have hq := QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * width))
    apply hq.continuous_iff.mpr
    exact QuotientAddGroup.continuous_mk.comp hflow
  have hwrappedZero (circle : AddCircle (2 * width)) (hc : wrapped circle = 0) : circle = 0 := by
    obtain ⟨time, rfl⟩ := QuotientAddGroup.mk_surjective circle
    exact (hperiod time).mp ((QuotientAddGroup.eq_zero_iff _).mp hc)
  have hwrappedInj : Function.Injective wrapped := by
    intro first second heq
    apply sub_eq_zero.mp (hwrappedZero (first - second) ?_)
    rw [map_sub, heq, sub_self]
  let : Fact (0 < 2 * width) := ⟨by positivity⟩
  have hwrappedSurj : Function.Surjective wrapped := by
    have hsurjQ : Function.Surjective quotient := QuotientAddGroup.mk_surjective
    have hdenseQuotient : DenseRange (quotient ∘ flow) :=
      hsurjQ.denseRange.comp hdense QuotientAddGroup.continuous_mk
    have hsubset : range (quotient ∘ flow) ⊆ range wrapped := by
      rintro _ ⟨time, rfl⟩
      exact ⟨(time : AddCircle (2 * width)), rfl⟩
    have hdenseWrapped : DenseRange wrapped := Dense.mono hsubset hdenseQuotient
    have hrepresentatives : ((↑) : ℝ → AddCircle (2 * width)) '' Icc 0 (2 * width) = univ := by
      simpa only [zero_add] using AddCircle.coe_image_Icc_eq (2 * width) (0 : ℝ)
    have hrange : range wrapped = quotient '' (flow '' Icc 0 (2 * width)) := by
      ext phase
      constructor
      · rintro ⟨circle, rfl⟩
        have hmem : circle ∈ ((↑) : ℝ → AddCircle (2 * width)) '' Icc 0 (2 * width) := by
          rw [hrepresentatives]
          trivial
        obtain ⟨time, htime, rfl⟩ := hmem
        exact ⟨flow time, ⟨time, htime, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨time, _, rfl⟩, rfl⟩
        exact ⟨(time : AddCircle (2 * width)), rfl⟩
    have hcompactPeriods : IsCompact (periods : Set Phase) := hclosed.isCompact
    have hclosedRange : IsClosed (range wrapped) := by
      rw [hrange]
      exact QuotientAddGroup.isClosedMap_coe hcompactPeriods _
        (isCompact_Icc.image hflow).isClosed
    intro phase
    have hmem := hdenseWrapped phase
    rwa [hclosedRange.closure_eq] at hmem
  let equiv := AddEquiv.ofBijective wrapped ⟨hwrappedInj, hwrappedSurj⟩
  have hequiv : Continuous equiv.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := equiv.toEquiv) hwrapped
  have hwidth : 2 * width ≠ 0 := by positivity
  let scale := AddCircle.equivAddCircle (2 * width) 1 hwidth one_ne_zero
  refine ⟨scale.toAddMonoidHom.comp (equiv.symm.toAddMonoidHom.comp quotient),
    (AddCircle.continuous_equivAddCircle (2 * width) 1 hwidth one_ne_zero).comp
      (hequiv.comp QuotientAddGroup.continuous_mk),
    scale.surjective.comp (equiv.symm.surjective.comp QuotientAddGroup.mk_surjective), ?_⟩
  intro time
  change scale (equiv.symm (equiv (time : AddCircle (2 * width)))) = _
  rw [AddEquiv.symm_apply_apply]
  simp only [scale, AddCircle.equivAddCircle_apply_mk, mul_one, mul_comm time]

private theorem ae_measure_inter_open_eq_zero_of_preimage_add_flow_eq_zero {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [SecondCountableTopology Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {region : Set Phase} (hregion : MeasurableSet region) :
    ∀ᵐ seed ∂haar, ∀ openSet : Set Phase, IsOpen openSet →
      volume ((fun time ↦ seed + flow time) ⁻¹' (region ∩ openSet)) = 0 →
        haar (region ∩ openSet) = 0 := by
  let basis := TopologicalSpace.countableBasis Phase
  have hbasis := TopologicalSpace.isBasis_countableBasis Phase
  have htests := ae_all_iff.mpr fun U : basis ↦ ae_pos_preimage_add_flow_iff haar flow hflow hdense
    (hregion.inter (hbasis.isOpen U.property).measurableSet)
  filter_upwards [htests] with seed hseed openSet hopen hnull
  obtain ⟨cover, hcover, heq⟩ := hbasis.open_eq_sUnion hopen
  have hcount := (TopologicalSpace.countable_countableBasis Phase).mono hcover
  let := hcount.to_subtype
  have hset : region ∩ openSet = ⋃ U : cover, region ∩ (U : Set Phase) := by
    rw [heq]
    ext phase
    simp only [mem_inter_iff, mem_sUnion, mem_iUnion, Subtype.exists]
    tauto
  rw [hset, measure_iUnion_null_iff]
  intro U
  have hsub : (U : Set Phase) ⊆ openSet := heq ▸ subset_sUnion_of_mem U.property
  have hz := measure_mono_null (μ := (volume : Measure ℝ))
    (preimage_mono (inter_subset_inter_right region hsub)) hnull
  exact nonpos_iff_eq_zero.mp (not_lt.mp fun hpos ↦
    ((hseed ⟨U, hcover U.property⟩).mpr hpos).ne' hz)

private theorem mem_halfArc_add_coe_iff {origin width time angle : ℝ} (hw : 0 < width) :
    ((angle : AddCircle (1 : ℝ)) + (((2 * width)⁻¹ * time : ℝ) : AddCircle (1 : ℝ)) ∈
      halfArc (angle + (2 * width)⁻¹ * origin)) ↔ time ∈ alternatingTiles origin width := by
  let period := 2 * width
  have hp : 0 < period := by dsimp [period]; positivity
  have hinv : 0 < period⁻¹ := inv_pos.mpr hp
  have hunit : period⁻¹ * period = 1 := inv_mul_cancel₀ hp.ne'
  have hhalf : period⁻¹ * width = 1 / 2 := by
    have hh : period⁻¹ * (2 * width) = 1 := hunit
    linarith only [show period⁻¹ * (2 * width) = 2 * (period⁻¹ * width) by ring, hh]
  change ((angle : AddCircle (1 : ℝ)) + ((period⁻¹ * time : ℝ) : AddCircle (1 : ℝ)) ∈
    halfArc (angle + period⁻¹ * origin)) ↔ _
  rw [← AddCircle.coe_add]
  constructor
  · rintro ⟨point, hpoint, heq⟩
    have hz : ((angle + period⁻¹ * time - point : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, heq, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at hz
    obtain ⟨index, hindex⟩ := hz
    rw [zsmul_eq_mul, mul_one] at hindex
    refine mem_iUnion.mpr ⟨index, ?_⟩
    change time ∈ Ioo (origin + (index : ℝ) * period) (origin + (index : ℝ) * period + width)
    constructor
    · apply (mul_lt_mul_iff_of_pos_left hinv).mp
      rw [mul_add, mul_left_comm _ (index : ℝ), hunit, mul_one]
      linarith only [hindex, hpoint.1]
    · apply (mul_lt_mul_iff_of_pos_left hinv).mp
      rw [mul_add, mul_add, mul_left_comm _ (index : ℝ), hunit, mul_one, hhalf]
      linarith only [hindex, hpoint.2]
  · intro htime
    obtain ⟨index, hindex⟩ := mem_iUnion.mp htime
    change time ∈ Ioo (origin + (index : ℝ) * period) (origin + (index : ℝ) * period + width)
      at hindex
    let point := angle + period⁻¹ * time - (index : ℝ)
    refine ⟨point, ?_, ?_⟩
    · have hlo := mul_lt_mul_of_pos_left hindex.1 hinv
      have hhi := mul_lt_mul_of_pos_left hindex.2 hinv
      simp only [mul_add, mul_left_comm period⁻¹ (index : ℝ), hunit, mul_one, hhalf] at hlo hhi
      exact ⟨by dsimp [point]; linarith, by dsimp [point]; linarith⟩
    · have hz : ((index : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨index, by rw [zsmul_eq_mul, mul_one]⟩
      rw [show point = angle + period⁻¹ * time - (index : ℝ) from rfl, AddCircle.coe_sub, hz,
        sub_zero]

theorem isOpen_halfArc (cut : ℝ) : IsOpen (halfArc cut) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem measure_halfArc (cut : ℝ) : (volume : Measure (AddCircle (1 : ℝ))) (halfArc cut) =
    1 / 2 := by
  rw [AddCircle.add_projection_respects_measure 1 cut (isOpen_halfArc cut).measurableSet]
  have hset : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' halfArc cut ∩ Ioc cut (cut + 1) =
      Ioo cut (cut + 1 / 2) := by
    ext time
    change ((time : AddCircle (1 : ℝ)) ∈ halfArc cut ∧ time ∈ Ioc cut (cut + 1)) ↔ _
    constructor
    · rintro ⟨⟨point, hp, heq⟩, ht⟩
      have hp' : point ∈ Ioc cut (cut + 1) := ⟨hp.1, by linarith [hp.2]⟩
      rwa [← (AddCircle.coe_eq_coe_iff_of_mem_Ioc hp' ht).mp heq]
    · intro ht
      exact ⟨⟨time, ht, rfl⟩, ht.1, by linarith [ht.2]⟩
  rw [hset, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private theorem exists_ae_mem_iff_character_mem_halfArc_of_ae_alternatingTiles {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [T2Space Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support) (hmass : haar support = 1 / 2)
    (htiling : ∀ᵐ seed ∂haar, ∃ origin width : ℝ, 0 < width ∧
      (fun time ↦ seed + flow time) ⁻¹' support =ᵐ[volume] alternatingTiles origin width) :
    ∃ (character : Phase →+ AddCircle (1 : ℝ)) (cut frequency : ℝ), Continuous character ∧
      Function.Surjective character ∧ frequency ≠ 0 ∧
      (∀ time : ℝ, character (flow time) = ((frequency * time : ℝ) : AddCircle (1 : ℝ))) ∧
      ∀ᵐ phase ∂haar, phase ∈ support ↔ character phase ∈ halfArc cut := by
  obtain ⟨width, hw, hwidth⟩ := exists_pos_ae_eq_alternatingTiles_fixedWidth haar flow hflow hdense
    hsupport htiling
  obtain ⟨character, hc, hsurj, hfreq⟩ := exists_character_of_ae_eq_alternatingTiles_fixedWidth haar
    flow hflow hdense hsupport hw hwidth
  obtain ⟨seed, ⟨origin, hseed⟩, htest⟩ := (hwidth.and
    (ae_measure_inter_open_eq_zero_of_preimage_add_flow_eq_zero haar flow hflow hdense
      hsupport.compl)).exists
  obtain ⟨angle, hangle⟩ := QuotientAddGroup.mk_surjective (character seed)
  let cut := angle + (2 * width)⁻¹ * origin
  let tile := character ⁻¹' halfArc cut
  have hopen : IsOpen tile := (isOpen_halfArc cut).preimage hc
  have htile : ∀ᵐ phase ∂haar, phase ∈ tile → phase ∈ support := by
    have hnull := htest tile hopen (by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hseed] with time htime ht
      have ht' : character (seed + flow time) ∈ halfArc cut := ht.2
      rw [map_add, ← hangle, hfreq] at ht'
      exact ht.1 (htime.mpr ((mem_halfArc_add_coe_iff hw).mp ht')))
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with phase hphase ht
    by_contra hh
    exact hphase ⟨hh, ht⟩
  have hhaar : (haar.map character).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure haar character hc hsurj
  have hprob : IsProbabilityMeasure (haar.map character) :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
  have hvol : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := ⟨by
    simp only [AddCircle.measure_univ, ENNReal.ofReal_one]⟩
  have hmassTile : haar tile = 1 / 2 := by
    have hmap := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (haar.map character)
      (volume : Measure (AddCircle (1 : ℝ)))
    rw [← Measure.map_apply hc.measurable (isOpen_halfArc cut).measurableSet,
      hmap, measure_halfArc]
  have heq : tile =ᵐ[haar] support := by
    have hinter : (tile ∩ support) =ᵐ[haar] tile := by
      filter_upwards [htile] with phase ht
      exact ⟨And.left, fun h ↦ ⟨h, ht h⟩⟩
    refine hinter.symm.trans (ae_eq_of_subset_of_measure_ge inter_subset_right ?_
      (hopen.measurableSet.inter hsupport).nullMeasurableSet (measure_ne_top _ _))
    rw [measure_congr hinter, hmass, hmassTile]
  exact ⟨character, cut, (2 * width)⁻¹, hc, hsurj, by positivity, hfreq,
    heq.symm⟩

theorem measure_le_half_of_ae_rank_reflection_on_flow {Phase : Type*}
    [AddCommGroup Phase] [TopologicalSpace Phase] [IsTopologicalAddGroup Phase]
    [CompactSpace Phase] [T2Space Phase] [SecondCountableTopology Phase]
    [MeasurableSpace Phase] [BorelSpace Phase]
    (haar : Measure Phase) [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar]
    (flow : ℝ →+ Phase) (hflow : Continuous flow) (hdense : DenseRange flow)
    {support : Set Phase} (hsupport : MeasurableSet support) {rank : Phase → ℝ}
    (hrank : Measurable rank)
    (hnoncommon : ¬ ∃ value : ℝ, ∀ᵐ phase ∂haar.restrict support, rank phase = value)
    (hreflection : ∀ᵐ seed ∂haar, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      let first := seed + flow pair.1
      let middle := seed + flow pair.2
      let last := seed + flow (2 * pair.2 - pair.1)
      first ∈ support → middle ∈ support → last ∈ support →
        IsExtremalOrConstant (rank first) (rank middle) (rank last)) :
    haar support ≤ 1 / 2 ∧ (haar support = 1 / 2 →
      ∃ (character : Phase →+ AddCircle (1 : ℝ)) (cut frequency : ℝ), Continuous character ∧
        Function.Surjective character ∧ frequency ≠ 0 ∧
        (∀ time : ℝ, character (flow time) = ((frequency * time : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ᵐ phase ∂haar, phase ∈ support ↔ character phase ∈ halfArc cut) ∧
        (∀ᵐ seed ∂haar, ∀ lower upper : ℝ, lower < upper →
          (∀ time ∈ Ioo lower upper, character (seed + flow time) ∈ halfArc cut) →
            ∃ value : ℝ, ∀ᵐ time ∂volume.restrict (Ioo lower upper),
              rank (seed + flow time) = value)) := by
  have hatomic := ae_eq_rank_atom_of_ae_line_rank_atom haar flow hflow.measurable hsupport hrank (by
    filter_upwards [hreflection] with seed hseed
    have hpath : Measurable (fun time ↦ seed + flow time) := measurable_const.add hflow.measurable
    exact ae_measure_rank_eq_pos_of_ae_rank_reflection (hsupport.preimage hpath)
      (hrank.comp hpath) (by
        filter_upwards [hseed] with pair hpair hfirst hmiddle hlast
        rcases hpair hfirst hmiddle hlast with heq | hlow | hhigh
        · rw [← heq.1]
          exact left_notMem_uIoo
        · exact fun hbetween ↦ (not_lt_of_ge (le_min hlow.1.le hlow.2.le)) hbetween.1
        · exact fun hbetween ↦ (not_lt_of_ge (max_le hhigh.1.le hhigh.2.le)) hbetween.2))
  have hle := measure_rank_atom_on_flow_le_compl_of_ae_rank_reflection haar flow hflow hdense
    hsupport hrank hnoncommon hreflection
  rw [measure_congr hatomic] at hle
  refine ⟨measure_le_half_of_measure_le_compl haar hsupport hle, ?_⟩
  intro heq
  have hcompl : haar supportᶜ = 1 / 2 := by
    rw [prob_compl_eq_one_sub hsupport, heq]
    norm_num
  have hpos : 0 < haar supportᶜ := by rw [hcompl]; norm_num
  have htiling := ae_eq_iUnion_Ioo_on_flow_of_measure_le_rank_atom haar flow hflow hdense
    hsupport hrank hnoncommon hreflection hpos (by rw [measure_congr hatomic, heq, hcompl])
  obtain ⟨character, cut, frequency, hc, hsurj, hnonzero, hfreq, htile⟩ :=
    exists_ae_mem_iff_character_mem_halfArc_of_ae_alternatingTiles haar flow hflow hdense
      hsupport heq htiling
  exact ⟨character, cut, frequency, hc, hsurj, hnonzero, hfreq, htile,
    ae_eq_const_on_Ioo_of_ae_rank_reflection_on_halfArc haar flow hflow hrank character cut htile
      hreflection⟩

end Submission.Obl.E197__half_arc_at_two_varying_ranks
