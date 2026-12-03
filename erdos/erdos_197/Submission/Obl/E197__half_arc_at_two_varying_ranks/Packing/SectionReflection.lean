module

-- Adapted from the supplied Submission/Erdos197/Analysis/MeasureTheory/Group/SectionReflection.lean.

public import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.ReflectedSite
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.ProgressionReflection
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

public section

open Filter MeasureTheory Set

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

@[expose]
def IsExtremalOrConstant (first middle last : ℝ) : Prop :=
  (first = middle ∧ middle = last) ∨ (middle < first ∧ middle < last) ∨
    (first < middle ∧ last < middle)

theorem measurableSet_isExtremalOrConstant {Sample : Type*} [MeasurableSpace Sample]
    {first middle last : Sample → ℝ} (hfirst : Measurable first) (hmiddle : Measurable middle)
    (hlast : Measurable last) :
    MeasurableSet {sample | IsExtremalOrConstant (first sample) (middle sample) (last sample)} :=
  ((measurableSet_eq_fun hfirst hmiddle).inter (measurableSet_eq_fun hmiddle hlast)).union
    (((measurableSet_lt hmiddle hfirst).inter (measurableSet_lt hmiddle hlast)).union
      ((measurableSet_lt hfirst hmiddle).inter (measurableSet_lt hlast hmiddle)))

private theorem ae_not_le_and_lt_of_ae_independent_reflection
    {Group : Type*} [AddCommGroup Group] [TopologicalSpace Group] [IsTopologicalAddGroup Group]
    [LocallyCompactSpace Group] [T2Space Group] [SecondCountableTopology Group]
    [MeasurableSpace Group] [BorelSpace Group] (haar : Measure Group) [haar.IsAddHaarMeasure]
    {firstSupport middleSupport lastSupport : Set Group}
    (hfirstSupport : MeasurableSet firstSupport) (hmiddleSupport : MeasurableSet middleSupport)
    (hlastSupport : MeasurableSet lastSupport) {firstRank middleRank lastRank : Group → ℝ}
    (hfirstRank : Measurable firstRank) (hmiddleRank : Measurable middleRank)
    (hlastRank : Measurable lastRank)
    (hfirstTie : ∀ value : ℝ,
      haar {point ∈ firstSupport ∩ middleSupport |
        firstRank point = value ∧ middleRank point = value} = 0)
    (hindependent : ∀ᵐ pair ∂haar.prod haar,
      let last := progressionReflection pair.1 pair.2
      pair.1 ∈ firstSupport → pair.2 ∈ middleSupport → last ∈ lastSupport →
        ¬ (firstRank pair.1 < middleRank pair.2 ∧ middleRank pair.2 < lastRank last)) :
    ∀ᵐ point ∂haar, point ∈ firstSupport → point ∈ middleSupport → point ∈ lastSupport →
      ¬ (firstRank point ≤ middleRank point ∧ middleRank point < lastRank point) := by
  let separates (lower : Option ℚ) (point : Group) :=
    match lower with
    | none => firstRank point = middleRank point
    | some cut => firstRank point < (cut : ℝ) ∧ (cut : ℝ) < middleRank point
  let band (lower : Option ℚ) (upper : ℚ) : Set Group :=
    {point | (point ∈ firstSupport ∧ point ∈ middleSupport ∧ point ∈ lastSupport) ∧
      (middleRank point < (upper : ℝ) ∧ (upper : ℝ) < lastRank point) ∧
      separates lower point}
  have hband (lower : Option ℚ) (upper : ℚ) : MeasurableSet (band lower upper) := by
    change MeasurableSet ((firstSupport ∩ (middleSupport ∩ lastSupport)) ∩
      ({point | middleRank point < (upper : ℝ)} ∩ {point | (upper : ℝ) < lastRank point} ∩
        {point | separates lower point}))
    refine (hfirstSupport.inter (hmiddleSupport.inter hlastSupport)).inter ?_
    refine ((measurableSet_lt hmiddleRank measurable_const).inter
      (measurableSet_lt measurable_const hlastRank)).inter ?_
    cases lower with
    | none => exact measurableSet_eq_fun hfirstRank hmiddleRank
    | some cut =>
      exact (measurableSet_lt hfirstRank measurable_const).inter
        (measurableSet_lt measurable_const hmiddleRank)
  have hswap := (Measure.measurePreserving_swap (μ := haar) (ν := haar)).quasiMeasurePreserving.ae
    hindependent
  have hnull (lower : Option ℚ) (upper : ℚ) : haar (band lower upper) = 0 := by
    by_contra hnonnull
    have hfour := measure_pos_prod_progressionReflection haar (hband lower upper)
      (pos_iff_ne_zero.mpr hnonnull)
    have hordered : ∀ᵐ pair ∂haar.prod haar,
        pair.1 ∈ band lower upper → pair.2 ∈ band lower upper →
          firstRank pair.1 < middleRank pair.2 ∨ firstRank pair.2 < middleRank pair.1 := by
      cases lower with
      | some cut =>
        exact .of_forall fun pair hleft hright ↦ Or.inl (hleft.2.2.1.trans hright.2.2.2)
      | none =>
        refine (Measure.ae_prod_iff_ae_ae ?_).2 <| .of_forall fun left ↦ ?_
        · have hm := hband none upper
          exact (hm.preimage measurable_fst).imp <| (hm.preimage measurable_snd).imp <|
            (measurableSet_lt (hfirstRank.comp measurable_fst)
              (hmiddleRank.comp measurable_snd)).union
              (measurableSet_lt (hfirstRank.comp measurable_snd)
                (hmiddleRank.comp measurable_fst))
        · have hfiber :
              haar {right ∈ band none upper | middleRank right = middleRank left} = 0 := by
            refine measure_mono_null ?_ (hfirstTie (middleRank left))
            intro right hright
            exact ⟨⟨hright.1.1.1, hright.1.1.2.1⟩, hright.1.2.2.trans hright.2, hright.2⟩
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp hfiber] with right hright hleft hmem
          have hne : middleRank left ≠ middleRank right := fun heq ↦ hright ⟨hmem, heq.symm⟩
          simpa only [show firstRank left = middleRank left from hleft.2.2,
            show firstRank right = middleRank right from hmem.2.2] using lt_or_gt_of_ne hne
    apply hfour.ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hindependent, hswap, hordered] with pair hforward hbackward horder hmem
    obtain ⟨hleft, hright, hlast, hfirst⟩ := hmem
    rcases horder hleft hright with hlt | hlt
    · exact hforward hleft.1.1 hright.1.2.1 hlast.1.2.2
        ⟨hlt, hright.2.1.1.trans hlast.2.1.2⟩
    · exact hbackward hright.1.1 hleft.1.2.1 hfirst.1.2.2
        ⟨hlt, hleft.2.1.1.trans hfirst.2.1.2⟩
  have hout : ∀ᵐ point ∂haar, ∀ (lower : Option ℚ) (upper : ℚ), point ∉ band lower upper :=
    ae_all_iff.mpr fun lower ↦ ae_all_iff.mpr fun upper ↦
      measure_eq_zero_iff_ae_notMem.mp (hnull lower upper)
  filter_upwards [hout] with point hpoint hfirst hmiddle hlast horder
  obtain ⟨upper, hupper⟩ := exists_rat_btwn horder.2
  rcases horder.1.lt_or_eq with hlt | heq
  · obtain ⟨lower, hlower⟩ := exists_rat_btwn hlt
    exact hpoint (some lower) upper ⟨⟨hfirst, hmiddle, hlast⟩, hupper, hlower⟩
  · exact hpoint none upper ⟨⟨hfirst, hmiddle, hlast⟩, hupper, heq⟩

private theorem ae_not_le_and_lt_and_not_ge_and_gt_of_ae_independent_reflection
    {Group : Type*} [AddCommGroup Group] [TopologicalSpace Group] [IsTopologicalAddGroup Group]
    [LocallyCompactSpace Group] [T2Space Group] [SecondCountableTopology Group]
    [MeasurableSpace Group] [BorelSpace Group] (haar : Measure Group) [haar.IsAddHaarMeasure]
    {firstSupport middleSupport lastSupport : Set Group}
    (hfirstSupport : MeasurableSet firstSupport) (hmiddleSupport : MeasurableSet middleSupport)
    (hlastSupport : MeasurableSet lastSupport) {firstRank middleRank lastRank : Group → ℝ}
    (hfirstRank : Measurable firstRank) (hmiddleRank : Measurable middleRank)
    (hlastRank : Measurable lastRank)
    (hfirstTie : ∀ value : ℝ,
      haar {point ∈ firstSupport ∩ middleSupport |
        firstRank point = value ∧ middleRank point = value} = 0)
    (hindependent : ∀ᵐ pair ∂haar.prod haar,
      let last := progressionReflection pair.1 pair.2
      pair.1 ∈ firstSupport → pair.2 ∈ middleSupport → last ∈ lastSupport →
        middleRank pair.2 ∉ uIoo (firstRank pair.1) (lastRank last)) :
    ∀ᵐ point ∂haar, point ∈ firstSupport → point ∈ middleSupport → point ∈ lastSupport →
      ¬ (firstRank point ≤ middleRank point ∧ middleRank point < lastRank point) ∧
      ¬ (middleRank point ≤ firstRank point ∧ lastRank point < middleRank point) := by
  have hle := ae_not_le_and_lt_of_ae_independent_reflection haar hfirstSupport hmiddleSupport
    hlastSupport hfirstRank hmiddleRank hlastRank hfirstTie <|
      hindependent.mono fun _ hpair hfirst hmiddle hlast hlt ↦
        hpair hfirst hmiddle hlast (mem_uIoo_of_lt hlt.1 hlt.2)
  have hge := ae_not_le_and_lt_of_ae_independent_reflection haar hfirstSupport hmiddleSupport
    hlastSupport hfirstRank.neg hmiddleRank.neg hlastRank.neg
    (fun value ↦ by simpa only [Pi.neg_apply, neg_eq_iff_eq_neg] using hfirstTie (-value)) <|
      hindependent.mono fun _ hpair hfirst hmiddle hlast hlt ↦
        hpair hfirst hmiddle hlast <|
          mem_uIoo_of_gt (neg_lt_neg_iff.mp hlt.2) (neg_lt_neg_iff.mp hlt.1)
  filter_upwards [hle, hge] with point hle hge hfirst hmiddle hlast
  exact ⟨hle hfirst hmiddle hlast,
    fun h ↦ hge hfirst hmiddle hlast ⟨neg_le_neg h.1, neg_lt_neg h.2⟩⟩

theorem ae_isExtremalOrConstant_of_ae_independent_reflection
    {Group : Type*} [AddCommGroup Group] [TopologicalSpace Group] [IsTopologicalAddGroup Group]
    [LocallyCompactSpace Group] [T2Space Group] [SecondCountableTopology Group]
    [MeasurableSpace Group] [BorelSpace Group] (haar : Measure Group) [haar.IsAddHaarMeasure]
    {firstSupport middleSupport lastSupport : Set Group}
    (hfirstSupport : MeasurableSet firstSupport) (hmiddleSupport : MeasurableSet middleSupport)
    (hlastSupport : MeasurableSet lastSupport) {firstRank middleRank lastRank : Group → ℝ}
    (hfirstRank : Measurable firstRank) (hmiddleRank : Measurable middleRank)
    (hlastRank : Measurable lastRank)
    (hfirstTie : ∀ value : ℝ,
      haar {point ∈ firstSupport ∩ middleSupport |
        firstRank point = value ∧ middleRank point = value} = 0)
    (hlastTie : ∀ value : ℝ,
      haar {point ∈ middleSupport ∩ lastSupport |
        middleRank point = value ∧ lastRank point = value} = 0)
    (hindependent : ∀ᵐ pair ∂haar.prod haar,
      let last := progressionReflection pair.1 pair.2
      pair.1 ∈ firstSupport → pair.2 ∈ middleSupport → last ∈ lastSupport →
        middleRank pair.2 ∉ uIoo (firstRank pair.1) (lastRank last)) :
    ∀ᵐ point ∂haar, point ∈ firstSupport → point ∈ middleSupport → point ∈ lastSupport →
      IsExtremalOrConstant (firstRank point) (middleRank point) (lastRank point) := by
  have hreverse : ∀ᵐ pair ∂haar.prod haar,
      let first := progressionReflection pair.1 pair.2
      pair.1 ∈ lastSupport → pair.2 ∈ middleSupport → first ∈ firstSupport →
        middleRank pair.2 ∉ uIoo (lastRank pair.1) (firstRank first) := by
    have hchange := (Measure.measurePreserving_swap (μ := haar) (ν := haar)).comp
      (measurePreserving_prod_progressionReflection haar)
    filter_upwards [hchange.quasiMeasurePreserving.ae hindependent] with pair hpair
    change progressionReflection pair.1 pair.2 ∈ firstSupport → pair.2 ∈ middleSupport →
      progressionReflection (progressionReflection pair.1 pair.2) pair.2 ∈ lastSupport →
      middleRank pair.2 ∉ uIoo (firstRank (progressionReflection pair.1 pair.2))
        (lastRank (progressionReflection (progressionReflection pair.1 pair.2) pair.2)) at hpair
    have hinvolution : progressionReflection (progressionReflection pair.1 pair.2) pair.2 =
        pair.1 := by simp only [progressionReflection, sub_sub_cancel]
    rw [hinvolution] at hpair
    dsimp only
    intro hlast hmiddle hfirst hbetween
    rw [uIoo_comm (lastRank pair.1) (firstRank (progressionReflection pair.1 pair.2))] at hbetween
    exact hpair hfirst hmiddle hlast hbetween
  have hrestr := ae_not_le_and_lt_and_not_ge_and_gt_of_ae_independent_reflection haar
    hfirstSupport hmiddleSupport hlastSupport hfirstRank hmiddleRank hlastRank hfirstTie
    hindependent
  have hrestr' := ae_not_le_and_lt_and_not_ge_and_gt_of_ae_independent_reflection haar
    hlastSupport hmiddleSupport hfirstSupport hlastRank hmiddleRank hfirstRank
    (fun value ↦ by simpa only [inter_comm, and_comm] using hlastTie value) hreverse
  filter_upwards [hrestr, hrestr'] with point hforward hbackward hfirst hmiddle hlast
  obtain ⟨hup, hdown⟩ := hforward hfirst hmiddle hlast
  obtain ⟨hup', hdown'⟩ := hbackward hlast hmiddle hfirst
  rcases lt_trichotomy (firstRank point) (middleRank point) with hfm | hfm | hfm <;>
    rcases lt_trichotomy (middleRank point) (lastRank point) with hml | hml | hml
  · exact (hup ⟨hfm.le, hml⟩).elim
  · exact (hdown' ⟨hml.le, hfm⟩).elim
  · exact Or.inr (Or.inr ⟨hfm, hml⟩)
  · exact (hup ⟨hfm.le, hml⟩).elim
  · exact Or.inl ⟨hfm, hml⟩
  · exact (hdown ⟨hfm.ge, hml⟩).elim
  · exact Or.inr (Or.inl ⟨hfm, hml⟩)
  · exact (hup' ⟨hml.ge, hfm⟩).elim
  · exact (hdown ⟨hfm.le, hml⟩).elim

end Submission.Obl.E197__half_arc_at_two_varying_ranks
