module

-- Adapted from the supplied Submission/Erdos197/Analysis/MeasureTheory/Group/ProgressionReflection.lean.

public import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.ReflectedSite
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Abel

public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

theorem measurePreserving_prod_progressionReflection {Group : Type*} [AddCommGroup Group]
    [MeasurableSpace Group] [MeasurableAdd₂ Group] [MeasurableNeg Group]
    (measure : Measure Group) [SFinite measure] [measure.IsAddRightInvariant]
    [measure.IsNegInvariant] :
    MeasurePreserving (fun pair : Group × Group ↦
      (pair.2, progressionReflection pair.1 pair.2))
      (measure.prod measure) (measure.prod measure) := by
  convert (measurePreserving_prod_add_right measure measure).comp
    (((MeasurePreserving.id measure).prod (Measure.measurePreserving_neg measure)).comp
      (measurePreserving_prod_sub_swap measure measure)) using 1
  funext pair
  refine Prod.ext rfl ?_
  change pair.2 + pair.2 - pair.1 = -(pair.1 - pair.2) + pair.2
  abel

variable {Group : Type*} [AddCommGroup Group] [TopologicalSpace Group]
  [IsTopologicalAddGroup Group] [LocallyCompactSpace Group] [T2Space Group]
  [SecondCountableTopology Group] [MeasurableSpace Group] [BorelSpace Group]

theorem measure_pos_prod_progressionReflection (haar : Measure Group) [haar.IsAddHaarMeasure]
    {support : Set Group} (hsupport : MeasurableSet support) (hpos : 0 < haar support) :
    0 < (haar.prod haar) {pair : Group × Group | pair.1 ∈ support ∧ pair.2 ∈ support ∧
      progressionReflection pair.1 pair.2 ∈ support ∧
      progressionReflection pair.2 pair.1 ∈ support} := by
  obtain ⟨compact, hsub, hcompact, hmass⟩ := hsupport.exists_lt_isCompact hpos
  let half := haar compact / 2
  let ε := half / 2
  have hhalf : half + half = haar compact := ENNReal.add_halves _
  have hε : ε + ε = half := ENNReal.add_halves _
  have hεpos : 0 < ε := ENNReal.div_pos (ENNReal.div_pos hmass.ne' (by simp)).ne' (by simp)
  have hfinite : haar compact ≠ ∞ := hcompact.measure_lt_top.ne
  have hbudget : half + ε < haar compact := by
    have hhalfFinite : half ≠ ∞ := (ENNReal.div_lt_top hfinite (by simp)).ne
    have hεfinite : ε ≠ ∞ := (ENNReal.div_lt_top hhalfFinite (by simp)).ne
    have hfinite' : half + ε ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hhalfFinite, hεfinite⟩
    calc
      half + ε < half + ε + ε := ENNReal.lt_add_right hfinite' hεpos.ne'
      _ = haar compact := by rw [add_assoc, hε, hhalf]
  let bad (shift : Group) := compact \ (fun base ↦ shift + base) ⁻¹' compact
  have hbad : ∀ᶠ shift in 𝓝 (0 : Group), haar (bad shift) < ε := by
    filter_upwards [eventually_nhds_zero_measure_vadd_sdiff_lt (μ := haar) hcompact
      hcompact.isClosed hεpos.ne'] with shift hshift
    calc
      haar (bad shift) ≤ haar ((fun base ↦ shift + base) ⁻¹' ((shift +ᵥ compact) \ compact)) := by
        apply measure_mono
        intro base hbase
        exact ⟨⟨base, hbase.1, rfl⟩, hbase.2⟩
      _ = haar ((shift +ᵥ compact) \ compact) :=
        (measurePreserving_add_left haar shift).measure_preimage
          (MeasurableSet.diff (hcompact.vadd shift).measurableSet
            hcompact.measurableSet).nullMeasurableSet
      _ < ε := hshift
  have hn : Tendsto (fun shift : Group ↦ -shift) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : Group)
  have hd : Tendsto (fun shift : Group ↦ shift + shift) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun shift : Group ↦ shift + shift) := continuous_id.add continuous_id
    simpa only [zero_add] using hcont.tendsto (0 : Group)
  let chart (pair : Group × Group) := (pair.2, pair.1 + pair.2)
  have hchart : MeasurePreserving chart (haar.prod haar) (haar.prod haar) :=
    (measurePreserving_prod_add_right haar haar).comp Measure.measurePreserving_swap
  refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
  have hno := Measure.ae_ae_of_ae_prod <|
    hchart.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hzero)
  have hnear : ∀ᶠ shift in 𝓝 (0 : Group),
      haar (bad shift) < ε ∧ haar (bad (-shift)) < ε ∧ haar (bad (shift + shift)) < ε :=
    hbad.and ((hn.eventually hbad).and (hd.eventually hbad))
  have hnear' : ¬ ∀ᵐ shift ∂haar, ¬ (haar (bad shift) < ε ∧ haar (bad (-shift)) < ε ∧
      haar (bad (shift + shift)) < ε) := by
    intro hnone
    exact (Measure.measure_pos_of_mem_nhds haar hnear).ne'
      (measure_eq_zero_iff_ae_notMem.mpr hnone)
  apply hnear'
  filter_upwards [hno] with shift hshift hsmall
  have hcover : ∀ᵐ base ∂haar, base ∈ compact →
      base ∈ (bad shift ∪ bad (-shift)) ∪ bad (shift + shift) := by
    filter_upwards [hshift] with base hbase hmem
    by_contra hout
    have hshifted : ∀ {offset}, base ∉ bad offset → offset + base ∈ compact :=
      fun h ↦ not_not.mp fun hmiss ↦ h ⟨hmem, hmiss⟩
    apply hbase
    change base ∈ support ∧ shift + base ∈ support ∧
      progressionReflection base (shift + base) ∈ support ∧
      progressionReflection (shift + base) base ∈ support
    refine ⟨hsub hmem, hsub ?_, hsub ?_, hsub ?_⟩
    · exact hshifted (fun h ↦ hout (Or.inl (Or.inl h)))
    · rw [show progressionReflection base (shift + base) = (shift + shift) + base by
        unfold progressionReflection; abel]
      exact hshifted (fun h ↦ hout (Or.inr h))
    · rw [show progressionReflection (shift + base) base = -shift + base by
        unfold progressionReflection; abel]
      exact hshifted (fun h ↦ hout (Or.inl (Or.inr h)))
  have hle := measure_mono_ae (μ := haar) hcover
  exact hbudget.not_ge <| calc
    haar compact ≤ haar ((bad shift ∪ bad (-shift)) ∪ bad (shift + shift)) := hle
    _ ≤ (haar (bad shift) + haar (bad (-shift))) + haar (bad (shift + shift)) :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ (ε + ε) + ε := add_le_add (add_le_add hsmall.1.le hsmall.2.1.le) hsmall.2.2.le
    _ = half + ε := by rw [hε]

end Submission.Obl.E197__half_arc_at_two_varying_ranks
