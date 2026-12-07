import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Labels
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCounts
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.RankLabelLimits
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.RankedArrayLimits
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCorrelationLimit
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionReflectionMeasure
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/EnumerationPhaseLimit.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
open Submission.Lib.RankedDilation (Label Model AvoidingPartition project)

open _root_.Filter _root_.MeasureTheory _root_.MeasureTheory.Measure
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology

namespace Erdos197

local instance : Countable Label := Function.Injective.countable
  (f := fun l : Label ↦ (l.colour, l.realLower, l.realUpper, l.rankLower, l.rankUpper)) (by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
    simpa only [Prod.mk.injEq, Submission.Lib.RankedDilation.Label.mk.injEq] using h)

private theorem integral_progression_eq_of_ae_eq {model : Model}
    [IsProbabilityMeasure model.haar] (hclosed : IsClosed (model.group : Set PhaseProduct))
    (hsupport : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hinvariant : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    {other : Label → ℝ × PhaseProduct → ℝ}
    (hsame : ∀ label, other label =ᵐ[(volume : Measure ℝ).prod model.haar]
      fun point ↦ (Ioi (0 : ℝ)).indicator (fun _ ↦ label.density model point) point.1)
    (first middle last : Label) :
    let ambient := (volume : Measure ℝ).prod model.haar
    let base := (volume.restrict (Ioi (0 : ℝ))).prod model.haar
    (∫ pair, other first pair.1 * other middle pair.2 *
      other last (progressionReflection pair.1 pair.2) ∂ambient.prod ambient) =
    (∫ pair, first.density model pair.1 * middle.density model pair.2 *
      (Ioi (0 : ℝ)).indicator (fun _ ↦ last.density model (progressionReflection pair.1 pair.2))
        (progressionReflection pair.1 pair.2).1 ∂base.prod base) := by
  let ambient := (volume : Measure ℝ).prod model.haar
  let band := Ioi (0 : ℝ) ×ˢ (univ : Set PhaseProduct)
  let reflect (pair : (ℝ × PhaseProduct) × (ℝ × PhaseProduct)) :=
    progressionReflection pair.1 pair.2
  let integrand (pair : (ℝ × PhaseProduct) × (ℝ × PhaseProduct)) :=
    first.density model pair.1 * middle.density model pair.2 *
      (Ioi (0 : ℝ)).indicator (fun _ ↦ last.density model (reflect pair)) (reflect pair).1
  have hreflect : QuasiMeasurePreserving reflect (ambient.prod ambient) ambient :=
    quasiMeasurePreserving_progressionReflection model.group hclosed model.haar hsupport hinvariant
  have hfst : QuasiMeasurePreserving Prod.fst (ambient.prod ambient) ambient :=
    quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd (ambient.prod ambient) ambient :=
    quasiMeasurePreserving_snd
  change (∫ pair, other first pair.1 * other middle pair.2 * other last (reflect pair)
      ∂ambient.prod ambient) = _
  calc
    _ = ∫ pair, (band ×ˢ band).indicator integrand pair ∂ambient.prod ambient := by
      apply integral_congr_ae
      filter_upwards [hfst.ae (hsame first), hsnd.ae (hsame middle), hreflect.ae (hsame last)]
        with pair hfirst hmid hlast
      change other first pair.1 = _ at hfirst
      change other middle pair.2 = _ at hmid
      change other last (reflect pair) = _ at hlast
      rw [hfirst, hmid, hlast]
      by_cases hfirstPos : 0 < pair.1.1 <;> by_cases hmidPos : 0 < pair.2.1 <;>
        simp [indicator_apply, band, integrand, hfirstPos, hmidPos]
    _ = _ := by
      rw [integral_indicator ((measurableSet_Ioi.prod MeasurableSet.univ).prod
        (measurableSet_Ioi.prod MeasurableSet.univ)), ← Measure.prod_restrict (μ := ambient)]
      simp only [ambient, ← Measure.restrict_prod_eq_prod_univ, integrand, reflect]

/-- Complete the prescribed frequencies by Fourier extraction on dyadic scales. -/
theorem exists_full_preserving_coordinates {e : Bool → ℕ → ℕ} {scale : ℕ → ℝ}
    {prescribed : ℕ → PhaseProduct} (he : AvoidingPartition e)
    (hdyadic : ∀ index, ∃ k : ℕ, scale index = (2 : ℝ) ^ k)
    (hdiverge : Tendsto scale atTop atTop) (hprescribed : HasPhaseRateDichotomy scale prescribed) :
    ∃ (model : Model) (s i : ℕ → ℕ), model.Full e ∧ StrictMono s ∧ model.scale = scale ∘ s ∧
      ∀ index, project i (model.frequency index) = prescribed (s index) := by
  have hpartition : IsEnumerationPartition e := he.1
  have hscale (index : ℕ) : 0 < scale index := by
    obtain ⟨k, hk⟩ := hdyadic index
    rw [hk]
    positivity
  let label (index : ℕ) (tag : Label) := tag.weight e (scale index)
  have hweight (index : ℕ) (tag : Label) (entry : ℤ) : label index tag entry ∈ Icc 0 1 :=
    entryWeight_mem_Icc tag e (scale index) entry
  have hband (tag : Label) : ∃ upper : ℝ, 0 < upper ∧ ∀ index entry,
      label index tag entry ≠ 0 → (entry : ℝ) / scale index ∈ Ioc 0 upper :=
    ⟨max 1 tag.realUpper, zero_lt_one.trans_le (le_max_left _ _),
      fun index _ ↦ div_mem_Ioc_of_entryWeight_ne_zero tag e (hscale index)⟩
  obtain ⟨fourierSub, frequency, group, shift, haar, other, coordinate, _, hfourierSub, hclosed,
    hshiftGroup, hmass, hsupport, hinvariant, htendsto, hcoordinate, hordinary, hrates,
    hroot, hother, hambient, hweak, hcount⟩ :=
    exists_subsequence_three_term_correlation_limit_and_phaseRelations scale hscale hdiverge
      prescribed hprescribed label hweight hband
  let : IsProbabilityMeasure haar := ⟨hmass⟩
  let rowScale := scale ∘ fourierSub
  have hrowPos (index : ℕ) : 0 < rowScale index := hscale (fourierSub index)
  have hrowDiverge : Tendsto rowScale atTop atTop := hdiverge.comp hfourierSub.tendsto_atTop
  obtain ⟨rankSub, law, hrankSub, hranked, hbase, hcolour⟩ :=
    exists_subsequence_ranked_array_limit (fun _ ↦ e)
      (fun _ ↦ hpartition) rowScale hrowPos hrowDiverge
      (fun index entry ↦ entry • frequency index) haar
      (by simpa only [phaseSample, rowScale, Function.comp_apply] using hambient)
  have hordinary' (modulus : ℕ) : ∃ ordinary : ℕ, ∀ index,
      frequency index ordinary = ((1 / ((modulus : ℝ) + 1) : ℝ) : AddCircle (1 : ℝ)) := by
    simpa only [Nat.cast_succ] using hordinary (modulus + 1) (Nat.succ_pos _)
  choose ordinary hordinaryEq using hordinary'
  let model : Model := ⟨rowScale ∘ rankSub, frequency ∘ rankSub, group,
    shift, haar, law, ordinary⟩
  let subsequence := fourierSub ∘ rankSub
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  have hpos (index : ℕ) : 0 < model.scale index := hrowPos (rankSub index)
  have hlimit : Tendsto (fun index ↦ rankedFiniteMeasure hpartition (hpos index)
      (fun value ↦ value • model.frequency index)) atTop (𝓝 model.law.toFiniteMeasure) := by
    change Tendsto (fun index ↦ rankedFiniteMeasure hpartition
      (hrowPos (rankSub index)) (fun value ↦ value • frequency (rankSub index)))
      atTop (𝓝 law.toFiniteMeasure)
    simpa only [natCast_zsmul] using hranked
  have hsame (tag : Label) : other tag =ᵐ[(volume : Measure ℝ).prod model.haar]
      fun point ↦ (Ioi (0 : ℝ)).indicator (fun _ ↦ tag.density model point) point.1 := by
    obtain ⟨mass, -, hmarginal⟩ := hcolour tag.colour
    apply ae_eq_indicator_density_of_tendsto_rankedFiniteMeasure (fun _ ↦ hpartition) hpos
      hlimit hbase tag (measure_frontier_set_eq_zero_of_marginals hbase tag hmarginal)
      (hother tag).1 (hother tag).2
    intro test ht hc
    exact (hweak tag test ht hc).comp hrankSub.tendsto_atTop
  have hcounts : model.Counts e := by
    intro first middle last
    have hreflect {α : Type} [AddGroup α] (a b : α) :
        Submission.Lib.RankedDilation.reflect a b = progressionReflection a b := rfl
    simp only [hreflect]
    rw [← integral_progression_eq_of_ae_eq hclosed hsupport hinvariant hsame first middle last]
    exact (hcount first middle last).comp hrankSub.tendsto_atTop
  have hmono := hfourierSub.comp hrankSub
  refine ⟨model, subsequence, coordinate, ⟨⟨hpos, hdiverge.comp hmono.tendsto_atTop, hclosed,
    hshiftGroup, hmass, hsupport, hinvariant, ?_, fun index k ↦ hordinaryEq k (rankSub index),
    ?_, hbase, hcolour, ?_⟩, hcounts, fun index ↦ hdyadic (subsequence index), hroot⟩, hmono,
    rfl, fun index ↦ hcoordinate (rankSub index)⟩
  · simpa only [one_zsmul] using (htendsto 1).comp hrankSub.tendsto_atTop
  · intro character
    exact ⟨fun hzero ↦ ((hrates character).1 hzero).comp hrankSub.tendsto_atTop,
      fun hnonzero ↦ ((hrates character).2 hnonzero).comp hrankSub.tendsto_atTop⟩
  · exact (hasRankedArrayLimit_iff_tendsto_rankedFiniteMeasure (law := model.law)
      (phase := fun j n ↦ n • model.frequency j) (fun _ ↦ hpartition) hpos).2 hlimit

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
