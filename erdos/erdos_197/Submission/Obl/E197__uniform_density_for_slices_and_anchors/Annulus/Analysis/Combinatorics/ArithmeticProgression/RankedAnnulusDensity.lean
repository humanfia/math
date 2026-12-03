-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/RankedAnnulusDensity.lean
import Mathlib
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.AnnulusDensity
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.EnumerationPhaseLimit

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open _root_.Filter _root_.MeasureTheory Set
open Filter MeasureTheory
open scoped Topology

namespace Erdos197.EnumerationPhaseModel

private theorem rankedAtomic_colour_realBand_le {enumeration : Bool → ℕ → ℕ}
    {colour : Bool} (hinjective : Function.Injective (enumeration colour))
    {scale : ℝ} (hscale : 0 < scale) (phase : ℕ → PhaseProduct)
    {lower upper : ℝ} (hwidth : lower < upper) :
    (rankedAtomic enumeration scale phase).real
      {entry | entry.2.1 = colour ∧ entry.1.1 ∈ Ioo lower upper} ≤
        (upper - lower) * annulusProportion (range (enumeration colour)) lower upper scale := by
  classical
  let band : Set (RankedPhase PhaseProduct) :=
    {entry | entry.2.1 = colour ∧ entry.1.1 ∈ Ioo lower upper}
  have hmeas : MeasurableSet band :=
    (measurable_fst.comp measurable_snd (measurableSet_singleton colour)).inter
      (measurable_fst.comp measurable_fst measurableSet_Ioo)
  let annulus := (Finset.Icc (Nat.ceil (scale * lower)) (Nat.floor (scale * upper))).filter
    (fun value ↦ value ∈ range (enumeration colour))
  let positions := annulus.image (fun value ↦ (colour, Function.invFun (enumeration colour) value))
  let test := band.indicator (fun _ ↦ (1 : ℝ))
  have hpos {entry : Bool × ℕ} (hentry : rankedPoint enumeration scale phase entry ∈ band) :
      entry ∈ positions := by
    obtain ⟨entryColour, position⟩ := entry
    change entryColour = colour ∧ (enumeration entryColour position : ℝ) / scale ∈ Ioo lower upper
      at hentry
    obtain ⟨hcolour, hinterval⟩ := hentry
    subst entryColour
    refine Finset.mem_image.mpr ⟨enumeration colour position, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, mem_range_self _⟩
      · exact Nat.ceil_le.mpr (by
          simpa only [mul_comm scale lower] using ((lt_div_iff₀ hscale).mp hinterval.1).le)
      · exact Nat.le_floor (by
          simpa only [mul_comm scale upper] using ((div_lt_iff₀ hscale).mp hinterval.2).le)
    · rw [Function.leftInverse_invFun hinjective]
  calc
    _ = ∫ point, test point ∂rankedAtomic enumeration scale phase := by
      rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
    _ = ∑ entry ∈ positions, enumerationWeight scale (enumeration entry.1 entry.2) *
          test (rankedPoint enumeration scale phase entry) := by
      rw [integral_rankedAtomic enumeration hscale]
      exact tsum_eq_sum fun entry hentry ↦ by
        simp only [test, Set.indicator_of_notMem (fun hmem ↦ hentry (hpos hmem)), mul_zero]
    _ ≤ ∑ _entry ∈ positions, (1 : ℝ) / scale := by
      refine Finset.sum_le_sum fun entry _ ↦ ?_
      have hweight : enumerationWeight scale (enumeration entry.1 entry.2) ≤ 1 / scale := by
        rw [enumerationWeight]
        exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hscale.le)) hscale.le
      by_cases hentry : rankedPoint enumeration scale phase entry ∈ band
      · simpa only [test, Set.indicator_of_mem hentry, mul_one] using hweight
      · simp [test, hentry, hscale.le]
    _ ≤ (annulus.card : ℝ) / scale := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) hscale.le
    _ = _ := by
      change _ = (upper - lower) * ((annulus.card : ℝ) / (scale * (upper - lower)))
      field_simp [hscale.ne', (sub_pos.mpr hwidth).ne']

theorem rankedLaw_colour_realBand_eq_zero_of_annulusProportion_tendsto_zero
    {model : EnumerationPhaseModel} {enumerations : ℕ → Bool → ℕ → ℕ}
    {colour : Bool}
    (hlimit : model.HasRankedArrayLimit enumerations)
    (hinjective : ∀ index, Function.Injective (enumerations index colour))
    {lower upper : ℝ}
    (hsparse : Tendsto (fun index ↦ annulusProportion (range (enumerations index colour))
      lower upper (model.scale index)) atTop (𝓝 0)) :
    (model.law : Measure (RankedPhase PhaseProduct))
      {entry | entry.2.1 = colour ∧ entry.1.1 ∈ Ioo lower upper} = 0 := by
  classical
  let band : Set (RankedPhase PhaseProduct) :=
    {entry | entry.2.1 = colour ∧ entry.1.1 ∈ Ioo lower upper}
  change (model.law : Measure _) band = 0
  by_cases hwidth : lower < upper
  swap
  · simp only [band, Ioo_eq_empty hwidth, mem_empty_iff_false, and_false, ofPred_false,
      measure_empty]
  have hopen : IsOpen band :=
    ((isOpen_discrete ({colour} : Set Bool)).preimage (continuous_fst.comp continuous_snd)).inter
      (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst))
  let atomic (index : ℕ) := rankedAtomic (enumerations index) (model.scale index)
    (fun value ↦ value • model.frequency index)
  let weighted (test : RankedPhase PhaseProduct → ℝ) (index : ℕ) := ∑' entry : Bool × ℕ,
    let point := rankedPoint (enumerations index) (model.scale index)
      (fun value ↦ value • model.frequency index) entry
    Real.exp (-point.1.1) * test point
  have hintegral (index : ℕ) (hscale : 0 < model.scale index)
      (test : RankedPhase PhaseProduct → ℝ) :
      (∫ entry, test entry ∂atomic index) = weighted test index / model.scale index := by
    dsimp only [atomic]
    rw [integral_rankedAtomic _ hscale]
    simp only [weighted, enumerationWeight, tsum_div_const, div_mul_eq_mul_div, neg_div,
      rankedPoint]
  have hone : Tendsto (fun index ↦ weighted 1 index / model.scale index) atTop (𝓝 1) := by
    simpa [weighted, rankedPoint] using
      hlimit (1 : BoundedContinuousFunction (RankedPhase PhaseProduct) ℝ)
  have hfinite : ∀ᶠ index in atTop, 0 < model.scale index ∧ IsFiniteMeasure (atomic index) := by
    filter_upwards [hone.eventually_const_lt zero_lt_one] with index hindex
    have hscale : 0 < model.scale index :=
      ((div_pos_iff.mp hindex).resolve_right fun hneg ↦
        (tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le zero_le_one).not_gt hneg.1).2
    refine ⟨hscale, (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp ?_⟩
    by_contra htest
    have hpos : 0 < ∫ entry, (1 : ℝ) ∂atomic index :=
      (hintegral index hscale 1).symm ▸ hindex
    rw [integral_undef htest] at hpos
    exact (lt_irrefl 0) hpos
  let rows (index : ℕ) : FiniteMeasure (RankedPhase PhaseProduct) :=
    if h : IsFiniteMeasure (atomic index) then ⟨atomic index, h⟩ else 0
  have hrows : ∀ᶠ index in atTop, (rows index : Measure _) = atomic index :=
    hfinite.mono fun index hindex ↦ by simp [rows, hindex.2]
  have hweak : Tendsto rows atTop (𝓝 model.law.toFiniteMeasure) := by
    refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun test ↦ ?_
    have htest : Tendsto (fun index ↦ weighted test index / model.scale index) atTop
        (𝓝 (∫ entry, test entry ∂(model.law : Measure _))) := hlimit test
    refine htest.congr' ?_
    filter_upwards [hfinite, hrows] with index hindex hrow
    rw [hrow, hintegral index hindex.1]
  have hbound : ∀ᶠ index in atTop, (rows index : Measure _) band ≤
      ENNReal.ofReal ((upper - lower) * annulusProportion (range (enumerations index colour))
        lower upper (model.scale index)) := by
    filter_upwards [hfinite, hrows] with index hindex hrow
    have := hindex.2
    rw [hrow, ← ENNReal.ofReal_toReal (measure_ne_top (atomic index) band)]
    exact ENNReal.ofReal_le_ofReal
      (rankedAtomic_colour_realBand_le (hinjective index) hindex.1 _ hwidth)
  have hsmall : Tendsto (fun index ↦ (rows index : Measure _) band) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ zero_le) hbound
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.mul hsparse)
  have hmass : Tendsto (fun index ↦ (rows index : Measure (RankedPhase PhaseProduct)) univ)
      atTop (𝓝 1) := by
    simpa only [FiniteMeasure.ennreal_mass, ProbabilityMeasure.mass_toFiniteMeasure,
      ENNReal.coe_one] using ENNReal.tendsto_coe.mpr hweak.mass
  have hcompl : Tendsto (fun index ↦ (rows index : Measure _) bandᶜ) atTop (𝓝 1) := by
    simpa only [measure_compl hopen.measurableSet (measure_ne_top _ _), tsub_zero] using
      ENNReal.Tendsto.sub hmass hsmall (.inr ENNReal.zero_ne_top)
  have hlarge := FiniteMeasure.limsup_measure_closed_le_of_tendsto hweak hopen.isClosed_compl
  rw [hcompl.limsup_eq] at hlarge
  have hfull : (model.law : Measure _) bandᶜ = 1 :=
    le_antisymm ((measure_mono (subset_univ _)).trans_eq (measure_univ)) hlarge
  rw [← compl_compl band, measure_compl hopen.measurableSet.compl (measure_ne_top _ _),
    measure_univ, hfull, tsub_self]

end Erdos197.EnumerationPhaseModel

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
