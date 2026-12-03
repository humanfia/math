import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.Metrizable.Basic
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.FiniteMeasure
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.WeakMeasures
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Sequences
import Mathlib.Topology.UrysohnsLemma

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/MeasureTheory/Measure/WeakDensityLimits.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues (measure_le_of_integral_le_of_hasCompactSupport)

open _root_.Filter
open Filter Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

open _root_.MeasureTheory

private theorem exists_finiteMeasure_mass_le_of_le {Space : Type*}
    [TopologicalSpace Space] [MetrizableSpace Space] [LocallyCompactSpace Space]
    [MeasurableSpace Space] [BorelSpace Space]
    (samples : ℕ → Measure Space) (base : Measure Space)
    (hlocallyFinite : ∀ index, IsLocallyFiniteMeasure (samples index))
    (label : ℕ → Measure Space) (hle : ∀ index, label index ≤ samples index)
    {band : Set Space} (hband : IsCompact band) (hsupport : ∀ index, label index bandᶜ = 0)
    (hweak : ∀ test : Space → ℝ, Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ ∫ point, test point ∂samples index) atTop
        (𝓝 (∫ point, test point ∂base))) :
    ∃ (bound : ℝ≥0) (rows : ℕ → {measure : FiniteMeasure band | measure.mass ≤ bound}),
      ∀ index, (rows index).val.val.map Subtype.val = label index := by
  have hbandMeas := hband.isClosed.measurableSet
  have hemb := MeasurableEmbedding.subtype_coe hbandMeas
  obtain ⟨bump, hone, hsupp, _, hbdd⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hband isOpen_univ (subset_univ band)
  obtain ⟨bound, hbound⟩ := (hweak bump bump.continuous hsupp).bddAbove_range
  have hmass (index : ℕ) : (label index).real band ≤ max bound 0 := by
    let := hlocallyFinite index
    have hfinite := hband.measure_ne_top (μ := samples index)
    calc
      (label index).real band ≤ (samples index).real band :=
        ENNReal.toReal_mono hfinite (hle index band)
      _ ≤ ∫ point, bump point ∂samples index := by
        have hint : Integrable bump (samples index) :=
          bump.continuous.integrable_of_hasCompactSupport hsupp
        have hnonneg : 0 ≤ (bump : Space → ℝ) := fun point ↦ (hbdd point).1
        have hmajor := hint.measure_le_integral (Eventually.of_forall hnonneg)
          (fun point hp ↦ (hone hp).ge)
        simpa only [Measure.real, ENNReal.toReal_ofReal (integral_nonneg hnonneg)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hmajor
      _ ≤ bound := hbound (mem_range_self index)
      _ ≤ max bound 0 := le_max_left ..
  let rows (index : ℕ) : FiniteMeasure band :=
    ⟨(label index).comap Subtype.val, ⟨by
      let := hlocallyFinite index
      rw [hemb.comap_apply, Subtype.coe_image_univ]
      exact (hle index band).trans_lt (hband.measure_lt_top (μ := samples index))⟩⟩
  have hrows (index : ℕ) : (rows index).mass ≤ (⟨max bound 0, le_max_right ..⟩ : ℝ≥0) := by
    change ((rows index).mass : ℝ) ≤ max bound 0
    rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass]
    change ((label index).comap Subtype.val univ).toReal ≤ max bound 0
    rw [hemb.comap_apply, Subtype.coe_image_univ]
    exact hmass index
  refine ⟨⟨max bound 0, le_max_right ..⟩, fun index ↦ ⟨rows index, hrows index⟩, ?_⟩
  intro index
  change ((label index).comap Subtype.val).map Subtype.val = label index
  rw [hemb.map_comap, Subtype.range_coe]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact hsupport index

theorem exists_subsequence_tendsto_integral_of_le_of_isCompact
    {Space Label : Type*} [TopologicalSpace Space] [MetrizableSpace Space]
    [LocallyCompactSpace Space]
    [MeasurableSpace Space] [BorelSpace Space] [Countable Label]
    (samples : ℕ → Measure Space) (base : Measure Space)
    (hlocallyFinite : ∀ index, IsLocallyFiniteMeasure (samples index))
    (label : ℕ → Label → Measure Space) (hle : ∀ index tag, label index tag ≤ samples index)
    (hsupport : ∀ tag, ∃ band : Set Space, IsCompact band ∧
      ∀ index, label index tag bandᶜ = 0)
    (hweak : ∀ test : Space → ℝ, Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ ∫ point, test point ∂samples index) atTop
        (𝓝 (∫ point, test point ∂base))) :
    ∃ (subsequence : ℕ → ℕ) (limits : Label → FiniteMeasure Space),
      StrictMono subsequence ∧ ∀ tag (test : Space → ℝ), Continuous test →
        Tendsto (fun index ↦ ∫ point, test point ∂label (subsequence index) tag) atTop
          (𝓝 (∫ point, test point ∂(limits tag : Measure Space))) := by
  classical
  choose band hcompact hband using hsupport
  choose bound rows hrows using fun tag ↦ exists_finiteMeasure_mass_le_of_le samples base
    hlocallyFinite (fun index ↦ label index tag) (fun index ↦ hle index tag)
    (hcompact tag) (hband tag) hweak
  let (tag : Label) : CompactSpace (band tag) := isCompact_iff_compactSpace.mp (hcompact tag)
  let MassBound (tag : Label) := {measure : FiniteMeasure (band tag) | measure.mass ≤ bound tag}
  let (tag : Label) : CompactSpace (MassBound tag) :=
    isCompact_iff_compactSpace.mp
      (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (band tag) (bound tag))
  let (tag : Label) : FirstCountableTopology (MassBound tag) :=
    firstCountableTopology_finiteMeasure_mass_le (bound tag)
  let sequence (index : ℕ) : ∀ tag, MassBound tag := fun tag ↦ rows tag index
  obtain ⟨limit, subsequence, hmono, hlim⟩ := CompactSpace.tendsto_subseq sequence
  let embedding (tag : Label) :=
    MeasurableEmbedding.subtype_coe (hcompact tag).isClosed.measurableSet
  refine ⟨subsequence, fun tag ↦ (limit tag).val.map Subtype.val, hmono, ?_⟩
  intro tag test htest
  simp only [FiniteMeasure.toMeasure_map, ← hrows tag, (embedding tag).integral_map]
  let restricted : C(band tag, ℝ) := ⟨test ∘ Subtype.val, htest.comp continuous_subtype_val⟩
  exact (FiniteMeasure.continuous_integral_continuousMap restricted).continuousAt.tendsto.comp
    (continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hlim) tag))

theorem exists_subsequence_tendsto_integral_mul_of_le_of_isCompact
    {Space Label : Type*} [TopologicalSpace Space] [MetrizableSpace Space]
    [LocallyCompactSpace Space] [SecondCountableTopology Space]
    [MeasurableSpace Space] [BorelSpace Space] [Countable Label]
    (samples : ℕ → Measure Space) (base : Measure Space)
    [IsLocallyFiniteMeasure base]
    (hlocallyFinite : ∀ index, IsLocallyFiniteMeasure (samples index))
    (label : ℕ → Label → Measure Space) (hle : ∀ index tag, label index tag ≤ samples index)
    (hsupport : ∀ tag, ∃ band : Set Space, IsCompact band ∧
      ∀ index, label index tag bandᶜ = 0)
    (hweak : ∀ test : Space → ℝ, Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ ∫ point, test point ∂samples index) atTop
        (𝓝 (∫ point, test point ∂base))) :
    ∃ (subsequence : ℕ → ℕ) (density : Label → Space → ℝ),
      StrictMono subsequence ∧
      (∀ tag, Measurable (density tag) ∧ ∀ point, density tag point ∈ Icc 0 1) ∧
      (∀ tag (test : Space → ℝ), Continuous test →
        Tendsto (fun index ↦ ∫ point, test point ∂label (subsequence index) tag) atTop
          (𝓝 (∫ point, density tag point * test point ∂base))) := by
  obtain ⟨subsequence, limits, hmono, hlim⟩ :=
    exists_subsequence_tendsto_integral_of_le_of_isCompact samples base hlocallyFinite label hle
      hsupport hweak
  have hdom (tag : Label) : (limits tag : Measure Space) ≤ base := by
    apply measure_le_of_integral_le_of_hasCompactSupport
    intro test htest hsupp hnonneg
    refine le_of_tendsto_of_tendsto (hlim tag test htest)
      ((hweak test htest hsupp).comp hmono.tendsto_atTop) (Eventually.of_forall fun index ↦ ?_)
    let := hlocallyFinite (subsequence index)
    exact integral_mono_measure (hle (subsequence index) tag) (Eventually.of_forall hnonneg)
      (htest.integrable_of_hasCompactSupport hsupp)
  let derivative (tag : Label) := (limits tag : Measure Space).rnDeriv base
  let density (tag : Label) (point : Space) := min (derivative tag point).toReal 1
  refine ⟨subsequence, density, hmono, fun tag ↦ ⟨?_, ?_⟩, ?_⟩
  · exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal).min measurable_const
  · intro point
    exact ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right ..⟩
  · intro tag test htest
    have heq : (fun point ↦ density tag point * test point) =ᵐ[base]
        fun point ↦ (derivative tag point).toReal * test point := by
      filter_upwards [Measure.rnDeriv_le_one_of_le (hdom tag)] with point hp
      change min (derivative tag point).toReal 1 * test point = _
      have hpoint : derivative tag point ≤ 1 := hp
      rw [min_eq_left (by simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top hpoint)]
    rw [integral_congr_ae heq, integral_toReal_rnDeriv_mul (hdom tag).absolutelyContinuous]
    exact hlim tag test htest

end MeasureTheory

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
