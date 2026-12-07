import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionLimit
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCutoffAssembly
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionReflectionMeasure

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionCutoffLimit.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory Set
open scoped Topology

namespace Erdos197

theorem tendsto_progressionCount_integral_of_positiveCutoffs {Label : Type*}
    (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    (frequency : ℕ → PhaseProduct) (group : AddSubgroup PhaseProduct)
    (hclosed : IsClosed (group : Set PhaseProduct)) (haar : Measure PhaseProduct)
    [IsProbabilityMeasure haar] (hhaar : ∀ᵐ phase ∂haar, phase ∈ group)
    (hinvariant : ∀ phase ∈ group, Measure.map (fun value ↦ phase + value) haar = haar)
    (label : ℕ → Label → ℤ → ℝ) (hweight : ∀ index tag entry, label index tag entry ∈ Icc 0 1)
    (hband : ∀ tag, ∃ upper : ℝ, 0 < upper ∧ ∀ index entry, label index tag entry ≠ 0 →
      (entry : ℝ) / scale index ∈ Ioc 0 upper)
    {cutoff : ℕ → ℝ} (hcutoffPos : ∀ cut, 0 < cutoff cut)
    (density : Label × Option ℕ → ℝ × PhaseProduct → ℝ)
    (hdensity : ∀ tag, Measurable (density tag) ∧ ∀ point, density tag point ∈ Icc 0 1)
    (hbase : ∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, if 0 < entry then
        test (phaseSample (scale index) (frequency index) entry) else 0) / scale index) atTop
        (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar)))
    (hweak : ∀ tag (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, cutoffLabel scale label cutoff index tag entry *
        test (phaseSample (scale index) (frequency index) entry)) / scale index) atTop
        (𝓝 (∫ point, density tag point * test point ∂(volume : Measure ℝ).prod haar)))
    (hretain : ∀ (length : ℕ), 0 < length → ∀ (tag : Label) (cut rank : ℕ),
      ∃ (character : ℕ →₀ ℤ) (drift : ℝ), ∀ index,
        progressionSpectralSeed scale (cutoffLabel scale label cutoff) length (tag, some cut)
          rank index = phaseCharacter character (frequency index) +
            ((drift / scale index : ℝ) : AddCircle (1 : ℝ))) :
    ∀ cut first middle last,
      let tag := fun original : Label ↦ (original, some cut)
      let weight := fun index original ↦ cutoffLabel scale label cutoff index (tag original)
      let base := (volume : Measure ℝ).prod haar
      Tendsto (fun index ↦ progressionCount (scale index) (weight index first)
        (weight index middle) (weight index last)) atTop
        (𝓝 (∫ pair, density (tag first) pair.1 * density (tag middle) pair.2 *
          density (tag last) (progressionReflection pair.1 pair.2) ∂base.prod base)) := by
  intro cut
  let tag := fun original : Label ↦ (original, some cut)
  let weight := fun index original ↦ cutoffLabel scale label cutoff index (tag original)
  have hpositiveBand (original : Label) : ∃ lower upper : ℝ,
      0 < lower ∧ lower < upper ∧ ∀ index entry,
        weight index original entry ≠ 0 → (entry : ℝ) / scale index ∈ Icc lower upper := by
    obtain ⟨upper, _, hupper⟩ := hband original
    refine ⟨cutoff cut / 2, max upper (cutoff cut / 2 + 1), half_pos (hcutoffPos cut), ?_, ?_⟩
    · exact (lt_add_one _).trans_le (le_max_right _ _)
    · intro index entry hne
      have hmem := cutoffLabel_mem_Ioc_of_ne_zero hcutoffPos hupper hne
      exact ⟨hmem.1.le, hmem.2.trans (le_max_left _ _)⟩
  exact tendsto_progressionCount_integral_of_positiveBand scale hscale hdiverge id strictMono_id
    frequency group hclosed haar hhaar hinvariant weight
    (fun index original entry ↦
      cutoffLabel_mem_Icc scale label cutoff hweight index (tag original) entry)
    hpositiveBand (density ∘ tag) (fun original ↦ hdensity (tag original)) hbase
    (fun original ↦ hweak (tag original)) (fun length hlength original rank ↦
      hretain length hlength original cut rank)

theorem tendsto_progressionCount_integral_of_retainedCutoffLabels {Label : Type*}
    (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    (frequency : ℕ → PhaseProduct) (group : AddSubgroup PhaseProduct)
    (hclosed : IsClosed (group : Set PhaseProduct)) (haar : Measure PhaseProduct)
    [IsProbabilityMeasure haar] (hhaar : ∀ᵐ phase ∂haar, phase ∈ group)
    (hinvariant : ∀ phase ∈ group, Measure.map (fun value ↦ phase + value) haar = haar)
    (label : ℕ → Label → ℤ → ℝ) (hweight : ∀ index tag entry, label index tag entry ∈ Icc 0 1)
    (hband : ∀ tag, ∃ upper : ℝ, 0 < upper ∧ ∀ index entry, label index tag entry ≠ 0 →
      (entry : ℝ) / scale index ∈ Ioc 0 upper)
    {cutoff : ℕ → ℝ} (hcutoffPos : ∀ cut, 0 < cutoff cut) (hcutoff : Tendsto cutoff atTop (𝓝 0))
    (density : Label × Option ℕ → ℝ × PhaseProduct → ℝ)
    (hdensity : ∀ tag, Measurable (density tag) ∧ ∀ point, density tag point ∈ Icc 0 1)
    (hbase : ∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, if 0 < entry then
        test (phaseSample (scale index) (frequency index) entry) else 0) / scale index) atTop
        (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar)))
    (hweak : ∀ tag (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, cutoffLabel scale label cutoff index tag entry *
        test (phaseSample (scale index) (frequency index) entry)) / scale index) atTop
        (𝓝 (∫ point, density tag point * test point ∂(volume : Measure ℝ).prod haar)))
    (hretain : ∀ (length : ℕ), 0 < length → ∀ (tag : Label) (cut rank : ℕ),
      ∃ (character : ℕ →₀ ℤ) (drift : ℝ), ∀ index,
        progressionSpectralSeed scale (cutoffLabel scale label cutoff) length (tag, some cut)
          rank index = phaseCharacter character (frequency index) +
            ((drift / scale index : ℝ) : AddCircle (1 : ℝ))) :
    ∀ first middle last,
      let base := (volume : Measure ℝ).prod haar
      Tendsto (fun index ↦ progressionCount (scale index) (label index first)
        (label index middle) (label index last)) atTop
        (𝓝 (∫ pair, density (first, none) pair.1 * density (middle, none) pair.2 *
          density (last, none) (progressionReflection pair.1 pair.2) ∂base.prod base)) := by
  have hcount := tendsto_progressionCount_integral_of_positiveCutoffs scale hscale hdiverge
    frequency group hclosed haar hhaar hinvariant label hweight hband hcutoffPos density hdensity
    hbase hweak hretain
  exact tendsto_progressionCount_integral_of_cutoffLabels haar scale hscale hdiverge
    (fun index (entry : ℤ) ↦ entry • frequency index) label hweight hband hcutoffPos hcutoff
    density hdensity (reflect := fun pair ↦ progressionReflection pair.1 pair.2)
    (quasiMeasurePreserving_progressionReflection group hclosed haar hhaar hinvariant) hweak hcount

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
