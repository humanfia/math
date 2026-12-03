import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PhaseEquidistribution
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCounts
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PhaseLabelLimits
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCutoffLimit
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionRankedExtraction
import Mathlib.Analysis.SpecificLimits.Basic

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionCorrelationLimit.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory Set
open scoped Topology

namespace Erdos197

private theorem exists_phaseCharacter_root {scale : ℕ → ℝ} {frequency : ℕ → PhaseProduct}
    {group : AddSubgroup PhaseProduct}
    (hrates : HasPhaseRates scale frequency (phaseRelations (group : Set PhaseProduct)))
    (hroot : ∀ original order : ℕ, 0 < order → ∃ root : ℕ, ∀ index,
      order • frequency index root = frequency index original)
    (character : ℕ →₀ ℤ) (order : ℕ) (horder : 0 < order) :
    ∃ root : ℕ →₀ ℤ, ∀ phase ∈ group,
      order • phaseCharacter root phase = phaseCharacter character phase := by
  choose rootAt hrootAt using fun original ↦ hroot original order horder
  let root := character.mapDomain rootAt
  have hrow (index : ℕ) : order • phaseCharacter root (frequency index) =
      phaseCharacter character (frequency index) := by
    change order • phaseCharacter (character.mapDomain rootAt) (frequency index) = _
    rw [phaseCharacter_mapDomain]
    change order • phaseCharacterHom character (projectPhase rootAt (frequency index)) =
      phaseCharacterHom character (frequency index)
    have hproject : order • projectPhase rootAt (frequency index) = frequency index :=
      funext fun original ↦ hrootAt original index
    rw [← map_nsmul, hproject]
  have hdiff (phase : PhaseProduct) : phaseCharacter (order • root - character) phase =
      order • phaseCharacter root phase - phaseCharacter character phase := by
    rw [sub_eq_add_neg, phaseCharacter_add, phaseCharacter_neg, phaseCharacter_nsmul_left,
      ← sub_eq_add_neg]
  have hrel : order • root - character ∈ phaseRelations (group : Set PhaseProduct) := by
    by_contra hnot
    have hdiverge := (hrates (order • root - character)).2 hnot
    have hzero (index : ℕ) : scale index *
        ‖phaseCharacter (order • root - character) (frequency index)‖ = 0 := by
      rw [hdiff, hrow, sub_self, norm_zero, mul_zero]
    obtain ⟨index, hindex⟩ := (hdiverge.eventually_ge_atTop 1).exists
    exact one_pos.not_ge (hzero index ▸ hindex)
  exact ⟨root, fun phase hphase ↦ sub_eq_zero.mp ((hdiff phase).symm.trans (hrel phase hphase))⟩

theorem exists_subsequence_three_term_correlation_limit_and_phaseRelations
    {Label : Type*} [Countable Label]
    (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index)
    (hdiverge : Tendsto scale atTop atTop) (prescribed : ℕ → PhaseProduct)
    (hprescribed : HasPhaseRateDichotomy scale prescribed) (label : ℕ → Label → ℤ → ℝ)
    (hweight : ∀ index tag entry, label index tag entry ∈ Icc 0 1)
    (hband : ∀ tag, ∃ upper : ℝ, 0 < upper ∧
      ∀ index entry, label index tag entry ≠ 0 → (entry : ℝ) / scale index ∈ Ioc 0 upper) :
    ∃ (subsequence : ℕ → ℕ) (frequency : ℕ → PhaseProduct)
      (group : AddSubgroup PhaseProduct) (shift : PhaseProduct) (haar : Measure PhaseProduct)
      (density : Label → ℝ × PhaseProduct → ℝ) (coordinate : ℕ → ℕ),
      (∀ phase, (∀ character ∈ phaseRelations (group : Set PhaseProduct),
        phaseCharacter character phase = 0) → phase ∈ group) ∧
      StrictMono subsequence ∧ IsClosed (group : Set PhaseProduct) ∧ shift ∈ group ∧
      haar univ = 1 ∧ (∀ᵐ phase ∂haar, phase ∈ group) ∧
      (∀ phase ∈ group, Measure.map (fun value ↦ phase + value) haar = haar) ∧
      (∀ entry : ℤ, Tendsto (fun index ↦ entry • frequency index) atTop (𝓝 (entry • shift))) ∧
      (∀ index, projectPhase coordinate (frequency index) = prescribed (subsequence index)) ∧
      (∀ modulus : ℕ, 0 < modulus → ∃ ordinary : ℕ, ∀ index,
        frequency index ordinary = ((1 / (modulus : ℝ) : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ character : ℕ →₀ ℤ,
        let rate := fun index ↦
          scale (subsequence index) * ‖phaseCharacter character (frequency index)‖
        ((∀ phase ∈ group, phaseCharacter character phase = 0) → Tendsto rate atTop (𝓝 0)) ∧
        ((∃ phase ∈ group, phaseCharacter character phase ≠ 0) → Tendsto rate atTop atTop)) ∧
      (∀ (character : ℕ →₀ ℤ) (order : ℕ), 0 < order → ∃ root : ℕ →₀ ℤ,
        ∀ phase ∈ group, order • phaseCharacter root phase = phaseCharacter character phase) ∧
      (∀ tag, Measurable (density tag) ∧ ∀ point, density tag point ∈ Icc 0 1) ∧
      (∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
        Tendsto (fun index ↦ (∑' entry : ℤ,
          if 0 < entry then test (phaseSample (scale (subsequence index)) (frequency index) entry)
          else 0) / scale (subsequence index)) atTop
          (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar))) ∧
      (∀ tag (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
        Tendsto (fun index ↦ (∑' entry : ℤ, label (subsequence index) tag entry *
          test (phaseSample (scale (subsequence index)) (frequency index) entry)) /
            scale (subsequence index)) atTop
          (𝓝 (∫ point, density tag point * test point ∂(volume : Measure ℝ).prod haar))) ∧
      (∀ first middle last,
        Tendsto (fun index ↦ (∑' pair : ℤ × ℤ,
          label (subsequence index) first pair.1 * label (subsequence index) middle pair.2 *
            label (subsequence index) last (progressionReflection pair.1 pair.2)) /
              (scale (subsequence index)) ^ 2) atTop
          (𝓝 (∫ pair, density first pair.1 * density middle pair.2 *
            density last (progressionReflection pair.1 pair.2)
              ∂((volume : Measure ℝ).prod haar).prod ((volume : Measure ℝ).prod haar)))) := by
  let cutoff (cut : ℕ) : ℝ := 1 / ((cut : ℝ) + 1)
  have hcutoffPos (cut : ℕ) : 0 < cutoff cut := by dsimp [cutoff]; positivity
  have hcutoff : Tendsto cutoff atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨driftSub, driftFrequency, shift, coordinate, hdriftSub, hshift, hrate, hproject,
    hordinary, hroot, hretain⟩ :=
    exists_subsequence_hasPhaseRateDichotomy_of_rankedDft scale hscale hdiverge prescribed
      hprescribed (cutoffLabel scale label cutoff)
  let driftScale := scale ∘ driftSub
  let driftLabel := label ∘ driftSub
  obtain ⟨group, haar, hmem, hclosed, hshiftGroup, hrates, hmass, hhaar, hinvariant, hambient⟩ :=
    exists_tendsto_phaseSample_and_phaseRelations_of_hasPhaseRateDichotomy driftScale
      (fun index ↦ hscale (driftSub index)) (hdiverge.comp hdriftSub.tendsto_atTop)
      driftFrequency shift hshift hrate
  let : IsProbabilityMeasure haar := ⟨hmass⟩
  have hcutBand (tag : Label × Option ℕ) : ∃ upper : ℝ, 0 < upper ∧ ∀ index entry,
      cutoffLabel driftScale driftLabel cutoff index tag entry ≠ 0 →
        (entry : ℝ) / driftScale index ∈ Ioc 0 upper := by
    obtain ⟨upper, hupper, hsupport⟩ := hband tag.1
    refine ⟨upper, hupper, fun index entry hne ↦ ?_⟩
    rcases tag with ⟨tag, _ | cut⟩
    · exact hsupport (driftSub index) entry hne
    · obtain ⟨hlower, hle⟩ := cutoffLabel_mem_Ioc_of_ne_zero hcutoffPos
        (fun row entry ↦ hsupport (driftSub row) entry) hne
      exact ⟨(half_pos (hcutoffPos cut)).trans hlower, hle⟩
  obtain ⟨weakSub, density, hweakSub, hdensity, hweak⟩ :=
    exists_subsequence_tendsto_integral_mul_of_tendsto_positive_sum haar driftScale
      (fun index ↦ hscale (driftSub index)) (fun index entry ↦ entry • driftFrequency index)
      (cutoffLabel driftScale driftLabel cutoff)
      (cutoffLabel_mem_Icc driftScale driftLabel cutoff (fun index ↦ hweight (driftSub index)))
      hcutBand hambient
  let subsequence := driftSub ∘ weakSub
  let frequency := driftFrequency ∘ weakSub
  have hsub : StrictMono subsequence := hdriftSub.comp hweakSub
  have hfinalBand (tag : Label) : ∃ upper : ℝ, 0 < upper ∧ ∀ index entry,
      label (subsequence index) tag entry ≠ 0 →
        (entry : ℝ) / scale (subsequence index) ∈ Ioc 0 upper := by
    obtain ⟨upper, hupper, hsupport⟩ := hband tag
    exact ⟨upper, hupper, fun index ↦ hsupport (subsequence index)⟩
  have hfinalRates : HasPhaseRates (scale ∘ subsequence) frequency
      (phaseRelations (group : Set PhaseProduct)) := fun character ↦
    ⟨fun hrel ↦ ((hrates character).1 hrel).comp hweakSub.tendsto_atTop,
      fun hrel ↦ ((hrates character).2 hrel).comp hweakSub.tendsto_atTop⟩
  have hfinalRoot (original order : ℕ) (horder : 0 < order) : ∃ root : ℕ, ∀ index,
      order • frequency index root = frequency index original := by
    obtain ⟨root, hroot⟩ := hroot original order horder
    exact ⟨root, fun index ↦ hroot (weakSub index)⟩
  have hfinalRetain (length : ℕ) (tag : Label) (cut rank : ℕ) :
      ∃ (character : ℕ →₀ ℤ) (drift : ℝ), ∀ index,
        progressionSpectralSeed (scale ∘ subsequence)
            (cutoffLabel (scale ∘ subsequence) (label ∘ subsequence) cutoff)
            length (tag, some cut) rank index = phaseCharacter character (frequency index) +
          ((drift / scale (subsequence index) : ℝ) : AddCircle (1 : ℝ)) := by
    obtain ⟨character, drift, hseed⟩ := hretain length (tag, some cut) rank
    exact ⟨character, drift, fun index ↦ hseed (weakSub index)⟩
  have hfinalAmbient test ht hc := (hambient test ht hc).comp hweakSub.tendsto_atTop
  have hcount := tendsto_progressionCount_integral_of_retainedCutoffLabels (scale ∘ subsequence)
    (fun index ↦ hscale (subsequence index)) (hdiverge.comp hsub.tendsto_atTop)
    frequency group hclosed haar hhaar hinvariant (label ∘ subsequence)
    (fun index ↦ hweight (subsequence index)) hfinalBand hcutoffPos hcutoff density hdensity
    hfinalAmbient hweak (fun length _ ↦ hfinalRetain length)
  refine ⟨subsequence, frequency, group, shift, haar, fun tag ↦ density (tag, none), coordinate,
    hmem, hsub, hclosed, hshiftGroup, hmass, hhaar, hinvariant, ?_,
    fun index ↦ hproject (weakSub index), ?_, ?_,
    exists_phaseCharacter_root hfinalRates hfinalRoot, fun tag ↦ hdensity (tag, none),
    hfinalAmbient, fun tag ↦ hweak (tag, none), hcount⟩
  · intro entry
    exact ((continuous_const_smul entry).tendsto shift).comp (hshift.comp hweakSub.tendsto_atTop)
  · intro modulus hmodulus
    obtain ⟨ordinary, hordinary⟩ := hordinary modulus hmodulus
    exact ⟨ordinary, fun index ↦ hordinary (weakSub index)⟩
  · intro character
    exact ⟨(hfinalRates character).1,
      fun hnonzero ↦ (hfinalRates character).2 (not_mem_phaseRelations_iff.mpr hnonzero)⟩

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
