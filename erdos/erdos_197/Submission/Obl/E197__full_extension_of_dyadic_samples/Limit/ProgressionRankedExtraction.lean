module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCyclic
public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PhaseDrift

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionRankedExtraction.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter
open Filter
open scoped Topology

namespace Erdos197

theorem exists_subsequence_hasPhaseRateDichotomy_of_rankedDft {Label : Type*} [Countable Label]
    (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    (prescribed : ℕ → PhaseProduct) (hprescribed : HasPhaseRateDichotomy scale prescribed)
    (label : ℕ → Label → ℤ → ℝ) :
    ∃ (subsequence : ℕ → ℕ) (frequency : ℕ → PhaseProduct) (shift : PhaseProduct)
      (coordinate : ℕ → ℕ),
      StrictMono subsequence ∧ Tendsto frequency atTop (𝓝 shift) ∧
      HasPhaseRateDichotomy (scale ∘ subsequence) frequency ∧
      (∀ index, projectPhase coordinate (frequency index) = prescribed (subsequence index)) ∧
      (∀ modulus : ℕ, 0 < modulus → ∃ ordinary : ℕ, ∀ index,
        frequency index ordinary = ((1 / (modulus : ℝ) : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ original order : ℕ, 0 < order → ∃ root : ℕ, ∀ index,
        order • frequency index root = frequency index original) ∧
      (∀ (length : ℕ) (tag : Label) (rank : ℕ), ∃ (character : ℕ →₀ ℤ) (drift : ℝ), ∀ index,
        progressionSpectralSeed scale label length tag rank (subsequence index) =
          phaseCharacter character (frequency index) +
            ((drift / scale (subsequence index) : ℝ) : AddCircle (1 : ℝ))) := by
  obtain ⟨raw, positions, _, _, hseed⟩ :=
    exists_progressionSpectralSeed_coordinates scale label prescribed
  obtain ⟨subsequence, frequency, shift, coordinate, seedCoordinate, drift, hsub, hshift, hrate,
    hproject, hordinary, hretained, hroot⟩ :=
    exists_subsequence_hasPhaseRateDichotomy_of_prescribed scale hscale hdiverge prescribed
      hprescribed raw
  refine ⟨subsequence, frequency, shift, coordinate, hsub, hshift, hrate, hproject, hordinary,
    hroot, fun length tag rank ↦ ?_⟩
  let position := positions (.inr (length, tag, rank))
  refine ⟨Finsupp.single (seedCoordinate position) 1, drift position, fun index ↦ ?_⟩
  rw [phaseCharacter, Finsupp.sum_single_index (zero_zsmul _), one_zsmul,
    ← hretained position index]
  exact (hseed (subsequence index) length tag rank).symm

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
