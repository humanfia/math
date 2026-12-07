import Submission.SieveProgressionOrientation

namespace Submission.SieveWTrickedProgression

open Submission.SieveProgressionDifferences
open Submission.SieveProgressionOrientation

theorem exists_wTrickedPrimeProgression_of_positive_blockProgression
    {length ambient modulus residue : ℕ} (hLength : 2 ≤ length)
    (hAmbient : 0 < ambient) (sparse : ZMod ambient → ℝ)
    (start step : ZMod ambient) (hStep : step ≠ 0)
    (hProgression : ∀ index : Fin length,
      0 < sparse (start + (index.val : ZMod ambient) * step))
    (hPrimeSupport : ∀ value : ZMod ambient,
      0 < sparse value → (modulus * value.val + residue).Prime)
    {base width : ℕ} (hShort : 2 * width ≤ ambient)
    (hIntervalSupport : ∀ value : ZMod ambient,
      0 < sparse value → base ≤ value.val ∧ value.val < base + width) :
    ∃ first difference : ℕ,
      1 ≤ difference ∧
        ∀ index : ℕ, index < length →
          (modulus * (first + difference * index) + residue).Prime := by
  have hRepresentativePrime : ∀ index : Fin length,
      (modulus * progressionRepresentative start step index.val + residue).Prime := by
    intro index
    have hPrime := hPrimeSupport
      (start + (index.val : ZMod ambient) * step) (hProgression index)
    simpa only [progressionRepresentative] using hPrime
  have hRepresentativeInterval : ∀ index : Fin length,
      base ≤ progressionRepresentative start step index.val ∧
        progressionRepresentative start step index.val < base + width := by
    intro index
    have hInterval := hIntervalSupport
      (start + (index.val : ZMod ambient) * step) (hProgression index)
    simpa only [progressionRepresentative] using hInterval
  obtain ⟨first, difference, hDifference, hReindex⟩ :=
    exists_positive_naturalProgression_reindex hLength hAmbient start step hStep
      hShort hRepresentativeInterval
  refine ⟨first, difference, hDifference, ?_⟩
  intro index hIndex
  obtain ⟨original, hOriginal, hRepresentative⟩ := hReindex index hIndex
  have hPrime := hRepresentativePrime ⟨original, hOriginal⟩
  simpa only [hRepresentative] using hPrime

end Submission.SieveWTrickedProgression
