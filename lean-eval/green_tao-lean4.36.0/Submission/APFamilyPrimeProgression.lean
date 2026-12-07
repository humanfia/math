import Submission.APFamilySievePseudorandom
import Submission.SieveBlockPrimeFunction
import Submission.SieveWTrickedProgression

namespace Submission.APFamilyPrimeProgression

noncomputable section

open scoped Topology

open Filter
open Submission.APFamilyRelativeSzemeredi
open Submission.APFamilySievePseudorandom
open Submission.SieveBlockPrimeFunction
open Submission.SieveCutoffPrimeWeight
open Submission.SieveDenseBlock
open Submission.SieveMajorant
open Submission.SieveWTrickedProgression

theorem eventually_exists_wTrickedPrimeProgression
    (rank : ℕ) (hRank : 0 < rank) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ᶠ ambient : ℕ in atTop,
        ambient.Prime →
          ∃ residue first difference : ℕ,
            1 ≤ difference ∧
              ∀ index : ℕ, index < rank + 2 →
                (primorial cutoff * (first + difference * index) + residue).Prime := by
  let length := rank + 2
  let exponent := familySieveExponent rank
  let density := blockPrimeDensity length exponent
  have hLength : 2 ≤ length := by omega
  have hLengthPositive : 0 < length := by omega
  have hExponent : 0 < exponent := by
    simpa only [exponent] using familySieveExponent_pos rank
  have hExponentOne : exponent < 1 := by
    simpa only [exponent] using familySieveExponent_lt_one rank
  have hDensity : 0 < density := by
    exact blockPrimeDensity_pos length hExponent
  have hDensityUpper : density ≤ 1 :=
    blockPrimeDensity_le_one length hExponent hExponentOne
  obtain ⟨modulusThreshold, errorThreshold, hErrorThreshold, hRelative⟩ :=
    exists_relative_progression_parameters
      rank hRank hDensity hDensityUpper
  have hPseudorandom :=
    eventually_primorialEnvelopingMajorant_familyPseudorandomWithin
      rank hErrorThreshold
  filter_upwards [hPseudorandom, eventually_ge_atTop 2]
    with cutoff hPseudorandom hCutoff
  have hPrimorial : 1 < primorial cutoff := calc
    1 < primorial 2 := by norm_num
    _ ≤ primorial cutoff := primorial_mono hCutoff
  have hBlock := eventually_exists_blockPrimeFunction
    length hLengthPositive hExponent hExponentOne hPrimorial
  filter_upwards [hPseudorandom, hBlock, eventually_gt_atTop modulusThreshold]
    with ambient hPseudorandom hBlock hThreshold
  intro hAmbientPrime
  letI : Fact ambient.Prime := ⟨hAmbientPrime⟩
  obtain ⟨residue, blockIndex, hResiduePositive, _hResidueBound,
      hResidueCoprime, _hBlockIndex, hSparseMean, hSparseNonnegative,
      hSparseMajorized, hPrimeSupport, hIntervalSupport⟩ :=
    hBlock hAmbientPrime.pos
  let sparse : ZMod ambient → ℝ :=
    blockRestriction length blockIndex
      (cutoffPrimeWeight exponent (primorial cutoff) residue)
  have hMajorant := hPseudorandom hAmbientPrime.pos
    hResiduePositive hResidueCoprime
  obtain ⟨start, step, hStep, hProgression⟩ :=
    hRelative ambient hThreshold hMajorant le_rfl hSparseNonnegative
      hSparseMajorized hSparseMean
  have hShort : 2 * blockWidth length ambient ≤ ambient := calc
    2 * blockWidth length ambient = 2 * 1 * blockWidth length ambient := by ring
    _ ≤ 2 * length * blockWidth length ambient :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
    _ ≤ ambient := two_mul_length_mul_blockWidth_le length ambient
  obtain ⟨first, difference, hDifference, hPrimes⟩ :=
    exists_wTrickedPrimeProgression_of_positive_blockProgression
      hLength hAmbientPrime.pos sparse start step hStep hProgression
      hPrimeSupport hShort (base := blockIndex * blockWidth length ambient)
      (by
        intro value hValue
        simpa only [Nat.add_mul, one_mul, Nat.add_assoc] using
          hIntervalSupport value hValue)
  refine ⟨residue, first, difference, hDifference, ?_⟩
  simpa only [length, exponent, density, sparse] using hPrimes

end

end Submission.APFamilyPrimeProgression
