import Submission.SieveDenseBlock

open scoped BigOperators Topology

namespace Submission.SieveBlockPrimeFunction

open Filter Finset
open Submission.FiniteAverage
open Submission.SieveCutoffPrimeMean
open Submission.SieveCutoffPrimeWeight
open Submission.SieveDenseBlock
open Submission.SieveMajorant
open Submission.SievePrimorialLatticeDiagonal

noncomputable def blockPrimeDensity (length : ℕ) (exponent : ℝ) : ℝ :=
  cutoffPrimeMeanLowerBound exponent / (blockPartCount length + 1)

lemma blockPrimeDensity_pos
    (length : ℕ) {exponent : ℝ} (hExponent : 0 < exponent) :
    0 < blockPrimeDensity length exponent := by
  unfold blockPrimeDensity
  positivity [cutoffPrimeMeanLowerBound_pos hExponent]

lemma blockPrimeDensity_le_one
    (length : ℕ) {exponent : ℝ}
    (hExponent : 0 < exponent) (hExponentOne : exponent < 1) :
    blockPrimeDensity length exponent ≤ 1 := by
  unfold blockPrimeDensity
  exact (div_le_self (cutoffPrimeMeanLowerBound_pos hExponent).le
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (blockPartCount length)) :
      (1 : ℝ) ≤ blockPartCount length + 1)).trans
      (cutoffPrimeMeanLowerBound_le_one hExponent hExponentOne)

lemma two_mul_length_mul_blockWidth_le
    (length ambient : ℕ) :
    2 * length * blockWidth length ambient ≤ ambient := by
  by_cases hLength : length = 0
  · simp [hLength]
  · have hParts : 2 * length ≤ blockPartCount length := by
      unfold blockPartCount
      omega
    calc
      2 * length * blockWidth length ambient ≤
          blockPartCount length * blockWidth length ambient :=
        Nat.mul_le_mul_right (blockWidth length ambient) hParts
      _ ≤ ambient := by
        unfold blockWidth
        exact Nat.mul_div_le ambient (blockPartCount length)

theorem eventually_exists_blockPrimeFunction
    (length : ℕ) (hLength : 0 < length)
    {exponent : ℝ} (hExponent : 0 < exponent) (hExponentOne : exponent < 1)
    {modulus : ℕ} (hModulus : 1 < modulus) :
    ∀ᶠ ambient : ℕ in atTop,
      ∀ hAmbient : 0 < ambient,
        ∃ residue index : ℕ,
          0 < residue ∧ residue < modulus ∧ residue.Coprime modulus ∧
          index < blockPartCount length + 1 ∧
          blockPrimeDensity length exponent ≤
            zmodAverage hAmbient
              (blockRestriction length index
                (cutoffPrimeWeight exponent modulus residue)) ∧
          (∀ value : ZMod ambient,
            0 ≤ blockRestriction length index
              (cutoffPrimeWeight exponent modulus residue) value) ∧
          (∀ value : ZMod ambient,
            blockRestriction length index
                (cutoffPrimeWeight exponent modulus residue) value ≤
              envelopingMajorant modulus residue
                (sieveLevel exponent ambient) value) ∧
          (∀ value : ZMod ambient,
            0 < blockRestriction length index
                (cutoffPrimeWeight exponent modulus residue) value →
              (modulus * value.val + residue).Prime) ∧
          (∀ value : ZMod ambient,
            0 < blockRestriction length index
                (cutoffPrimeWeight exponent modulus residue) value →
              index * blockWidth length ambient ≤ value.val ∧
                value.val < (index + 1) * blockWidth length ambient) := by
  have hResidues :=
    eventually_exists_reducedResidue_cutoffPrimeMeanLowerBound
      hExponent hExponentOne hModulus
  have hDomination : ∀ᶠ ambient : ℕ in atTop,
      ∀ residue ∈ range modulus,
        primeDominationThreshold exponent modulus residue ≤ ambient := by
    apply (Finset.eventually_all (range modulus)).2
    intro residue hResidue
    exact eventually_ge_atTop _
  have hLevel : ∀ᶠ ambient : ℕ in atTop,
      2 ≤ sieveLevel exponent ambient :=
    (tendsto_sieveLevel_atTop hExponent).eventually_ge_atTop 2
  have hLarge : ∀ᶠ ambient : ℕ in atTop,
      blockPartCount length ^ 2 ≤ ambient :=
    eventually_ge_atTop _
  filter_upwards [hResidues, hDomination, hLevel, hLarge]
    with ambient hResidues hDomination hLevel hLarge
  intro hAmbient
  obtain ⟨residue, hResiduePositive, hResidueModulus, hResidueCoprime,
      hMean⟩ := hResidues hAmbient
  have hCutoffNonnegative : ∀ value : ZMod ambient,
      0 ≤ cutoffPrimeWeight exponent modulus residue value :=
    fun value => cutoffPrimeWeight_nonnegative hExponent.le (by omega) value
  obtain ⟨index, hIndex, hBlockMean, hBlockNonnegative, hBlockLe,
      hBlockInterval⟩ :=
    exists_dense_nonwrapping_block length ambient hLength hLarge hAmbient
      (cutoffPrimeWeight exponent modulus residue) hCutoffNonnegative hMean
  refine ⟨residue, index, hResiduePositive, hResidueModulus,
    hResidueCoprime, hIndex, hBlockMean, hBlockNonnegative, ?_, ?_,
    hBlockInterval⟩
  · intro value
    exact (hBlockLe value).trans
      (cutoffPrimeWeight_le_envelopingMajorant hExponent (by omega) hAmbient
        (hDomination residue (mem_range.mpr hResidueModulus)) hLevel value)
  · intro value hPositive
    have hCutoffPositive :
        0 < cutoffPrimeWeight exponent modulus residue value :=
      hPositive.trans_le (hBlockLe value)
    exact cutoffPrimeWeight_pos_implies_prime hCutoffPositive

end Submission.SieveBlockPrimeFunction
