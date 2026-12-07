import Submission.SieveCutoffPrimeMean

noncomputable section

open scoped BigOperators

namespace Submission.SieveDenseBlock

open Finset
open Submission.FiniteAverage
open Submission.SieveShiftedCorrelationEnvelope

def blockPartCount (length : ℕ) : ℕ := 4 * length

def blockWidth (length ambient : ℕ) : ℕ :=
  ambient / blockPartCount length

noncomputable def blockRestriction
    (length index : ℕ) {ambient : ℕ} (weight : ZMod ambient → ℝ)
    (value : ZMod ambient) : ℝ :=
  if value.val / blockWidth length ambient = index then weight value else 0

lemma blockPartCount_pos {length : ℕ} (hLength : 0 < length) :
    0 < blockPartCount length := by
  unfold blockPartCount
  omega

lemma blockPartCount_le_blockWidth
    {length ambient : ℕ} (hLength : 0 < length)
    (hLarge : blockPartCount length ^ 2 ≤ ambient) :
    blockPartCount length ≤ blockWidth length ambient := by
  rw [blockWidth, Nat.le_div_iff_mul_le (blockPartCount_pos hLength)]
  simpa [pow_two] using hLarge

lemma blockWidth_pos
    {length ambient : ℕ} (hLength : 0 < length)
    (hLarge : blockPartCount length ^ 2 ≤ ambient) :
    0 < blockWidth length ambient := by
  exact lt_of_lt_of_le (blockPartCount_pos hLength)
    (blockPartCount_le_blockWidth hLength hLarge)

lemma blockIndex_lt
    {length ambient : ℕ} (hLength : 0 < length)
    (hLarge : blockPartCount length ^ 2 ≤ ambient)
    (value : ZMod ambient) :
    value.val / blockWidth length ambient < blockPartCount length + 1 := by
  have hParts := blockPartCount_pos hLength
  have hWidth := blockWidth_pos hLength hLarge
  have hAmbient : 0 < ambient := by
    exact lt_of_lt_of_le (pow_pos hParts 2) hLarge
  letI : NeZero ambient := ⟨hAmbient.ne'⟩
  have hRemainder : ambient % blockPartCount length < blockPartCount length :=
    Nat.mod_lt ambient hParts
  have hDecomposition := Nat.mod_add_div ambient (blockPartCount length)
  have hPartsWidth := blockPartCount_le_blockWidth hLength hLarge
  have hAmbientUpper : ambient ≤
      (blockPartCount length + 1) * blockWidth length ambient := by
    calc
      ambient = blockPartCount length * blockWidth length ambient +
          ambient % blockPartCount length := by
        rw [blockWidth, Nat.div_add_mod]
      _ ≤ blockPartCount length * blockWidth length ambient +
          blockWidth length ambient := by omega
      _ = (blockPartCount length + 1) * blockWidth length ambient := by ring
  apply (Nat.div_lt_iff_lt_mul hWidth).2
  exact (ZMod.val_lt value).trans_le hAmbientUpper

lemma blockRestriction_nonnegative
    {length index ambient : ℕ} {weight : ZMod ambient → ℝ}
    (hWeight : ∀ value, 0 ≤ weight value) (value : ZMod ambient) :
    0 ≤ blockRestriction length index weight value := by
  unfold blockRestriction
  split
  · exact hWeight value
  · rfl

lemma blockRestriction_le
    {length index ambient : ℕ} {weight : ZMod ambient → ℝ}
    (hWeight : ∀ value, 0 ≤ weight value) (value : ZMod ambient) :
    blockRestriction length index weight value ≤ weight value := by
  unfold blockRestriction
  split
  · exact le_rfl
  · exact hWeight value

lemma blockRestriction_pos_implies_interval
    {length index ambient : ℕ}
    (hWidth : 0 < blockWidth length ambient)
    {weight : ZMod ambient → ℝ} {value : ZMod ambient}
    (hPositive : 0 < blockRestriction length index weight value) :
    index * blockWidth length ambient ≤ value.val ∧
      value.val < (index + 1) * blockWidth length ambient := by
  have hIndex : value.val / blockWidth length ambient = index := by
    by_contra hIndex
    simp [blockRestriction, hIndex] at hPositive
  constructor
  · rw [← hIndex, Nat.mul_comm]
    exact Nat.mul_div_le value.val (blockWidth length ambient)
  · have hUpper := Nat.lt_mul_div_succ value.val hWidth
    rw [hIndex] at hUpper
    simpa [Nat.mul_comm] using hUpper

lemma sum_blockRestriction_eq
    {length ambient : ℕ} (hLength : 0 < length)
    (hLarge : blockPartCount length ^ 2 ≤ ambient)
    (weight : ZMod ambient → ℝ) (value : ZMod ambient) :
    ∑ index ∈ range (blockPartCount length + 1),
        blockRestriction length index weight value = weight value := by
  have hIndex := blockIndex_lt hLength hLarge value
  simp [blockRestriction, hIndex]

theorem exists_dense_nonwrapping_block
    (length ambient : ℕ) (hLength : 0 < length)
    (hLarge : blockPartCount length ^ 2 ≤ ambient)
    (hAmbient : 0 < ambient) (weight : ZMod ambient → ℝ)
    (hWeight : ∀ value, 0 ≤ weight value)
    {lowerBound : ℝ} (hMean : lowerBound ≤ zmodAverage hAmbient weight) :
    ∃ index : ℕ,
      index < blockPartCount length + 1 ∧
        lowerBound / (blockPartCount length + 1) ≤
          zmodAverage hAmbient (blockRestriction length index weight) ∧
        (∀ value, 0 ≤ blockRestriction length index weight value) ∧
        (∀ value, blockRestriction length index weight value ≤ weight value) ∧
        (∀ value,
          0 < blockRestriction length index weight value →
            index * blockWidth length ambient ≤ value.val ∧
              value.val < (index + 1) * blockWidth length ambient) := by
  let support := range (blockPartCount length + 1)
  have hSupport : support.Nonempty := by
    exact ⟨0, by simp [support]⟩
  have hAverageSum :
      (∑ index ∈ support,
        zmodAverage hAmbient (blockRestriction length index weight)) =
          zmodAverage hAmbient weight := by
    rw [← zmodAverage_finset_sum]
    apply congrArg (zmodAverage hAmbient)
    funext value
    exact sum_blockRestriction_eq hLength hLarge weight value
  have hConstantSum :
      (∑ _index ∈ support,
        lowerBound / (blockPartCount length + 1)) = lowerBound := by
    simp only [sum_const, card_range, nsmul_eq_mul, support]
    have hDenominator : (blockPartCount length + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have hSum :
      (∑ index ∈ support,
        lowerBound / (blockPartCount length + 1)) ≤
      ∑ index ∈ support,
        zmodAverage hAmbient (blockRestriction length index weight) := by
    rw [hConstantSum, hAverageSum]
    exact hMean
  obtain ⟨index, hIndex, hIndexMean⟩ :=
    Finset.exists_le_of_sum_le hSupport hSum
  refine ⟨index, mem_range.mp hIndex, hIndexMean,
    fun value => blockRestriction_nonnegative hWeight value,
    fun value => blockRestriction_le hWeight value, ?_⟩
  intro value hPositive
  exact blockRestriction_pos_implies_interval
    (blockWidth_pos hLength hLarge) hPositive

end Submission.SieveDenseBlock
