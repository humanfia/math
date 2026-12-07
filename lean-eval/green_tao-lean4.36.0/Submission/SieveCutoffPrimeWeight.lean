import Submission.SievePrimorialPseudorandom

open scoped BigOperators

namespace Submission.SieveCutoffPrimeWeight

open Finset
open Submission.FiniteAverage
open Submission.SieveMajorant
open Submission.WTrick

noncomputable def cutoffResiduePrimeLogSum
    (modulus count residue level : ℕ) : ℝ :=
  ∑ value ∈ range count,
    if level < modulus * value + residue then
      primeLogWeight (modulus * value + residue)
    else 0

noncomputable def cutoffPrimeWeight
    (exponent : ℝ) (modulus residue : ℕ) {ambient : ℕ}
    (value : ZMod ambient) : ℝ :=
  (exponent / 2) *
    if sieveLevel exponent ambient < modulus * value.val + residue then
      normalizedPrimeLogWeight modulus (modulus * value.val + residue)
    else 0

lemma sum_zmod_eq_sum_range {ambient : ℕ} [NeZero ambient]
    (function : ZMod ambient → ℝ) :
    (∑ value : ZMod ambient, function value) =
      ∑ value ∈ range ambient, function value := by
  classical
  apply Finset.sum_bij (fun value _ => value.val)
  · intro value hValue
    exact mem_range.mpr (ZMod.val_lt value)
  · intro first hFirst second hSecond hEqual
    exact ZMod.val_injective ambient hEqual
  · intro value hValue
    refine ⟨(value : ZMod ambient), mem_univ _, ?_⟩
    exact ZMod.val_natCast_of_lt (mem_range.mp hValue)
  · intro value hValue
    rw [ZMod.natCast_zmod_val]

lemma zmodAverage_eq_inv_mul_sum_range {ambient : ℕ} (hAmbient : 0 < ambient)
    (function : ZMod ambient → ℝ) :
    zmodAverage hAmbient function =
      (ambient : ℝ)⁻¹ * ∑ value ∈ range ambient, function value := by
  letI : NeZero ambient := ⟨hAmbient.ne'⟩
  rw [zmodAverage, typeAverage, sum_zmod_eq_sum_range]
  simp

lemma cutoffPrimeWeight_nonnegative
    {exponent : ℝ} (hExponent : 0 ≤ exponent)
    {modulus residue ambient : ℕ} (hModulus : 0 < modulus)
    (value : ZMod ambient) :
    0 ≤ cutoffPrimeWeight exponent modulus residue value := by
  unfold cutoffPrimeWeight
  split
  · unfold normalizedPrimeLogWeight
    exact mul_nonneg (div_nonneg hExponent (by norm_num))
      (mul_nonneg (div_nonneg (by positivity) (by positivity))
        (primeLogWeight_nonnegative _))
  · simp

lemma cutoffPrimeWeight_pos_implies_cutoff
    {exponent : ℝ} {modulus residue ambient : ℕ} {value : ZMod ambient}
    (hPositive : 0 < cutoffPrimeWeight exponent modulus residue value) :
    sieveLevel exponent ambient < modulus * value.val + residue := by
  by_contra hCutoff
  simp [cutoffPrimeWeight, hCutoff] at hPositive

lemma cutoffPrimeWeight_pos_implies_prime
    {exponent : ℝ} {modulus residue ambient : ℕ} {value : ZMod ambient}
    (hPositive : 0 < cutoffPrimeWeight exponent modulus residue value) :
    (modulus * value.val + residue).Prime := by
  by_contra hPrime
  simp [cutoffPrimeWeight, normalizedPrimeLogWeight, primeLogWeight, hPrime] at hPositive

theorem cutoffPrimeWeight_le_envelopingMajorant
    {exponent : ℝ} (hExponent : 0 < exponent)
    {modulus residue ambient : ℕ} (hModulus : 0 < modulus)
    (hAmbient : 0 < ambient)
    (hThreshold : primeDominationThreshold exponent modulus residue ≤ ambient)
    (hLevel : 2 ≤ sieveLevel exponent ambient)
    (value : ZMod ambient) :
    cutoffPrimeWeight exponent modulus residue value ≤
      envelopingMajorant modulus residue (sieveLevel exponent ambient) value := by
  letI : NeZero ambient := ⟨hAmbient.ne'⟩
  by_cases hCutoff : sieveLevel exponent ambient < modulus * value.val + residue
  · by_cases hPrime : (modulus * value.val + residue).Prime
    · simpa only [cutoffPrimeWeight, if_pos hCutoff, envelopingMajorant] using
        wTrickedPrime_le_majorant hExponent hModulus hThreshold
          (ZMod.val_lt value) hPrime hCutoff
    · simp [cutoffPrimeWeight, hCutoff, normalizedPrimeLogWeight,
        primeLogWeight, hPrime,
        envelopingMajorant_nonnegative hModulus hLevel value]
  · rw [cutoffPrimeWeight, if_neg hCutoff, mul_zero]
    exact envelopingMajorant_nonnegative hModulus hLevel value

lemma zmodAverage_cutoffPrimeWeight
    {exponent : ℝ} {modulus residue ambient : ℕ} (hAmbient : 0 < ambient) :
    zmodAverage hAmbient
        (cutoffPrimeWeight exponent modulus residue) =
      (ambient : ℝ)⁻¹ *
        ((exponent / 2) * ((Nat.totient modulus : ℝ) / modulus) *
          cutoffResiduePrimeLogSum modulus ambient residue
            (sieveLevel exponent ambient)) := by
  rw [zmodAverage_eq_inv_mul_sum_range hAmbient]
  apply congrArg ((ambient : ℝ)⁻¹ * ·)
  rw [cutoffResiduePrimeLogSum]
  calc
    (∑ value ∈ range ambient,
        cutoffPrimeWeight exponent modulus residue (value : ZMod ambient)) =
        ∑ value ∈ range ambient,
          (exponent / 2) * ((Nat.totient modulus : ℝ) / modulus) *
            (if sieveLevel exponent ambient < modulus * value + residue then
              primeLogWeight (modulus * value + residue)
            else 0) := by
      apply sum_congr rfl
      intro value hValue
      rw [cutoffPrimeWeight,
        ZMod.val_natCast_of_lt (mem_range.mp hValue), normalizedPrimeLogWeight]
      split <;> ring
    _ = (exponent / 2) * ((Nat.totient modulus : ℝ) / modulus) *
        ∑ value ∈ range ambient,
          (if sieveLevel exponent ambient < modulus * value + residue then
            primeLogWeight (modulus * value + residue)
          else 0) := by
      rw [Finset.mul_sum]

end Submission.SieveCutoffPrimeWeight
