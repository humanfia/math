import Submission.SieveExpansion
import Mathlib.Data.Int.CardIntervalMod

open scoped BigOperators

namespace Submission.SieveLattice

open Finset
open Submission.FiniteAverage
open Submission.SieveExpansion

def residueClassCount (count modulus residue : ℕ) : ℕ :=
  count.count (fun value => value ≡ residue [MOD modulus])

lemma residueClassCount_mul_error {count modulus residue : ℕ}
    (hModulus : 0 < modulus) :
    |(residueClassCount count modulus residue : ℝ) * modulus - count| ≤ modulus := by
  rw [residueClassCount, Nat.count_modEq_card count hModulus residue]
  have hDecompositionNat : modulus * (count / modulus) + count % modulus = count :=
    Nat.div_add_mod count modulus
  have hDecomposition : (modulus : ℝ) * (count / modulus : ℕ) +
      (count % modulus : ℕ) = count := by
    exact_mod_cast hDecompositionNat
  have hRemainder : (count % modulus : ℕ) < modulus := Nat.mod_lt count hModulus
  have hRemainderReal : ((count % modulus : ℕ) : ℝ) < modulus := by
    exact_mod_cast hRemainder
  split_ifs with hExtra
  · push_cast
    rw [abs_le]
    constructor <;> nlinarith
  · push_cast
    rw [abs_le]
    constructor <;> nlinarith

lemma residueClassCount_density_error {count modulus residue : ℕ}
    (hCount : 0 < count) (hModulus : 0 < modulus) :
    |(residueClassCount count modulus residue : ℝ) / count -
        1 / modulus| ≤ 1 / count := by
  have hError := residueClassCount_mul_error (count := count)
    (modulus := modulus) (residue := residue) hModulus
  have hCountReal : (0 : ℝ) < count := by positivity
  have hModulusReal : (0 : ℝ) < modulus := by positivity
  have hProductReal : (0 : ℝ) < count * modulus := mul_pos hCountReal hModulusReal
  have hIdentity :
      (residueClassCount count modulus residue : ℝ) / count - 1 / modulus =
        ((residueClassCount count modulus residue : ℝ) * modulus - count) /
          (count * modulus) := by
    field_simp
  calc
    |(residueClassCount count modulus residue : ℝ) / count - 1 / modulus| =
        |(residueClassCount count modulus residue : ℝ) * modulus - count| /
          (count * modulus) := by
      rw [hIdentity, abs_div, abs_of_pos hProductReal]
    _ ≤ (modulus : ℝ) / (count * modulus) :=
      div_le_div_of_nonneg_right hError hProductReal.le
    _ = 1 / count := by field_simp

noncomputable def wTrickDivisibilityResidue
    (wModulus residue divisor : ℕ) (hCoprime : wModulus.Coprime divisor) : ℕ :=
  ((↑((ZMod.unitOfCoprime wModulus hCoprime)⁻¹) : ZMod divisor) *
    (-(residue : ZMod divisor))).val

lemma wTrickDivisibilityResidue_lt
    (wModulus residue divisor : ℕ) (hDivisor : 0 < divisor)
    (hCoprime : wModulus.Coprime divisor) :
    wTrickDivisibilityResidue wModulus residue divisor hCoprime < divisor := by
  letI : NeZero divisor := ⟨hDivisor.ne'⟩
  exact ZMod.val_lt _

lemma wTrickDivisibilityResidue_spec
    (wModulus residue divisor : ℕ) (hDivisor : 0 < divisor)
    (hCoprime : wModulus.Coprime divisor) :
    divisor ∣ wModulus *
      wTrickDivisibilityResidue wModulus residue divisor hCoprime + residue := by
  letI : NeZero divisor := ⟨hDivisor.ne'⟩
  have hUnit : (wModulus : ZMod divisor) *
      (↑((ZMod.unitOfCoprime wModulus hCoprime)⁻¹) : ZMod divisor) = 1 := by
    rw [← ZMod.coe_unitOfCoprime wModulus hCoprime, ← Units.val_mul]
    simp
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [wTrickDivisibilityResidue, ZMod.natCast_zmod_val]
  calc
    wModulus *
          ((↑((ZMod.unitOfCoprime wModulus hCoprime)⁻¹) : ZMod divisor) * -residue) +
        residue = 1 * -residue + residue := by rw [← mul_assoc, hUnit]
    _ = 0 := by ring

lemma wTrick_dvd_iff_modEq
    (wModulus residue divisor : ℕ) (hDivisor : 0 < divisor)
    (hCoprime : wModulus.Coprime divisor) (value : ℕ) :
    divisor ∣ wModulus * value + residue ↔
      value ≡ wTrickDivisibilityResidue wModulus residue divisor hCoprime [MOD divisor] := by
  let root := wTrickDivisibilityResidue wModulus residue divisor hCoprime
  have hRoot : divisor ∣ wModulus * root + residue :=
    wTrickDivisibilityResidue_spec wModulus residue divisor hDivisor hCoprime
  have hGcd : Nat.gcd divisor wModulus = 1 := by
    simpa only [Nat.gcd_comm] using hCoprime
  constructor
  · intro hValue
    have hCongruence : wModulus * value + residue ≡
        wModulus * root + residue [MOD divisor] :=
      (Nat.modEq_zero_iff_dvd.mpr hValue).trans
        (Nat.modEq_zero_iff_dvd.mpr hRoot).symm
    exact (Nat.ModEq.add_right_cancel' residue hCongruence).cancel_left_of_coprime hGcd
  · intro hValue
    have hCongruence : wModulus * value + residue ≡
        wModulus * root + residue [MOD divisor] :=
      (hValue.mul_left wModulus).add_right residue
    exact Nat.modEq_zero_iff_dvd.mp
      (hCongruence.trans (Nat.modEq_zero_iff_dvd.mpr hRoot))

def wTrickDivisibilityCount (count wModulus residue divisor : ℕ) : ℕ :=
  count.count fun value => divisor ∣ wModulus * value + residue

lemma wTrickDivisibilityCount_eq_residueClassCount
    (count wModulus residue divisor : ℕ) (hDivisor : 0 < divisor)
    (hCoprime : wModulus.Coprime divisor) :
    wTrickDivisibilityCount count wModulus residue divisor =
      residueClassCount count divisor
        (wTrickDivisibilityResidue wModulus residue divisor hCoprime) := by
  rw [wTrickDivisibilityCount, residueClassCount,
    Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext value
  simp only [mem_filter, mem_range, and_congr_right_iff]
  intro hValue
  exact wTrick_dvd_iff_modEq wModulus residue divisor hDivisor hCoprime value

lemma wTrickDivisibilityCount_density_error
    {count wModulus residue divisor : ℕ} (hCount : 0 < count)
    (hDivisor : 0 < divisor) (hCoprime : wModulus.Coprime divisor) :
    |(wTrickDivisibilityCount count wModulus residue divisor : ℝ) / count -
        1 / divisor| ≤ 1 / count := by
  rw [wTrickDivisibilityCount_eq_residueClassCount count wModulus residue divisor
    hDivisor hCoprime]
  exact residueClassCount_density_error hCount hDivisor

noncomputable def natIntervalAverage (count : ℕ) (function : ℕ → ℝ) : ℝ :=
  (∑ value ∈ range count, function value) / count

lemma zmodAverage_val_eq_natIntervalAverage {count : ℕ} (hCount : 0 < count)
    (function : ℕ → ℝ) :
    zmodAverage hCount (fun value => function value.val) =
      natIntervalAverage count function := by
  obtain ⟨count, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hCount.ne'
  letI : NeZero count.succ := ⟨Nat.succ_ne_zero count⟩
  calc
    zmodAverage hCount (fun value => function value.val) =
        typeAverage Fintype.card_pos (fun value : ZMod count.succ => function value.val) := rfl
    _ = typeAverage Fintype.card_pos
        (fun value : Fin count.succ => function ((ZMod.finEquiv count.succ) value).val) :=
      (typeAverage_equiv Fintype.card_pos Fintype.card_pos
        (ZMod.finEquiv count.succ).toEquiv
        (fun value : ZMod count.succ => function value.val)).symm
    _ = natIntervalAverage count.succ function := by
      unfold typeAverage natIntervalAverage
      change ((Fintype.card (Fin count.succ) : ℝ)⁻¹ *
        ∑ value : Fin count.succ, function value.val) =
          (∑ value ∈ range count.succ, function value) / count.succ
      rw [Fin.sum_univ_eq_sum_range]
      simp only [Fintype.card_fin]
      ring

lemma natIntervalAverage_divisibilityIndicator_eq
    (count wModulus residue divisor : ℕ) :
    natIntervalAverage count
        (fun value => divisibilityIndicator divisor (wModulus * value + residue)) =
      (wTrickDivisibilityCount count wModulus residue divisor : ℝ) / count := by
  unfold natIntervalAverage wTrickDivisibilityCount
  rw [Nat.count_eq_card_filter_range]
  congr 1
  simp only [divisibilityIndicator, Finset.sum_boole]

lemma natIntervalAverage_divisibilityIndicator_error
    {count wModulus residue divisor : ℕ} (hCount : 0 < count)
    (hDivisor : 0 < divisor) (hCoprime : wModulus.Coprime divisor) :
    |natIntervalAverage count
          (fun value => divisibilityIndicator divisor (wModulus * value + residue)) -
        1 / divisor| ≤ 1 / count := by
  rw [natIntervalAverage_divisibilityIndicator_eq]
  exact wTrickDivisibilityCount_density_error hCount hDivisor hCoprime

lemma zmodAverage_divisibilityIndicator_error
    {count wModulus residue divisor : ℕ} (hCount : 0 < count)
    (hDivisor : 0 < divisor) (hCoprime : wModulus.Coprime divisor) :
    |zmodAverage hCount (fun value =>
          divisibilityIndicator divisor (wModulus * value.val + residue)) -
        1 / divisor| ≤ 1 / count := by
  rw [zmodAverage_val_eq_natIntervalAverage hCount
    (fun value => divisibilityIndicator divisor (wModulus * value + residue))]
  exact natIntervalAverage_divisibilityIndicator_error hCount hDivisor hCoprime

lemma wTrick_divisor_coprime {wModulus residue divisor value : ℕ}
    (hResidue : residue.Coprime wModulus)
    (hDivisor : divisor ∣ wModulus * value + residue) :
    wModulus.Coprime divisor := by
  have hValue : wModulus.Coprime (wModulus * value + residue) :=
    (Nat.coprime_mul_left_add_right wModulus residue value).2 hResidue.symm
  exact hValue.of_dvd_right hDivisor

lemma divisibilityIndicator_eq_zero_of_not_coprime
    {wModulus residue divisor value : ℕ}
    (hResidue : residue.Coprime wModulus)
    (hCoprime : ¬wModulus.Coprime divisor) :
    divisibilityIndicator divisor (wModulus * value + residue) = 0 := by
  unfold divisibilityIndicator
  split
  · rename_i hDivisor
    exact (hCoprime (wTrick_divisor_coprime hResidue hDivisor)).elim
  · rfl

lemma divisorPair_coprime_lcm {wModulus level : ℕ} {pair : ℕ × ℕ}
    (_hPair : pair ∈ divisorPairSupport level)
    (hFirst : wModulus.Coprime pair.1) (hSecond : wModulus.Coprime pair.2) :
    wModulus.Coprime (pair.1.lcm pair.2) := by
  exact (hFirst.mul_right hSecond).of_dvd_right (Nat.lcm_dvd_mul pair.1 pair.2)

lemma natIntervalAverage_divisorPairIndicator_error
    {count wModulus residue level : ℕ} {pair : ℕ × ℕ}
    (hCount : 0 < count) (hPair : pair ∈ divisorPairSupport level)
    (hFirst : wModulus.Coprime pair.1) (hSecond : wModulus.Coprime pair.2) :
    |natIntervalAverage count
          (fun value => divisorPairIndicator pair (wModulus * value + residue)) -
        1 / (pair.1.lcm pair.2)| ≤ 1 / count := by
  have hFirstPos := (divisorPair_bounds hPair).1
  have hSecondPos := (divisorPair_bounds hPair).2.2.1
  have hLcmPos : 0 < pair.1.lcm pair.2 :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hFunctions :
      (fun value => divisorPairIndicator pair (wModulus * value + residue)) =
        fun value => divisibilityIndicator (pair.1.lcm pair.2)
          (wModulus * value + residue) := by
    funext value
    exact divisorPairIndicator_eq_lcmIndicator _ _
  rw [hFunctions]
  exact natIntervalAverage_divisibilityIndicator_error hCount hLcmPos
    (divisorPair_coprime_lcm hPair hFirst hSecond)

lemma zmodAverage_divisorPairIndicator_error
    {count wModulus residue level : ℕ} {pair : ℕ × ℕ}
    (hCount : 0 < count) (hPair : pair ∈ divisorPairSupport level)
    (hFirst : wModulus.Coprime pair.1) (hSecond : wModulus.Coprime pair.2) :
    |zmodAverage hCount (fun value =>
          divisorPairIndicator pair (wModulus * value.val + residue)) -
        1 / (pair.1.lcm pair.2)| ≤ 1 / count := by
  rw [zmodAverage_val_eq_natIntervalAverage hCount
    (fun value => divisorPairIndicator pair (wModulus * value + residue))]
  exact natIntervalAverage_divisorPairIndicator_error hCount hPair hFirst hSecond

end Submission.SieveLattice
