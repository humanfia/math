import Submission.Escalator.RankFour.Embedded
import Submission.Escalator.Universality

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open Submission.Helpers

def binaryEscalatorForm (index : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 0; 0, 1], !![1, 0; 0, 2]] index

def binaryEscalatorTruant (index : Fin 2) : ℕ := ![3, 5] index

def rankTwoExtensionForm (cross : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, cross; cross, 2]

theorem rankTwoExtension_det (cross : ℤ) :
    (rankTwoExtensionForm cross).det = 2 - cross ^ 2 := by
  simp [rankTwoExtensionForm, Matrix.det_fin_two]
  ring

theorem rankTwoExtension_mulVec_injective_of_weak_bound (cross : ℤ)
    (hbound : cross ^ 2 ≤ 2) : Function.Injective (rankTwoExtensionForm cross).mulVec := by
  have hlower : -1 ≤ cross := by nlinarith [sq_nonneg (cross + 1)]
  have hupper : cross ≤ 1 := by nlinarith [sq_nonneg (cross - 1)]
  have hdet : (rankTwoExtensionForm cross).det ≠ 0 := by
    rw [rankTwoExtension_det]
    interval_cases cross <;> norm_num
  intro x y hxy
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  rw [Matrix.mulVec_sub, hxy, sub_self]

theorem rankTwoExtension_normalizes (cross : ℤ)
    (hpos : (rankTwoExtensionForm cross).PosDef) :
    ∃ index : Fin 2, ∃ change : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnit change ∧ gram (binaryEscalatorForm index) change = rankTwoExtensionForm cross := by
  have hbound := posDef_offDiag_sq_lt hpos (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  simp [rankTwoExtensionForm] at hbound
  have hlower : -1 ≤ cross := (abs_le.mp hbound).1
  have hupper : cross ≤ 1 := (abs_le.mp hbound).2
  interval_cases cross
  · refine ⟨0, !![1, -1; 0, 1], ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det]
      norm_num [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [gram, binaryEscalatorForm, rankTwoExtensionForm,
          Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨1, 1, isUnit_one, ?_⟩
    simp [gram, binaryEscalatorForm, rankTwoExtensionForm]
  · refine ⟨0, !![1, 1; 0, 1], ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det]
      norm_num [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [gram, binaryEscalatorForm, rankTwoExtensionForm,
          Matrix.mul_apply, Fin.sum_univ_two]

def rankThreeParentDeterminant (index : Fin 2) : ℤ := ![1, 2] index

def rankThreeAdjugateMul (index : Fin 2) (cross : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![![cross 0, cross 1], ![2 * cross 0, cross 1]] index

def rankThreeExtensionDiscriminant (index : Fin 2) (cross : Fin 2 → ℤ) : ℤ :=
  rankThreeParentDeterminant index * binaryEscalatorTruant index -
    cross ⬝ᵥ rankThreeAdjugateMul index cross

def rankThreeExtensionForm (index : Fin 2) (cross : Fin 2 → ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  let parent := binaryEscalatorForm index
  !![parent 0 0, parent 0 1, cross 0;
     parent 1 0, parent 1 1, cross 1;
     cross 0, cross 1, (binaryEscalatorTruant index : ℤ)]

def rankThreeDeterminantWitness (index : Fin 2) (cross : Fin 2 → ℤ) : Fin 3 → ℤ :=
  ![rankThreeAdjugateMul index cross 0, rankThreeAdjugateMul index cross 1,
    -rankThreeParentDeterminant index]

theorem rankThreeDeterminantWitness_ne_zero (index : Fin 2) (cross : Fin 2 → ℤ) :
    rankThreeDeterminantWitness index cross ≠ 0 := by
  intro hzero
  have hlast := congrFun hzero 2
  change -rankThreeParentDeterminant index = 0 at hlast
  fin_cases index <;> norm_num [rankThreeDeterminantWitness,
    rankThreeParentDeterminant] at hlast

theorem evalQ_rankThreeDeterminantWitness (index : Fin 2) (cross : Fin 2 → ℤ) :
    evalQ (rankThreeExtensionForm index cross) (rankThreeDeterminantWitness index cross) =
      rankThreeParentDeterminant index * rankThreeExtensionDiscriminant index cross := by
  fin_cases index <;>
    simp [rankThreeExtensionForm, rankThreeDeterminantWitness,
      rankThreeExtensionDiscriminant, rankThreeParentDeterminant,
      rankThreeAdjugateMul, binaryEscalatorForm, binaryEscalatorTruant,
      evalQ, Fin.sum_univ_three, Fin.sum_univ_two, dotProduct] <;> ring

theorem rankThreeExtension_discriminant_pos (index : Fin 2) (cross : Fin 2 → ℤ)
    (hpos : (rankThreeExtensionForm index cross).PosDef) :
    0 < rankThreeExtensionDiscriminant index cross := by
  have hquad : 0 < evalQ (rankThreeExtensionForm index cross)
      (rankThreeDeterminantWitness index cross) := by
    rw [evalQ_eq_dotProduct_mulVec]
    exact hpos.dotProduct_mulVec_pos (rankThreeDeterminantWitness_ne_zero index cross)
  rw [evalQ_rankThreeDeterminantWitness] at hquad
  fin_cases index <;> norm_num [rankThreeParentDeterminant] at hquad ⊢ <;> omega

theorem rankThreeExtension_cross_bound (index : Fin 2) (cross : Fin 2 → ℤ)
    (hpos : (rankThreeExtensionForm index cross).PosDef) (i : Fin 2) :
    cross i ^ 2 < binaryEscalatorForm index i i * binaryEscalatorTruant index := by
  let i3 : Fin 3 := ⟨i.val, by omega⟩
  have hbound := posDef_offDiag_sq_lt hpos (i := i3) (j := (2 : Fin 3)) (by
    apply Fin.ne_of_val_ne
    simp [i3]
    omega)
  fin_cases i <;> simpa [rankThreeExtensionForm, i3] using hbound

theorem rankThreeExtension_det (index : Fin 2) (cross : Fin 2 → ℤ) :
    (rankThreeExtensionForm index cross).det =
      rankThreeExtensionDiscriminant index cross := by
  fin_cases index <;>
    simp [rankThreeExtensionForm, rankThreeExtensionDiscriminant,
      rankThreeParentDeterminant, rankThreeAdjugateMul,
      binaryEscalatorForm, binaryEscalatorTruant,
      Matrix.det_fin_three, dotProduct, Fin.sum_univ_two] <;> ring

theorem rankThreeExtension_discriminant_ne_zero_of_weak_bound
    (index : Fin 2) (cross : Fin 2 → ℤ)
    (hbound : ∀ i, cross i ^ 2 ≤
      binaryEscalatorForm index i i * binaryEscalatorTruant index) :
    rankThreeExtensionDiscriminant index cross ≠ 0 := by
  intro hzero
  have h0 := hbound 0
  have h1 := hbound 1
  have h0lo : -2 ≤ cross 0 := by
    have hscale : binaryEscalatorForm index 0 0 * binaryEscalatorTruant index ≤ 5 := by
      fin_cases index <;> norm_num [binaryEscalatorForm, binaryEscalatorTruant]
    nlinarith [sq_nonneg (cross 0 + 2)]
  have h0hi : cross 0 ≤ 2 := by
    have hscale : binaryEscalatorForm index 0 0 * binaryEscalatorTruant index ≤ 5 := by
      fin_cases index <;> norm_num [binaryEscalatorForm, binaryEscalatorTruant]
    nlinarith [sq_nonneg (cross 0 - 2)]
  have h1lo : -3 ≤ cross 1 := by
    have hscale : binaryEscalatorForm index 1 1 * binaryEscalatorTruant index ≤ 10 := by
      fin_cases index <;> norm_num [binaryEscalatorForm, binaryEscalatorTruant]
    nlinarith [sq_nonneg (cross 1 + 3)]
  have h1hi : cross 1 ≤ 3 := by
    have hscale : binaryEscalatorForm index 1 1 * binaryEscalatorTruant index ≤ 10 := by
      fin_cases index <;> norm_num [binaryEscalatorForm, binaryEscalatorTruant]
    nlinarith [sq_nonneg (cross 1 - 3)]
  fin_cases index <;>
    simp [rankThreeExtensionDiscriminant, rankThreeParentDeterminant,
      rankThreeAdjugateMul, binaryEscalatorTruant, dotProduct,
      Fin.sum_univ_two] at hzero
  all_goals interval_cases cross 0 <;> interval_cases cross 1 <;> norm_num at hzero

theorem rankThreeExtension_mulVec_injective (index : Fin 2) (cross : Fin 2 → ℤ)
    (hdisc : rankThreeExtensionDiscriminant index cross ≠ 0) :
    Function.Injective (rankThreeExtensionForm index cross).mulVec := by
  have hdet : (rankThreeExtensionForm index cross).det ≠ 0 := by
    rw [rankThreeExtension_det]
    exact hdisc
  intro x y hxy
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  rw [Matrix.mulVec_sub, hxy, sub_self]

structure RankThreeNormalizationCertificate where
  parentIndex : Fin 2
  cross0 : ℤ
  cross1 : ℤ
  nodeIndex : Fin 9
  change : Matrix (Fin 3) (Fin 3) ℤ
  deriving DecidableEq

def RankThreeNormalizationCertificate.IsValid
    (certificate : RankThreeNormalizationCertificate) : Prop :=
  gram (ternaryEscalatorForm certificate.nodeIndex) certificate.change =
      rankThreeExtensionForm certificate.parentIndex ![certificate.cross0, certificate.cross1] ∧
    (certificate.change.det = 1 ∨ certificate.change.det = -1)

instance instDecidableRankThreeNormalizationCertificateIsValid
    (certificate : RankThreeNormalizationCertificate) :
    Decidable certificate.IsValid := by
  unfold RankThreeNormalizationCertificate.IsValid
  infer_instance

def rankThreeNormalizationCertificates : List RankThreeNormalizationCertificate :=
  [ ⟨0, -1, -1, 0, !![1, 0, -1; 0, 1, -1; 0, 0, 1]⟩,
    ⟨0, -1, 0, 1, !![1, 0, -1; 0, 1, 0; 0, 0, 1]⟩,
    ⟨0, -1, 1, 0, !![1, 0, -1; 0, 1, 1; 0, 0, 1]⟩,
    ⟨0, 0, -1, 1, !![1, 0, 0; 0, 1, -1; 0, 0, 1]⟩,
    ⟨0, 0, 0, 2, !![1, 0, 0; 0, 1, 0; 0, 0, 1]⟩,
    ⟨0, 0, 1, 1, !![1, 0, 0; 0, 1, 1; 0, 0, 1]⟩,
    ⟨0, 1, -1, 0, !![1, 0, 1; 0, 1, -1; 0, 0, 1]⟩,
    ⟨0, 1, 0, 1, !![1, 0, 1; 0, 1, 0; 0, 0, 1]⟩,
    ⟨0, 1, 1, 0, !![1, 0, 1; 0, 1, 1; 0, 0, 1]⟩,
    ⟨1, -2, -1, 0, !![1, 0, -2; 0, 1, 0; 0, 1, -1]⟩,
    ⟨1, -2, 0, 1, !![1, 0, -2; 0, 0, 1; 0, 1, 0]⟩,
    ⟨1, -2, 1, 0, !![1, 0, -2; 0, 1, 1; 0, 1, 0]⟩,
    ⟨1, -1, -2, 3, !![1, 0, -1; 0, 1, -1; 0, 0, 1]⟩,
    ⟨1, -1, -1, 5, !![1, 0, -1; 0, 1, -1; 0, 0, 1]⟩,
    ⟨1, -1, 0, 6, !![1, 0, -1; 0, 1, 0; 0, 0, 1]⟩,
    ⟨1, -1, 1, 5, !![1, 0, -1; 0, 1, 0; 0, 0, 1]⟩,
    ⟨1, -1, 2, 3, !![1, 0, -1; 0, 1, 1; 0, 0, 1]⟩,
    ⟨1, 0, -3, 0, !![1, 0, 0; 0, 1, -1; 0, 1, -2]⟩,
    ⟨1, 0, -2, 4, !![1, 0, 0; 0, 1, -1; 0, 0, 1]⟩,
    ⟨1, 0, -1, 7, !![1, 0, 0; 0, 1, -1; 0, 0, 1]⟩,
    ⟨1, 0, 0, 8, !![1, 0, 0; 0, 1, 0; 0, 0, 1]⟩,
    ⟨1, 0, 1, 7, !![1, 0, 0; 0, 1, 0; 0, 0, 1]⟩,
    ⟨1, 0, 2, 4, !![1, 0, 0; 0, 1, 1; 0, 0, 1]⟩,
    ⟨1, 0, 3, 0, !![1, 0, 0; 0, 1, 2; 0, 1, 1]⟩,
    ⟨1, 1, -2, 3, !![1, 0, 1; 0, 1, -1; 0, 0, 1]⟩,
    ⟨1, 1, -1, 5, !![1, 0, 1; 0, 1, -1; 0, 0, 1]⟩,
    ⟨1, 1, 0, 6, !![1, 0, 1; 0, 1, 0; 0, 0, 1]⟩,
    ⟨1, 1, 1, 5, !![1, 0, 1; 0, 1, 0; 0, 0, 1]⟩,
    ⟨1, 1, 2, 3, !![1, 0, 1; 0, 1, 1; 0, 0, 1]⟩,
    ⟨1, 2, -1, 0, !![1, 0, 2; 0, 1, 0; 0, 1, -1]⟩,
    ⟨1, 2, 0, 1, !![1, 0, 2; 0, 0, 1; 0, 1, 0]⟩,
    ⟨1, 2, 1, 0, !![1, 0, 2; 0, 1, 1; 0, 1, 0]⟩ ]

theorem rankThreeNormalizationCertificates_length :
    rankThreeNormalizationCertificates.length = 32 := by
  rfl

theorem rankThreeNormalizationCertificates_valid :
    ∀ certificate ∈ rankThreeNormalizationCertificates, certificate.IsValid := by
  decide

theorem exists_rankThreeNormalizationCertificate (index : Fin 2) (cross : Fin 2 → ℤ)
    (hpos : (rankThreeExtensionForm index cross).PosDef) :
    ∃ certificate ∈ rankThreeNormalizationCertificates,
      certificate.parentIndex = index ∧
        certificate.cross0 = cross 0 ∧ certificate.cross1 = cross 1 := by
  have hbound := rankThreeExtension_cross_bound index cross hpos
  have hdisc := rankThreeExtension_discriminant_pos index cross hpos
  have h0 := hbound 0
  have h1 := hbound 1
  have h0lo : -2 ≤ cross 0 := by
    have hscale : binaryEscalatorForm index 0 0 * binaryEscalatorTruant index ≤ 5 := by
      fin_cases index <;> norm_num [binaryEscalatorForm, binaryEscalatorTruant]
    nlinarith [sq_nonneg (cross 0 + 2)]
  have h0hi : cross 0 ≤ 2 := by
    have hscale : binaryEscalatorForm index 0 0 * binaryEscalatorTruant index ≤ 5 := by
      fin_cases index <;> norm_num [binaryEscalatorForm, binaryEscalatorTruant]
    nlinarith [sq_nonneg (cross 0 - 2)]
  have h1lo : -3 ≤ cross 1 := by
    have hscale : binaryEscalatorForm index 1 1 * binaryEscalatorTruant index ≤ 10 := by
      fin_cases index <;> norm_num [binaryEscalatorForm, binaryEscalatorTruant]
    nlinarith [sq_nonneg (cross 1 + 3)]
  have h1hi : cross 1 ≤ 3 := by
    have hscale : binaryEscalatorForm index 1 1 * binaryEscalatorTruant index ≤ 10 := by
      fin_cases index <;> norm_num [binaryEscalatorForm, binaryEscalatorTruant]
    nlinarith [sq_nonneg (cross 1 - 3)]
  fin_cases index <;>
    simp [rankThreeExtensionDiscriminant, rankThreeParentDeterminant,
      rankThreeAdjugateMul, binaryEscalatorTruant, dotProduct,
      Fin.sum_univ_two] at hdisc
  all_goals interval_cases cross 0 <;> interval_cases cross 1
  all_goals first | exact (by decide) | omega

theorem rankThreeExtension_normalizes (index : Fin 2) (cross : Fin 2 → ℤ)
    (hpos : (rankThreeExtensionForm index cross).PosDef) :
    ∃ nodeIndex : Fin 9, ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (ternaryEscalatorForm nodeIndex) change = rankThreeExtensionForm index cross := by
  obtain ⟨certificate, hcertificate, hparent, hcross0, hcross1⟩ :=
    exists_rankThreeNormalizationCertificate index cross hpos
  have hvalid := rankThreeNormalizationCertificates_valid certificate hcertificate
  refine ⟨certificate.nodeIndex, certificate.change, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det]
    rcases hvalid.2 with hdet | hdet
    · rw [hdet]
      exact isUnit_one
    · rw [hdet]
      exact IsUnit.neg isUnit_one
  · have hcross : (![certificate.cross0, certificate.cross1] : Fin 2 → ℤ) = cross := by
      funext i
      fin_cases i
      · exact hcross0
      · exact hcross1
    simpa [hparent, hcross] using hvalid.1

def unitEscalatorForm : Matrix (Fin 1) (Fin 1) ℤ := !![1]

def HasExactTruant {r : ℕ} (form : Matrix (Fin r) (Fin r) ℤ) (value : ℕ) : Prop :=
  ∃ hU : ¬ IsUniversal form, truant form hU = value

theorem truant_congr {r : ℕ} {form₁ form₂ : Matrix (Fin r) (Fin r) ℤ}
    (hform : form₁ = form₂) (hU₁ : ¬ IsUniversal form₁) (hU₂ : ¬ IsUniversal form₂) :
    truant form₁ hU₁ = truant form₂ hU₂ := by
  subst form₂
  rfl

theorem hasExactTruant_of_represents_below_of_not_represents {r : ℕ}
    {form : Matrix (Fin r) (Fin r) ℤ} {value : ℕ} (hvalue : 0 < value)
    (hbelow : ∀ m : ℕ, 0 < m → m < value → Represents form (m : ℤ))
    (hnot : ¬ Represents form (value : ℤ)) : HasExactTruant form value := by
  classical
  have hU : ¬ IsUniversal form := by
    intro hU
    exact hnot (hU value hvalue)
  refine ⟨hU, Nat.le_antisymm ?_ ?_⟩
  · exact Nat.find_min' (exists_missing_of_not_universal hU) ⟨hvalue, hnot⟩
  · by_contra hle
    have hlt : truant form hU < value := Nat.lt_of_not_ge hle
    exact truant_not_represents hU (hbelow _ (truant_pos hU) hlt)

theorem unitEscalator_not_represents_two : ¬ Represents unitEscalatorForm 2 := by
  rintro ⟨x, hx⟩
  let a := x 0
  have heq : a ^ 2 = 2 := by
    simpa [unitEscalatorForm, evalQ, Fin.sum_univ_one, a, pow_two] using hx
  have halower : -1 ≤ a := by nlinarith [sq_nonneg a]
  have haupper : a ≤ 1 := by nlinarith [sq_nonneg a]
  interval_cases a <;> norm_num at heq

theorem unitEscalator_hasExactTruant : HasExactTruant unitEscalatorForm 2 := by
  apply hasExactTruant_of_represents_below_of_not_represents (by norm_num)
  · intro m hmpos hmlt
    have hm : m = 1 := by omega
    subst m
    exact ⟨![1], by norm_num [unitEscalatorForm, evalQ, Fin.sum_univ_one]⟩
  · exact unitEscalator_not_represents_two

theorem binaryEscalatorFormZero_not_represents :
    ¬ Represents (binaryEscalatorForm 0) 3 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  have heq : a ^ 2 + b ^ 2 = 3 := by
    simpa [binaryEscalatorForm, evalQ, Fin.sum_univ_two, a, b, pow_two] using hx
  have halower : -1 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b]
  have haupper : a ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hblower : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hbupper : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
  interval_cases a <;> interval_cases b <;> norm_num at heq

theorem binaryEscalatorFormOne_not_represents :
    ¬ Represents (binaryEscalatorForm 1) 5 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  have heq : a ^ 2 + 2 * b ^ 2 = 5 := by
    simp [binaryEscalatorForm, evalQ, Fin.sum_univ_two] at hx
    dsimp [a, b]
    nlinarith
  have halower : -2 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b]
  have haupper : a ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hblower : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hbupper : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
  interval_cases a <;> interval_cases b <;> norm_num at heq

theorem binaryEscalator_represents_below_truant (index : Fin 2) (m : ℕ)
    (hmpos : 0 < m) (hmlt : m < binaryEscalatorTruant index) :
    Represents (binaryEscalatorForm index) (m : ℤ) := by
  fin_cases index
  · simp [binaryEscalatorTruant] at hmlt
    interval_cases m
    · exact ⟨![1, 0], by norm_num [binaryEscalatorForm, evalQ, Fin.sum_univ_two]⟩
    · exact ⟨![1, 1], by norm_num [binaryEscalatorForm, evalQ, Fin.sum_univ_two]⟩
  · simp [binaryEscalatorTruant] at hmlt
    interval_cases m
    · exact ⟨![1, 0], by norm_num [binaryEscalatorForm, evalQ, Fin.sum_univ_two]⟩
    · exact ⟨![0, 1], by norm_num [binaryEscalatorForm, evalQ, Fin.sum_univ_two]⟩
    · exact ⟨![1, 1], by norm_num [binaryEscalatorForm, evalQ, Fin.sum_univ_two]⟩
    · exact ⟨![2, 0], by norm_num [binaryEscalatorForm, evalQ, Fin.sum_univ_two]⟩

theorem binaryEscalator_hasExactTruant (index : Fin 2) :
    HasExactTruant (binaryEscalatorForm index) (binaryEscalatorTruant index) := by
  apply hasExactTruant_of_represents_below_of_not_represents
  · fin_cases index <;> norm_num [binaryEscalatorTruant]
  · exact binaryEscalator_represents_below_truant index
  · fin_cases index
    · exact binaryEscalatorFormZero_not_represents
    · exact binaryEscalatorFormOne_not_represents

theorem binaryEscalatorTruant_critical (index : Fin 2) :
    (binaryEscalatorTruant index : ℤ) ∈ Submission.Helpers.criticalValues := by
  fin_cases index <;> norm_num [binaryEscalatorTruant, Submission.Helpers.criticalValues]

def vectorBasis {n : ℕ} (vector : Fin n → ℤ) : Matrix (Fin n) (Fin 1) ℤ :=
  fun i _ => vector i

theorem gram_vectorBasis {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (vector : Fin n → ℤ) : gram Q (vectorBasis vector) = !![evalQ Q vector] := by
  apply Matrix.ext
  intro i j
  fin_cases i
  fin_cases j
  simp [gram, vectorBasis, Matrix.mul_apply, evalQ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem embeddedUnitNode {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (vector : Fin n → ℤ) (hnorm : evalQ Q vector = 1) :
    ∃ node : EmbeddedNode Q 1, node.form = unitEscalatorForm := by
  have hgram : gram Q (vectorBasis vector) = unitEscalatorForm := by
    rw [gram_vectorBasis, hnorm]
    rfl
  have hunit : IsUnit unitEscalatorForm := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [unitEscalatorForm]
  have hinjective : Function.Injective (vectorBasis vector).mulVec :=
    mulVec_injective_of_gram_mulVec_injective Q (vectorBasis vector)
      (hgram ▸ Matrix.mulVec_injective_of_isUnit hunit)
  exact ⟨⟨vectorBasis vector, hinjective⟩, hgram⟩

def appendUnitVector {n : ℕ} (basis : Matrix (Fin n) (Fin 1) ℤ)
    (vector : Fin n → ℤ) : Matrix (Fin n) (Fin 2) ℤ :=
  fun i j => ![basis i 0, vector i] j

def appendUnitCross {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (basis : Matrix (Fin n) (Fin 1) ℤ) (vector : Fin n → ℤ) : ℤ :=
  gram Q (appendUnitVector basis vector) 0 1

theorem gram_appendUnitVector_top {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (basis : Matrix (Fin n) (Fin 1) ℤ) (vector : Fin n → ℤ) :
    gram Q (appendUnitVector basis vector) 0 0 = gram Q basis 0 0 := by
  simp [gram, appendUnitVector, Matrix.mul_apply]

theorem gram_appendUnitVector_last {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (basis : Matrix (Fin n) (Fin 1) ℤ) (vector : Fin n → ℤ) :
    gram Q (appendUnitVector basis vector) 1 1 = evalQ Q vector := by
  simp [gram, appendUnitVector, Matrix.mul_apply, evalQ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gram_appendUnitVector_eq_extension {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (node : EmbeddedNode Q 1)
    (hform : node.form = unitEscalatorForm) (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = 2) :
    gram Q (appendUnitVector node.basis vector) =
      rankTwoExtensionForm (appendUnitCross Q node.basis vector) := by
  have hsemidef := gram_posSemidef (appendUnitVector node.basis vector) hQ
  have hsymm : gram Q (appendUnitVector node.basis vector) 1 0 =
      gram Q (appendUnitVector node.basis vector) 0 1 := by
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0)
      hsemidef.isHermitian
    simpa using hentry.symm
  have htop : gram Q (appendUnitVector node.basis vector) 0 0 = 1 := by
    rw [gram_appendUnitVector_top]
    exact congrFun (congrFun hform 0) 0
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact htop
  · rfl
  · exact hsymm
  · exact (gram_appendUnitVector_last Q node.basis vector).trans hnorm

theorem appendUnitVector_injective_of_norm_two {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (node : EmbeddedNode Q 1)
    (hform : node.form = unitEscalatorForm) (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = 2) :
    Function.Injective (appendUnitVector node.basis vector).mulVec := by
  let cross := appendUnitCross Q node.basis vector
  have hextension := gram_appendUnitVector_eq_extension hQ node hform vector hnorm
  have hsemidef := gram_posSemidef (appendUnitVector node.basis vector) hQ
  rw [hextension] at hsemidef
  have hbound : cross ^ 2 ≤ 2 := by
    have h := posSemidef_offDiag_sq_le hsemidef
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by norm_num [rankTwoExtensionForm])
    simpa [rankTwoExtensionForm] using h
  exact mulVec_injective_of_gram_mulVec_injective Q
    (appendUnitVector node.basis vector)
    (hextension ▸ rankTwoExtension_mulVec_injective_of_weak_bound cross hbound)

theorem embeddedBinaryExtension_certifiedNode {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (node : EmbeddedNode Q 1)
    (hform : node.form = unitEscalatorForm) (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = 2) :
    ∃ index : Fin 2, ∃ normalized : EmbeddedNode Q 2,
      normalized.form = binaryEscalatorForm index := by
  have hinjective := appendUnitVector_injective_of_norm_two hQ node hform vector hnorm
  have hextension := gram_appendUnitVector_eq_extension hQ node hform vector hnorm
  have hpos := gram_posDef hQ hinjective
  rw [hextension] at hpos
  obtain ⟨index, change, hchange, hnormalized⟩ :=
    rankTwoExtension_normalizes (appendUnitCross Q node.basis vector) hpos
  let extension : EmbeddedNode Q 2 := ⟨appendUnitVector node.basis vector, hinjective⟩
  obtain ⟨normalized, hnormalizedForm⟩ := extension.exists_normalized_rebase
    (binaryEscalatorForm index) change hchange (by
      change gram (binaryEscalatorForm index) change =
        gram Q (appendUnitVector node.basis vector)
      exact hnormalized.trans hextension.symm)
  exact ⟨index, normalized, hnormalizedForm⟩

def appendBinaryVector {n : ℕ} (basis : Matrix (Fin n) (Fin 2) ℤ)
    (vector : Fin n → ℤ) : Matrix (Fin n) (Fin 3) ℤ :=
  fun i j => ![basis i 0, basis i 1, vector i] j

def appendBinaryCross {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (basis : Matrix (Fin n) (Fin 2) ℤ) (vector : Fin n → ℤ) : Fin 2 → ℤ :=
  fun i => gram Q (appendBinaryVector basis vector) ⟨i.val, by omega⟩ 2

theorem gram_appendBinaryVector_top {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (basis : Matrix (Fin n) (Fin 2) ℤ) (vector : Fin n → ℤ) (i j : Fin 2) :
    gram Q (appendBinaryVector basis vector) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      gram Q basis i j := by
  fin_cases i <;> fin_cases j <;>
    simp [gram, appendBinaryVector, Matrix.mul_apply]

theorem gram_appendBinaryVector_last {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (basis : Matrix (Fin n) (Fin 2) ℤ) (vector : Fin n → ℤ) :
    gram Q (appendBinaryVector basis vector) 2 2 = evalQ Q vector := by
  simp [gram, appendBinaryVector, Matrix.mul_apply, evalQ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gram_appendBinaryVector_eq_extension {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (node : EmbeddedNode Q 2)
    (index : Fin 2) (hform : node.form = binaryEscalatorForm index)
    (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = (binaryEscalatorTruant index : ℤ)) :
    gram Q (appendBinaryVector node.basis vector) =
      rankThreeExtensionForm index (appendBinaryCross Q node.basis vector) := by
  have hsemidef := gram_posSemidef (appendBinaryVector node.basis vector) hQ
  have hsymm (i : Fin 2) :
      gram Q (appendBinaryVector node.basis vector) 2 ⟨i.val, by omega⟩ =
        gram Q (appendBinaryVector node.basis vector) ⟨i.val, by omega⟩ 2 := by
    have hentry := congrArg
      (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 ⟨i.val, by omega⟩)
      hsemidef.isHermitian
    simpa using hentry.symm
  have htop (i j : Fin 2) :
      gram Q (appendBinaryVector node.basis vector) ⟨i.val, by omega⟩
          ⟨j.val, by omega⟩ = binaryEscalatorForm index i j := by
    rw [gram_appendBinaryVector_top]
    exact congrFun (congrFun hform i) j
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact htop 0 0
  · exact htop 0 1
  · rfl
  · exact htop 1 0
  · exact htop 1 1
  · rfl
  · exact hsymm 0
  · exact hsymm 1
  · exact (gram_appendBinaryVector_last Q node.basis vector).trans hnorm

theorem embeddedBinaryExtension_cross_bound_le {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (node : EmbeddedNode Q 2)
    (index : Fin 2) (hform : node.form = binaryEscalatorForm index)
    (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = (binaryEscalatorTruant index : ℤ)) :
    ∀ i, appendBinaryCross Q node.basis vector i ^ 2 ≤
      binaryEscalatorForm index i i * binaryEscalatorTruant index := by
  have hextension := gram_appendBinaryVector_eq_extension hQ node index hform vector hnorm
  have hsemidef := gram_posSemidef (appendBinaryVector node.basis vector) hQ
  rw [hextension] at hsemidef
  have hparent := node.posDef hQ
  rw [hform] at hparent
  intro i
  let i3 : Fin 3 := ⟨i.val, by omega⟩
  have hdiag : 0 < rankThreeExtensionForm index
      (appendBinaryCross Q node.basis vector) i3 i3 := by
    fin_cases i <;> simpa [rankThreeExtensionForm, i3] using hparent.diag_pos
  have hbound := posSemidef_offDiag_sq_le hsemidef
    (i := i3) (j := (2 : Fin 3)) hdiag
  fin_cases i <;> simpa [rankThreeExtensionForm, i3] using hbound

theorem appendBinaryVector_injective_of_truant {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (node : EmbeddedNode Q 2)
    (index : Fin 2) (hform : node.form = binaryEscalatorForm index)
    (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = (binaryEscalatorTruant index : ℤ)) :
    Function.Injective (appendBinaryVector node.basis vector).mulVec := by
  let cross := appendBinaryCross Q node.basis vector
  have hbound : ∀ i, cross i ^ 2 ≤
      binaryEscalatorForm index i i * binaryEscalatorTruant index :=
    embeddedBinaryExtension_cross_bound_le hQ node index hform vector hnorm
  have hdisc := rankThreeExtension_discriminant_ne_zero_of_weak_bound index cross hbound
  have hextension := gram_appendBinaryVector_eq_extension hQ node index hform vector hnorm
  exact mulVec_injective_of_gram_mulVec_injective Q
    (appendBinaryVector node.basis vector)
    (hextension ▸ rankThreeExtension_mulVec_injective index cross hdisc)

theorem embeddedTernaryExtension_certifiedNode {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (node : EmbeddedNode Q 2)
    (index : Fin 2) (hform : node.form = binaryEscalatorForm index)
    (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = (binaryEscalatorTruant index : ℤ)) :
    ∃ nodeIndex : Fin 9, ∃ normalized : EmbeddedNode Q 3,
      normalized.form = ternaryEscalatorForm nodeIndex := by
  have hinjective := appendBinaryVector_injective_of_truant
    hQ node index hform vector hnorm
  have hextension := gram_appendBinaryVector_eq_extension hQ node index hform vector hnorm
  have hpos := gram_posDef hQ hinjective
  rw [hextension] at hpos
  obtain ⟨nodeIndex, change, hchange, hnormalized⟩ :=
    rankThreeExtension_normalizes index (appendBinaryCross Q node.basis vector) hpos
  let extension : EmbeddedNode Q 3 := ⟨appendBinaryVector node.basis vector, hinjective⟩
  obtain ⟨normalized, hnormalizedForm⟩ := extension.exists_normalized_rebase
    (ternaryEscalatorForm nodeIndex) change hchange (by
      change gram (ternaryEscalatorForm nodeIndex) change =
        gram Q (appendBinaryVector node.basis vector)
      exact hnormalized.trans hextension.symm)
  exact ⟨nodeIndex, normalized, hnormalizedForm⟩

theorem initialEscalation_reachesTernary_of_truant_not_critical {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (hU : ¬ IsUniversal Q)
    (hnotcritical : (truant Q hU : ℤ) ∉ criticalValues) :
    ∃ index : Fin 9, ∃ node : EmbeddedNode Q 3,
      node.form = ternaryEscalatorForm index ∧
        ternaryEscalatorTruant index < truant Q hU := by
  have hne1 : truant Q hU ≠ 1 := by
    intro htruant
    apply hnotcritical
    rw [htruant]
    norm_num [criticalValues]
  have htruant1 : 1 < truant Q hU := by
    have := truant_pos hU
    omega
  obtain ⟨vector1, hvector1⟩ :=
    represents_of_lt_truant hU (by norm_num) htruant1
  obtain ⟨node1, hnode1Form⟩ := embeddedUnitNode vector1 hvector1
  obtain ⟨hunitU, hunitTruant⟩ := unitEscalator_hasExactTruant
  have hnode1U : ¬ IsUniversal node1.form := by
    rw [hnode1Form]
    exact hunitU
  have hnode1Truant : truant node1.form hnode1U = 2 := by
    exact (truant_congr hnode1Form hnode1U hunitU).trans hunitTruant
  have htwoLe : 2 ≤ truant Q hU := by
    rw [← hnode1Truant]
    exact node1.truant_le_ambient hnode1U hU
  have hne2 : truant Q hU ≠ 2 := by
    intro htruant
    apply hnotcritical
    rw [htruant]
    norm_num [criticalValues]
  have htruant2 : 2 < truant Q hU := lt_of_le_of_ne htwoLe hne2.symm
  obtain ⟨vector2, hvector2⟩ :=
    represents_of_lt_truant hU (by norm_num) htruant2
  obtain ⟨binaryIndex, node2, hnode2Form⟩ :=
    embeddedBinaryExtension_certifiedNode hQ node1 hnode1Form vector2 hvector2
  obtain ⟨hbinaryU, hbinaryTruant⟩ := binaryEscalator_hasExactTruant binaryIndex
  have hnode2U : ¬ IsUniversal node2.form := by
    rw [hnode2Form]
    exact hbinaryU
  have hnode2Truant :
      truant node2.form hnode2U = binaryEscalatorTruant binaryIndex := by
    exact (truant_congr hnode2Form hnode2U hbinaryU).trans hbinaryTruant
  have hbinaryLe : binaryEscalatorTruant binaryIndex ≤ truant Q hU := by
    rw [← hnode2Truant]
    exact node2.truant_le_ambient hnode2U hU
  have hbinaryNe : truant Q hU ≠ binaryEscalatorTruant binaryIndex := by
    intro htruant
    apply hnotcritical
    rw [htruant]
    exact binaryEscalatorTruant_critical binaryIndex
  have hbinaryLt : binaryEscalatorTruant binaryIndex < truant Q hU :=
    lt_of_le_of_ne hbinaryLe hbinaryNe.symm
  have hbinaryPos : 0 < binaryEscalatorTruant binaryIndex := by
    fin_cases binaryIndex <;> norm_num [binaryEscalatorTruant]
  obtain ⟨vector3, hvector3⟩ :=
    represents_of_lt_truant hU hbinaryPos hbinaryLt
  obtain ⟨ternaryIndex, node3, hnode3Form⟩ :=
    embeddedTernaryExtension_certifiedNode
      hQ node2 binaryIndex hnode2Form vector3 hvector3
  obtain ⟨hternaryU, hternaryTruant⟩ :=
    ternaryEscalator_hasExactTruant ternaryIndex
  have hnode3U : ¬ IsUniversal node3.form := by
    rw [hnode3Form]
    exact hternaryU
  have hnode3Truant :
      truant node3.form hnode3U = ternaryEscalatorTruant ternaryIndex := by
    exact (truant_congr hnode3Form hnode3U hternaryU).trans hternaryTruant
  have hternaryLe : ternaryEscalatorTruant ternaryIndex ≤ truant Q hU := by
    rw [← hnode3Truant]
    exact node3.truant_le_ambient hnode3U hU
  have hternaryNe : truant Q hU ≠ ternaryEscalatorTruant ternaryIndex := by
    intro htruant
    apply hnotcritical
    rw [htruant]
    exact ternaryEscalatorTruant_critical ternaryIndex
  exact ⟨ternaryIndex, node3, hnode3Form,
    lt_of_le_of_ne hternaryLe hternaryNe.symm⟩

theorem initialEscalation_reachesRankFour_of_truant_not_critical {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (hU : ¬ IsUniversal Q)
    (hnotcritical : (truant Q hU : ℤ) ∉ criticalValues) :
    ∃ certificate ∈ ternaryEscalatorCertificates,
      ∃ node : EmbeddedNode Q 4, node.form = certificate.quaternaryForm := by
  obtain ⟨index, node, hnodeForm, htruantLt⟩ :=
    initialEscalation_reachesTernary_of_truant_not_critical hQ hU hnotcritical
  have htruantPos : 0 < ternaryEscalatorTruant index := by
    fin_cases index <;> norm_num [ternaryEscalatorTruant]
  obtain ⟨vector, hvector⟩ :=
    represents_of_lt_truant hU htruantPos htruantLt
  exact embeddedTruantExtension_certifiedNode hQ node index hnodeForm vector hvector

theorem noncritical_truant_yields_nonuniversal_rankFourCertificate {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (hU : ¬ IsUniversal Q)
    (hnotcritical : (truant Q hU : ℤ) ∉ criticalValues) :
    ∃ certificate ∈ ternaryEscalatorCertificates,
      ¬ IsUniversal certificate.quaternaryForm := by
  obtain ⟨certificate, hcertificate, node, hnodeForm⟩ :=
    initialEscalation_reachesRankFour_of_truant_not_critical hQ hU hnotcritical
  refine ⟨certificate, hcertificate, ?_⟩
  intro hcertificateUniversal
  apply hU
  apply node.universal_ambient
  rw [hnodeForm]
  exact hcertificateUniversal

theorem truant_mem_critical_of_rankFour_semantics {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (hnonexceptional : ∀ certificate ∈ nonexceptionalTernaryCertificates,
      IsUniversal certificate.quaternaryForm)
    (hexceptional : ∀ certificate ∈ exceptionalQuaternaryCertificates,
      certificate.RepresentsEveryOtherPositive)
    (hU : ¬ IsUniversal Q) : (truant Q hU : ℤ) ∈ criticalValues := by
  by_contra hnotcritical
  obtain ⟨certificate, hcertificate, node, hnodeForm⟩ :=
    initialEscalation_reachesRankFour_of_truant_not_critical hQ hU hnotcritical
  by_cases hexception : certificate ∈ exceptionalTernaryCertificates
  · obtain ⟨exceptional, hexceptionalMem, hform, hexceptionCritical⟩ :=
      exceptionalTernaryCertificate_has_matching_quaternary hexception
    have htruantNe : truant Q hU ≠ exceptional.exception := by
      intro heq
      apply hnotcritical
      rw [heq]
      exact hexceptionCritical
    have hrep : Represents exceptional.form (truant Q hU : ℤ) :=
      hexceptional exceptional hexceptionalMem _ (truant_pos hU) htruantNe
    apply truant_not_represents hU
    apply node.represents_ambient
    rw [hnodeForm, hform]
    exact hrep
  · have hnonexceptionalMem : certificate ∈ nonexceptionalTernaryCertificates := by
      exact List.mem_filter.mpr ⟨hcertificate, decide_eq_true hexception⟩
    apply hU
    apply node.universal_ambient
    rw [hnodeForm]
    exact hnonexceptional certificate hnonexceptionalMem

theorem truant_mem_critical_of_rankFour_squarefree_semantics {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (hnonexceptional : ∀ certificate ∈ nonexceptionalTernaryCertificates,
      RepresentsSquarefreeNoncritical certificate.quaternaryForm)
    (hexceptional : ∀ certificate ∈ exceptionalTernaryCertificates,
      RepresentsSquarefreeNoncritical certificate.quaternaryForm)
    (hU : ¬ IsUniversal Q) : (truant Q hU : ℤ) ∈ criticalValues := by
  by_contra hnotcritical
  obtain ⟨certificate, hcertificate, node, hnodeForm⟩ :=
    initialEscalation_reachesRankFour_of_truant_not_critical hQ hU hnotcritical
  have hsemantic : RepresentsSquarefreeNoncritical certificate.quaternaryForm := by
    by_cases hexception : certificate ∈ exceptionalTernaryCertificates
    · exact hexceptional certificate hexception
    · exact hnonexceptional certificate
        (List.mem_filter.mpr ⟨hcertificate, decide_eq_true hexception⟩)
  apply truant_not_represents hU
  apply node.represents_ambient
  rw [hnodeForm]
  exact hsemantic _ (truant_pos hU) (truant_squarefree hU) hnotcritical

theorem universal_of_critical_and_rankFour_semantics {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (hcritical : ∀ k ∈ criticalValues, Represents Q k)
    (hnonexceptional : ∀ certificate ∈ nonexceptionalTernaryCertificates,
      IsUniversal certificate.quaternaryForm)
    (hexceptional : ∀ certificate ∈ exceptionalQuaternaryCertificates,
      certificate.RepresentsEveryOtherPositive) :
    IsUniversal Q := by
  apply critical_forces_universal_of_truant_mem hcritical
  exact truant_mem_critical_of_rankFour_semantics hQ hnonexceptional hexceptional

theorem universal_of_critical_and_rankFour_squarefree_semantics {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (hcritical : ∀ k ∈ criticalValues, Represents Q k)
    (hnonexceptional : ∀ certificate ∈ nonexceptionalTernaryCertificates,
      RepresentsSquarefreeNoncritical certificate.quaternaryForm)
    (hexceptional : ∀ certificate ∈ exceptionalTernaryCertificates,
      RepresentsSquarefreeNoncritical certificate.quaternaryForm) :
    IsUniversal Q := by
  apply critical_forces_universal_of_truant_mem hcritical
  exact truant_mem_critical_of_rankFour_squarefree_semantics hQ hnonexceptional hexceptional

end Submission.Escalator
