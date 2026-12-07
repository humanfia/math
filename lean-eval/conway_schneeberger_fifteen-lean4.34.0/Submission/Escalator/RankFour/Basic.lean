import Submission.Escalator.Certificates

set_option maxRecDepth 10000

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

def rankFourParentDeterminant (index : Fin 9) : ℤ :=
  ![1, 2, 3, 4, 6, 7, 8, 9, 10] index

def rankFourAdjugateMul (index : Fin 9) (cross : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![ ![cross 0, cross 1, cross 2],
     ![2 * cross 0, 2 * cross 1, cross 2],
     ![3 * cross 0, 3 * cross 1, cross 2],
     ![4 * cross 0, 2 * cross 1, 2 * cross 2],
     ![6 * cross 0, 3 * cross 1, 2 * cross 2],
     ![7 * cross 0, 4 * cross 1 - cross 2, -cross 1 + 2 * cross 2],
     ![8 * cross 0, 4 * cross 1, 2 * cross 2],
     ![9 * cross 0, 5 * cross 1 - cross 2, -cross 1 + 2 * cross 2],
     ![10 * cross 0, 5 * cross 1, 2 * cross 2] ] index

def rankFourExtensionDiscriminant (index : Fin 9) (cross : Fin 3 → ℤ) : ℤ :=
  rankFourParentDeterminant index * ternaryEscalatorTruant index -
    cross ⬝ᵥ rankFourAdjugateMul index cross

def rankFourExtensionForm (index : Fin 9) (cross : Fin 3 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  let parent := ternaryEscalatorForm index
  !![parent 0 0, parent 0 1, parent 0 2, cross 0;
     parent 1 0, parent 1 1, parent 1 2, cross 1;
     parent 2 0, parent 2 1, parent 2 2, cross 2;
     cross 0, cross 1, cross 2, (ternaryEscalatorTruant index : ℤ)]

def rankFourDeterminantWitness (index : Fin 9) (cross : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![rankFourAdjugateMul index cross 0, rankFourAdjugateMul index cross 1,
    rankFourAdjugateMul index cross 2, -rankFourParentDeterminant index]

theorem rankFourParentDeterminant_pos (index : Fin 9) :
    0 < rankFourParentDeterminant index := by
  fin_cases index <;> norm_num [rankFourParentDeterminant]

theorem rankFourDeterminantWitness_ne_zero (index : Fin 9) (cross : Fin 3 → ℤ) :
    rankFourDeterminantWitness index cross ≠ 0 := by
  intro hzero
  have hlast := congrFun hzero 3
  have hpos := rankFourParentDeterminant_pos index
  simp [rankFourDeterminantWitness] at hlast
  omega

theorem evalQ_rankFourDeterminantWitness (index : Fin 9) (cross : Fin 3 → ℤ) :
    evalQ (rankFourExtensionForm index cross) (rankFourDeterminantWitness index cross) =
      rankFourParentDeterminant index * rankFourExtensionDiscriminant index cross := by
  fin_cases index <;>
    simp [rankFourExtensionForm, rankFourDeterminantWitness,
      rankFourExtensionDiscriminant, rankFourParentDeterminant, rankFourAdjugateMul,
      ternaryEscalatorForm, ternaryEscalatorTruant, evalQ, Fin.sum_univ_four,
      Fin.sum_univ_three, dotProduct] <;> ring

theorem rankFourExtension_discriminant_pos (index : Fin 9) (cross : Fin 3 → ℤ)
    (hpos : (rankFourExtensionForm index cross).PosDef) :
    0 < rankFourExtensionDiscriminant index cross := by
  have hquad : 0 < evalQ (rankFourExtensionForm index cross)
      (rankFourDeterminantWitness index cross) := by
    rw [evalQ_eq_dotProduct_mulVec]
    exact hpos.dotProduct_mulVec_pos (rankFourDeterminantWitness_ne_zero index cross)
  rw [evalQ_rankFourDeterminantWitness] at hquad
  nlinarith [rankFourParentDeterminant_pos index]

theorem rankFourExtension_cross_bound (index : Fin 9) (cross : Fin 3 → ℤ)
    (hpos : (rankFourExtensionForm index cross).PosDef) (i : Fin 3) :
    cross i ^ 2 < ternaryEscalatorForm index i i * ternaryEscalatorTruant index := by
  let i4 : Fin 4 := ⟨i.val, by omega⟩
  have hne : i4 ≠ (3 : Fin 4) := by
    apply Fin.ne_of_val_ne
    simp [i4]
    omega
  have hbound := posDef_offDiag_sq_lt hpos hne
  fin_cases i <;> simpa [rankFourExtensionForm, i4] using hbound

set_option maxHeartbeats 4000000 in
theorem rankFourExtension_discriminant_ne_zero_of_weak_bound
    (index : Fin 9) (cross : Fin 3 → ℤ)
    (hbound : ∀ i, cross i ^ 2 ≤
      ternaryEscalatorForm index i i * ternaryEscalatorTruant index) :
    rankFourExtensionDiscriminant index cross ≠ 0 := by
  intro hzero
  have h0 := hbound 0
  have h1 := hbound 1
  have h2 := hbound 2
  have hscale0 :
      ternaryEscalatorForm index 0 0 * ternaryEscalatorTruant index ≤ 14 := by
    fin_cases index <;> norm_num [ternaryEscalatorForm, ternaryEscalatorTruant]
  have hscale1 :
      ternaryEscalatorForm index 1 1 * ternaryEscalatorTruant index ≤ 28 := by
    fin_cases index <;> norm_num [ternaryEscalatorForm, ternaryEscalatorTruant]
  have hscale (i : Fin 3) :
      ternaryEscalatorForm index i i * ternaryEscalatorTruant index ≤ 56 := by
    fin_cases index <;> fin_cases i <;>
      norm_num [ternaryEscalatorForm, ternaryEscalatorTruant]
  have hscale2 := hscale 2
  have hx0 : -3 ≤ cross 0 ∧ cross 0 ≤ 3 := by
    constructor <;> nlinarith [sq_nonneg (cross 0 + 3), sq_nonneg (cross 0 - 3)]
  have hx1 : -5 ≤ cross 1 ∧ cross 1 ≤ 5 := by
    constructor <;> nlinarith [sq_nonneg (cross 1 + 5), sq_nonneg (cross 1 - 5)]
  have hx2 : -7 ≤ cross 2 ∧ cross 2 ≤ 7 := by
    constructor <;> nlinarith [sq_nonneg (cross 2 + 7), sq_nonneg (cross 2 - 7)]
  rcases hx0 with ⟨hx0lo, hx0hi⟩
  rcases hx1 with ⟨hx1lo, hx1hi⟩
  rcases hx2 with ⟨hx2lo, hx2hi⟩
  fin_cases index <;>
    simp [rankFourExtensionDiscriminant, rankFourParentDeterminant,
      rankFourAdjugateMul, ternaryEscalatorTruant,
      dotProduct, Fin.sum_univ_three] at hzero
  all_goals interval_cases cross 0 <;> interval_cases cross 1 <;>
    interval_cases cross 2 <;> norm_num at hzero

theorem rankFourExtension_kernel_identity (index : Fin 9) (cross : Fin 3 → ℤ)
    (coefficients : Fin 4 → ℤ) :
    rankFourExtensionDiscriminant index cross * coefficients 3 =
      rankFourParentDeterminant index *
          ((rankFourExtensionForm index cross) *ᵥ coefficients) 3 -
        rankFourAdjugateMul index cross ⬝ᵥ
          ![((rankFourExtensionForm index cross) *ᵥ coefficients) 0,
            ((rankFourExtensionForm index cross) *ᵥ coefficients) 1,
            ((rankFourExtensionForm index cross) *ᵥ coefficients) 2] := by
  fin_cases index <;>
    simp [rankFourExtensionDiscriminant, rankFourParentDeterminant,
      rankFourAdjugateMul, rankFourExtensionForm, Matrix.mulVec,
      ternaryEscalatorForm, ternaryEscalatorTruant,
      Fin.sum_univ_four, Fin.sum_univ_three, dotProduct] <;> ring

theorem rankFourExtension_mulVec_injective (index : Fin 9) (cross : Fin 3 → ℤ)
    (hdisc : rankFourExtensionDiscriminant index cross ≠ 0) :
    Function.Injective (rankFourExtensionForm index cross).mulVec := by
  intro x y hxy
  let coefficients := x - y
  have hkernel : rankFourExtensionForm index cross *ᵥ coefficients = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hlastProduct : rankFourExtensionDiscriminant index cross * coefficients 3 = 0 := by
    rw [rankFourExtension_kernel_identity]
    simp [hkernel]
  have hlast : coefficients 3 = 0 := (mul_eq_zero.mp hlastProduct).resolve_left hdisc
  have hlast' : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Matrix.vecTail coefficients))) = 0 := by
    change Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Matrix.vecTail coefficients))) = 0 at hlast
    exact hlast
  have h0 := congrFun hkernel 0
  have h1 := congrFun hkernel 1
  have h2 := congrFun hkernel 2
  have hfirst : coefficients 0 = 0 ∧ coefficients 1 = 0 ∧ coefficients 2 = 0 := by
    change Matrix.vecHead coefficients = 0 ∧
      Matrix.vecHead (Matrix.vecTail coefficients) = 0 ∧
      Matrix.vecHead (Matrix.vecTail (Matrix.vecTail coefficients)) = 0
    fin_cases index <;>
      simp [rankFourExtensionForm, ternaryEscalatorForm,
        Matrix.mulVec, hlast'] at h0 h1 h2
    all_goals omega
  have hcoefficients : coefficients = 0 := by
    funext i
    fin_cases i
    · exact hfirst.1
    · exact hfirst.2.1
    · exact hfirst.2.2
    · exact hlast
  exact sub_eq_zero.mp hcoefficients

def rankFourExtensionParent (code : ℕ) : Fin 9 :=
  ⟨code % 9, Nat.mod_lt _ (by norm_num)⟩

def rankFourExtensionCross (code : ℕ) (i : Fin 3) : ℤ :=
  ((code / 9 / 17 ^ i.val) % 17 : ℕ) - 8

def IsPositiveRankFourExtensionCode (code : ℕ) : Prop :=
  let index := rankFourExtensionParent code
  let cross := rankFourExtensionCross code
  (∀ i, cross i ^ 2 < ternaryEscalatorForm index i i * ternaryEscalatorTruant index) ∧
    0 < rankFourExtensionDiscriminant index cross

instance instDecidableIsPositiveRankFourExtensionCode
    (code : ℕ) : Decidable (IsPositiveRankFourExtensionCode code) := by
  unfold IsPositiveRankFourExtensionCode
  infer_instance

def rankFourExtensionCodeBlock (block : ℕ) : List ℕ :=
  (List.range' (block * 500) (min 500 (9 * 17 ^ 3 - block * 500))).filter
    IsPositiveRankFourExtensionCode

def rankFourPositiveExtensionCodes : List ℕ :=
  (List.range 89).flatMap rankFourExtensionCodeBlock

def rankFourEncodeExtension (index : Fin 9) (cross : Fin 3 → ℤ) : ℕ :=
  index.val + 9 * ((cross 0 + 8).toNat +
    17 * ((cross 1 + 8).toNat + 17 * (cross 2 + 8).toNat))

theorem rankFourEncodeExtension_parent (index : Fin 9) (cross : Fin 3 → ℤ) :
    rankFourExtensionParent (rankFourEncodeExtension index cross) = index := by
  apply Fin.ext
  change (index.val + 9 * ((cross 0 + 8).toNat +
    17 * ((cross 1 + 8).toNat + 17 * (cross 2 + 8).toNat))) % 9 = index.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt index.isLt]

theorem rankFourEncodeExtension_cross (index : Fin 9) (cross : Fin 3 → ℤ)
    (hcross : ∀ i, -8 ≤ cross i ∧ cross i ≤ 8) :
    rankFourExtensionCross (rankFourEncodeExtension index cross) = cross := by
  have h0range := hcross 0
  have h1range := hcross 1
  have h2range := hcross 2
  have h0nonneg : 0 ≤ cross 0 + 8 := by omega
  have h1nonneg : 0 ≤ cross 1 + 8 := by omega
  have h2nonneg : 0 ≤ cross 2 + 8 := by omega
  have h0cast : ((cross 0 + 8).toNat : ℤ) = cross 0 + 8 :=
    Int.toNat_of_nonneg h0nonneg
  have h1cast : ((cross 1 + 8).toNat : ℤ) = cross 1 + 8 :=
    Int.toNat_of_nonneg h1nonneg
  have h2cast : ((cross 2 + 8).toNat : ℤ) = cross 2 + 8 :=
    Int.toNat_of_nonneg h2nonneg
  have h0lt : (cross 0 + 8).toNat < 17 := by omega
  have h1lt : (cross 1 + 8).toNat < 17 := by omega
  have h2lt : (cross 2 + 8).toNat < 17 := by omega
  have hdiv9 : rankFourEncodeExtension index cross / 9 =
      (cross 0 + 8).toNat + 17 * ((cross 1 + 8).toNat + 17 * (cross 2 + 8).toNat) := by
    simp [rankFourEncodeExtension, Nat.add_mul_div_left, Nat.div_eq_of_lt index.isLt]
  have hdiv17 : rankFourEncodeExtension index cross / 9 / 17 =
      (cross 1 + 8).toNat + 17 * (cross 2 + 8).toNat := by
    rw [hdiv9, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h0lt, zero_add]
  have hdiv289 : rankFourEncodeExtension index cross / 9 / 17 ^ 2 =
      (cross 2 + 8).toNat := by
    rw [show 17 ^ 2 = 17 * 17 by norm_num, ← Nat.div_div_eq_div_mul, hdiv17,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h1lt, zero_add]
  funext i
  fin_cases i
  · simp only [rankFourExtensionCross, pow_zero, Nat.div_one]
    rw [hdiv9, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0lt]
    simp [h0cast]
  · simp only [rankFourExtensionCross, pow_one]
    rw [hdiv9, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h0lt,
      zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt]
    simp [h1cast]
  · simp only [rankFourExtensionCross]
    rw [hdiv289, Nat.mod_eq_of_lt h2lt]
    simp [h2cast]

theorem rankFourExtension_cross_range (index : Fin 9) (cross : Fin 3 → ℤ)
    (hbound : ∀ i, cross i ^ 2 <
      ternaryEscalatorForm index i i * ternaryEscalatorTruant index) :
    ∀ i, -8 ≤ cross i ∧ cross i ≤ 8 := by
  intro i
  have hi := hbound i
  have hscale : ternaryEscalatorForm index i i * ternaryEscalatorTruant index ≤ 70 := by
    fin_cases index <;> fin_cases i <;>
      norm_num [ternaryEscalatorForm, ternaryEscalatorTruant]
  constructor <;> nlinarith [hi, sq_nonneg (cross i + 8), sq_nonneg (cross i - 8)]

theorem rankFourEncodeExtension_mem (index : Fin 9) (cross : Fin 3 → ℤ)
    (hbound : ∀ i, cross i ^ 2 <
      ternaryEscalatorForm index i i * ternaryEscalatorTruant index)
    (hdisc : 0 < rankFourExtensionDiscriminant index cross) :
    rankFourEncodeExtension index cross ∈ rankFourPositiveExtensionCodes := by
  have hrange := rankFourExtension_cross_range index cross hbound
  have hparent := rankFourEncodeExtension_parent index cross
  have hcross := rankFourEncodeExtension_cross index cross hrange
  let code := rankFourEncodeExtension index cross
  let block := code / 500
  have hcode : code < 9 * 17 ^ 3 := by
    simp only [code, rankFourEncodeExtension]
    have h0 := hrange 0
    have h1 := hrange 1
    have h2 := hrange 2
    omega
  have hblock : block < 89 := by
    simp only [block]
    omega
  have hblockStart : block * 500 ≤ code := by
    simp only [block]
    omega
  have hblockEnd : code < block * 500 +
      min 500 (9 * 17 ^ 3 - block * 500) := by
    simp only [block]
    omega
  rw [rankFourPositiveExtensionCodes, List.mem_flatMap]
  refine ⟨block, List.mem_range.mpr hblock, ?_⟩
  apply (List.mem_filter).2
  refine ⟨List.mem_range'_1.mpr ⟨hblockStart, hblockEnd⟩, ?_⟩
  apply decide_eq_true
  unfold IsPositiveRankFourExtensionCode
  simpa [code, hparent, hcross] using And.intro hbound hdisc


def rankFourCertifiedNode (index : Fin 207) : TernaryEscalatorCertificate :=
  ternaryEscalatorCertificates.get ⟨index.val, by
    rw [ternaryEscalatorCertificates_length]
    exact index.isLt⟩

structure RankFourNormalizationCertificate where
  nodeIndex : ℕ
  change : Matrix (Fin 4) (Fin 4) ℤ
  deriving DecidableEq

def RankFourNormalizationCertificate.IsValid
    (certificate : RankFourNormalizationCertificate) (extensionCode : ℕ) : Prop :=
  certificate.nodeIndex < 207 ∧
    gram (rankFourCertifiedNode ⟨certificate.nodeIndex % 207,
      Nat.mod_lt _ (by norm_num)⟩).quaternaryForm certificate.change =
      rankFourExtensionForm (rankFourExtensionParent extensionCode)
        (rankFourExtensionCross extensionCode) ∧
    (certificate.change.det = 1 ∨ certificate.change.det = -1)

instance instDecidableRankFourNormalizationCertificateIsValid
    (certificate : RankFourNormalizationCertificate) (extensionCode : ℕ) :
    Decidable (certificate.IsValid extensionCode) := by
  unfold RankFourNormalizationCertificate.IsValid
  infer_instance

end Submission.Escalator
