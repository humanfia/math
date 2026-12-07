import Mathlib.NumberTheory.SumFourSquares
import Submission.Escalator.Certificates
import Submission.Escalator.Path

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open Submission.Helpers

def RepresentsSquarefreeNoncritical {r : ℕ} (form : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∀ m : ℕ, 0 < m → Squarefree m → (m : ℤ) ∉ criticalValues →
    Represents form (m : ℤ)

theorem representsSquarefreeNoncritical_of_universal {r : ℕ}
    {form : Matrix (Fin r) (Fin r) ℤ} (hU : IsUniversal form) :
    RepresentsSquarefreeNoncritical form := by
  intro m hm _hsquarefree _hnotcritical
  exact hU m hm

def fourSquaresForm : Matrix (Fin 4) (Fin 4) ℤ := 1

theorem evalQ_fourSquaresForm (x : Fin 4 → ℤ) :
    evalQ fourSquaresForm x = ∑ i, x i ^ 2 := by
  classical
  rw [evalQ_eq_dotProduct_mulVec]
  simp [fourSquaresForm, dotProduct, pow_two]

theorem fourSquaresForm_universal : IsUniversal fourSquaresForm := by
  intro m _hm
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares m
  refine ⟨![a, b, c, d], ?_⟩
  rw [evalQ_fourSquaresForm]
  simp only [Fin.sum_univ_four]
  change (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (m : ℤ)
  exact_mod_cast habcd

theorem pair_squares_as_twice {a b : ℕ}
    (h : (Even a ∧ Even b) ∨ (Odd a ∧ Odd b)) :
    ∃ u v : ℤ, (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 2 * u ^ 2 + 2 * v ^ 2 := by
  rcases h with ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ | ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  · refine ⟨(u : ℤ) + v, (u : ℤ) - v, ?_⟩
    push_cast
    ring
  · refine ⟨(u : ℤ) + v + 1, (u : ℤ) - v, ?_⟩
    push_cast
    ring

def oneOneTwoTwoForm : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2]

theorem evalQ_oneOneTwoTwoForm (x : Fin 4 → ℤ) :
    evalQ oneOneTwoTwoForm x = x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 := by
  simp [oneOneTwoTwoForm, evalQ, Fin.sum_univ_four, pow_two]
  ring

theorem oneOneTwoTwoForm_universal : IsUniversal oneOneTwoTwoForm := by
  intro m _hm
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares m
  have habcdZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = m := by
    exact_mod_cast habcd
  rcases a.even_or_odd with ha | ha
  · rcases b.even_or_odd with hb | hb
    · obtain ⟨u, v, huv⟩ := pair_squares_as_twice (Or.inl ⟨ha, hb⟩)
      refine ⟨![c, d, u, v], ?_⟩
      rw [evalQ_oneOneTwoTwoForm]
      simp
      nlinarith
    · rcases c.even_or_odd with hc | hc
      · obtain ⟨u, v, huv⟩ := pair_squares_as_twice (Or.inl ⟨ha, hc⟩)
        refine ⟨![b, d, u, v], ?_⟩
        rw [evalQ_oneOneTwoTwoForm]
        simp
        nlinarith
      · obtain ⟨u, v, huv⟩ := pair_squares_as_twice (Or.inr ⟨hb, hc⟩)
        refine ⟨![a, d, u, v], ?_⟩
        rw [evalQ_oneOneTwoTwoForm]
        simp
        nlinarith
  · rcases b.even_or_odd with hb | hb
    · rcases c.even_or_odd with hc | hc
      · obtain ⟨u, v, huv⟩ := pair_squares_as_twice (Or.inl ⟨hb, hc⟩)
        refine ⟨![a, d, u, v], ?_⟩
        rw [evalQ_oneOneTwoTwoForm]
        simp
        nlinarith
      · obtain ⟨u, v, huv⟩ := pair_squares_as_twice (Or.inr ⟨ha, hc⟩)
        refine ⟨![b, d, u, v], ?_⟩
        rw [evalQ_oneOneTwoTwoForm]
        simp
        nlinarith
    · obtain ⟨u, v, huv⟩ := pair_squares_as_twice (Or.inr ⟨ha, hb⟩)
      refine ⟨![c, d, u, v], ?_⟩
      rw [evalQ_oneOneTwoTwoForm]
      simp
      nlinarith

def fourSquaresCertificate : TernaryEscalatorCertificate := ⟨1, 1, 1, 1, 0, 0, 0⟩

theorem fourSquaresCertificate_mem : fourSquaresCertificate ∈ ternaryEscalatorCertificates := by
  decide

theorem fourSquaresCertificate_form :
    fourSquaresCertificate.quaternaryForm = fourSquaresForm := by
  decide

theorem fourSquaresCertificate_universal :
    IsUniversal fourSquaresCertificate.quaternaryForm := by
  simpa [fourSquaresCertificate_form] using fourSquaresForm_universal

def oneOneTwoTwoCertificate : TernaryEscalatorCertificate := ⟨4, 1, 2, 2, 0, 0, 0⟩

theorem oneOneTwoTwoCertificate_mem :
    oneOneTwoTwoCertificate ∈ ternaryEscalatorCertificates := by
  decide

theorem oneOneTwoTwoCertificate_form :
    oneOneTwoTwoCertificate.quaternaryForm = oneOneTwoTwoForm := by
  decide

theorem oneOneTwoTwoCertificate_universal :
    IsUniversal oneOneTwoTwoCertificate.quaternaryForm := by
  simpa [oneOneTwoTwoCertificate_form] using oneOneTwoTwoForm_universal

theorem evalQ_certificate_quaternaryForm
    (certificate : TernaryEscalatorCertificate) (x₀ x₁ x₂ x₃ : ℤ) :
    evalQ certificate.quaternaryForm ![x₀, x₁, x₂, x₃] =
      x₀ ^ 2 + evalQ certificate.form ![x₁, x₂, x₃] := by
  simp only [evalQ, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [TernaryEscalatorCertificate.quaternaryForm,
    TernaryEscalatorCertificate.form]
  ring

theorem ternaryEscalatorFormZero_not_represents :
    ¬ Represents (ternaryEscalatorForm 0) 7 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  have heq : a ^ 2 + b ^ 2 + c ^ 2 = 7 := by
    simp [ternaryEscalatorForm, evalQ, Fin.sum_univ_three] at hx
    dsimp [a, b, c]
    nlinarith
  have ha_lower : -2 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have ha_upper : a ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_lower : -2 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_upper : b ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_lower : -2 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_upper : c ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at heq

theorem ternaryEscalatorFormOne_not_represents :
    ¬ Represents (ternaryEscalatorForm 1) 14 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  have heq : a ^ 2 + b ^ 2 + 2 * c ^ 2 = 14 := by
    simp [ternaryEscalatorForm, evalQ, Fin.sum_univ_three] at hx
    dsimp [a, b, c]
    nlinarith
  have ha_lower : -3 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have ha_upper : a ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_lower : -3 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_upper : b ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_lower : -3 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_upper : c ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at heq

theorem ternaryEscalatorFormTwo_not_represents :
    ¬ Represents (ternaryEscalatorForm 2) 6 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  have heq : a ^ 2 + b ^ 2 + 3 * c ^ 2 = 6 := by
    simp [ternaryEscalatorForm, evalQ, Fin.sum_univ_three] at hx
    dsimp [a, b, c]
    nlinarith
  have ha_lower : -2 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have ha_upper : a ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_lower : -2 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_upper : b ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_lower : -2 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_upper : c ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at heq

theorem ternaryEscalatorFormThree_not_represents :
    ¬ Represents (ternaryEscalatorForm 3) 7 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  have heq : a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 = 7 := by
    simp [ternaryEscalatorForm, evalQ, Fin.sum_univ_three] at hx
    dsimp [a, b, c]
    nlinarith
  have ha_lower : -2 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have ha_upper : a ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_lower : -2 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_upper : b ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_lower : -2 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_upper : c ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at heq

theorem ternaryEscalatorFormFour_not_represents :
    ¬ Represents (ternaryEscalatorForm 4) 10 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  have heq : a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = 10 := by
    simp [ternaryEscalatorForm, evalQ, Fin.sum_univ_three] at hx
    dsimp [a, b, c]
    nlinarith
  have ha_lower : -3 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have ha_upper : a ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_lower : -3 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_upper : b ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_lower : -3 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_upper : c ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at heq

theorem ternaryEscalatorFormFive_not_represents :
    ¬ Represents (ternaryEscalatorForm 5) 7 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  have heq : a ^ 2 + 2 * b ^ 2 + 2 * b * c + 4 * c ^ 2 = 7 := by
    simp [ternaryEscalatorForm, evalQ, Fin.sum_univ_three] at hx
    dsimp [a, b, c]
    nlinarith
  have hdecomp : a ^ 2 + 2 * b ^ 2 + 2 * b * c + 4 * c ^ 2 =
      a ^ 2 + b ^ 2 + (b + c) ^ 2 + 3 * c ^ 2 := by ring
  have ha_lower : -2 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c]
  have ha_upper : a ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c]
  have hb_lower : -2 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c]
  have hb_upper : b ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c]
  have hc_lower : -2 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c]
  have hc_upper : c ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at heq

theorem ternaryEscalatorFormSix_not_represents :
    ¬ Represents (ternaryEscalatorForm 6) 14 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  have heq : a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2 = 14 := by
    simp [ternaryEscalatorForm, evalQ, Fin.sum_univ_three] at hx
    dsimp [a, b, c]
    nlinarith
  have ha_lower : -3 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have ha_upper : a ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_lower : -3 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_upper : b ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_lower : -3 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_upper : c ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at heq

theorem ternaryEscalatorFormSeven_not_represents :
    ¬ Represents (ternaryEscalatorForm 7) 7 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  have heq : a ^ 2 + 2 * b ^ 2 + 2 * b * c + 5 * c ^ 2 = 7 := by
    simp [ternaryEscalatorForm, evalQ, Fin.sum_univ_three] at hx
    dsimp [a, b, c]
    nlinarith
  have hdecomp : a ^ 2 + 2 * b ^ 2 + 2 * b * c + 5 * c ^ 2 =
      a ^ 2 + b ^ 2 + (b + c) ^ 2 + 4 * c ^ 2 := by ring
  have ha_lower : -2 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c]
  have ha_upper : a ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c]
  have hb_lower : -2 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c]
  have hb_upper : b ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c]
  have hc_lower : -2 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c]
  have hc_upper : c ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at heq

theorem ternaryEscalatorFormEight_not_represents :
    ¬ Represents (ternaryEscalatorForm 8) 10 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  have heq : a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 = 10 := by
    simp [ternaryEscalatorForm, evalQ, Fin.sum_univ_three] at hx
    dsimp [a, b, c]
    nlinarith
  have ha_lower : -3 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have ha_upper : a ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_lower : -3 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb_upper : b ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_lower : -3 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc_upper : c ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at heq

theorem ternaryEscalatorTruant_pos (index : Fin 9) :
    0 < ternaryEscalatorTruant index := by
  fin_cases index <;> norm_num [ternaryEscalatorTruant]

theorem ternaryEscalatorForm_not_represents_truant (index : Fin 9) :
    ¬ Represents (ternaryEscalatorForm index) (ternaryEscalatorTruant index : ℤ) := by
  fin_cases index
  · exact ternaryEscalatorFormZero_not_represents
  · exact ternaryEscalatorFormOne_not_represents
  · exact ternaryEscalatorFormTwo_not_represents
  · exact ternaryEscalatorFormThree_not_represents
  · exact ternaryEscalatorFormFour_not_represents
  · exact ternaryEscalatorFormFive_not_represents
  · exact ternaryEscalatorFormSix_not_represents
  · exact ternaryEscalatorFormSeven_not_represents
  · exact ternaryEscalatorFormEight_not_represents

def TernaryEscalatorHasExactTruant (index : Fin 9) : Prop :=
  ∃ hU : ¬ IsUniversal (ternaryEscalatorForm index),
    truant (ternaryEscalatorForm index) hU = ternaryEscalatorTruant index

theorem ternaryEscalator_hasExactTruant_of_initial_representations
    (index : Fin 9) (codes : List ℕ)
    (hvalid : TernaryEscalatorHasInitialRepresentations index codes) :
    TernaryEscalatorHasExactTruant index := by
  classical
  have hnot := ternaryEscalatorForm_not_represents_truant index
  have hU : ¬ IsUniversal (ternaryEscalatorForm index) := by
    intro hU
    exact hnot (hU (ternaryEscalatorTruant index) (ternaryEscalatorTruant_pos index))
  refine ⟨hU, Nat.le_antisymm ?_ ?_⟩
  · exact Nat.find_min' (exists_missing_of_not_universal hU)
      ⟨ternaryEscalatorTruant_pos index, hnot⟩
  · by_contra hle
    have hlt : truant (ternaryEscalatorForm index) hU < ternaryEscalatorTruant index :=
      Nat.lt_of_not_ge hle
    exact truant_not_represents hU
      (ternaryEscalator_represents_of_lt_truant index hvalid (truant_pos hU) hlt)

theorem ternaryEscalator_hasExactTruant (index : Fin 9) :
    TernaryEscalatorHasExactTruant index := by
  fin_cases index
  · exact ternaryEscalator_hasExactTruant_of_initial_representations 0
      [170, 163, 114, 169, 162, 113] (by decide)
  · exact ternaryEscalator_hasExactTruant_of_initial_representations 1
      [170, 163, 121, 169, 162, 120, 113, 155, 168, 161, 119, 112, 154] (by decide)
  · exact ternaryEscalator_hasExactTruant_of_initial_representations 2
      [170, 163, 122, 169, 162] (by decide)
  · exact ternaryEscalator_hasExactTruant_of_initial_representations 3
      [170, 164, 163, 169, 114, 162] (by decide)
  · exact ternaryEscalator_hasExactTruant_of_initial_representations 4
      [170, 164, 163, 169, 115, 162, 120, 157, 168] (by decide)
  · exact ternaryEscalator_hasExactTruant_of_initial_representations 5
      [170, 164, 163, 169, 212, 162] (by decide)
  · exact ternaryEscalator_hasExactTruant_of_initial_representations 6
      [170, 164, 163, 169, 121, 162, 114, 120, 168, 113, 161, 155, 119] (by decide)
  · exact ternaryEscalator_hasExactTruant_of_initial_representations 7
      [170, 164, 163, 169, 213, 162] (by decide)
  · exact ternaryEscalator_hasExactTruant_of_initial_representations 8
      [170, 164, 163, 169, 122, 162, 115, 114, 168] (by decide)

theorem RankFourParentCertificate.parent_hasExactTruant
    (certificate : RankFourParentCertificate) :
    TernaryEscalatorHasExactTruant certificate.parentIndex :=
  ternaryEscalator_hasExactTruant certificate.parentIndex

def RankFourParentCertificate.parentSublattice
    (certificate : RankFourParentCertificate) : IntegralSublattice 4 :=
  LinearMap.range certificate.basis.mulVecLin

theorem representsIn_parentSublattice_iff
    (Q : Matrix (Fin 4) (Fin 4) ℤ) (certificate : RankFourParentCertificate) {m : ℤ} :
    RepresentsIn Q certificate.parentSublattice m ↔ Represents (gram Q certificate.basis) m := by
  constructor
  · rintro ⟨x, ⟨coefficients, rfl⟩, hx⟩
    exact ⟨coefficients, (evalQ_gram Q certificate.basis coefficients).trans hx⟩
  · rintro ⟨coefficients, hx⟩
    refine ⟨certificate.basis *ᵥ coefficients, ⟨coefficients, rfl⟩, ?_⟩
    exact (evalQ_gram Q certificate.basis coefficients).symm.trans hx

theorem RankFourParentCertificate.basisWithTruant_mulVec
    (certificate : RankFourParentCertificate) (coefficients : Fin 4 → ℤ) :
    certificate.basisWithTruant *ᵥ coefficients =
      certificate.basis *ᵥ ![coefficients 0, coefficients 1, coefficients 2] +
        coefficients 3 • certificate.truantVector := by
  ext i
  simp [RankFourParentCertificate.basisWithTruant, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Fin.sum_univ_three]
  ring

theorem RankFourParentCertificate.generatedSublattice_eq_top
    {node : TernaryEscalatorCertificate} {certificate : RankFourParentCertificate}
    (hvalid : certificate.IsValid node) :
    certificate.parentSublattice ⊔ Submodule.span ℤ {certificate.truantVector} = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨coefficients, hcoefficients⟩ := certificate.basisWithTruant_surjective hvalid x
  rw [certificate.basisWithTruant_mulVec] at hcoefficients
  rw [← hcoefficients]
  apply Submodule.add_mem
  · exact (show certificate.parentSublattice ≤
        certificate.parentSublattice ⊔ Submodule.span ℤ {certificate.truantVector} from
      le_sup_left) ⟨![coefficients 0, coefficients 1, coefficients 2], rfl⟩
  · exact (show Submodule.span ℤ {certificate.truantVector} ≤
        certificate.parentSublattice ⊔ Submodule.span ℤ {certificate.truantVector} from
      le_sup_right) (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_singleton certificate.truantVector)))

theorem RankFourParentCertificate.has_escalationEdge
    {node : TernaryEscalatorCertificate} {certificate : RankFourParentCertificate}
    (hvalid : certificate.IsValid node) :
    ∃ hparent : ¬ IsUniversalIn node.quaternaryForm certificate.parentSublattice,
      truantIn node.quaternaryForm certificate.parentSublattice hparent =
          ternaryEscalatorTruant certificate.parentIndex ∧
        Nonempty (EscalationEdge node.quaternaryForm certificate.parentSublattice
          (certificate.parentSublattice ⊔
            Submodule.span ℤ {certificate.truantVector})) := by
  classical
  obtain ⟨hparentForm, hparentTruant⟩ := certificate.parent_hasExactTruant
  have hrep_iff {m : ℤ} :
      RepresentsIn node.quaternaryForm certificate.parentSublattice m ↔
        Represents (ternaryEscalatorForm certificate.parentIndex) m := by
    rw [representsIn_parentSublattice_iff, hvalid.1]
  have hparent : ¬ IsUniversalIn node.quaternaryForm certificate.parentSublattice := by
    intro hU
    apply hparentForm
    intro m hm
    exact hrep_iff.mp (hU m hm)
  have hnot : ¬ RepresentsIn node.quaternaryForm certificate.parentSublattice
      (ternaryEscalatorTruant certificate.parentIndex : ℤ) := by
    rw [hrep_iff]
    rw [← hparentTruant]
    exact truant_not_represents hparentForm
  have htruant : truantIn node.quaternaryForm certificate.parentSublattice hparent =
      ternaryEscalatorTruant certificate.parentIndex := by
    apply Nat.le_antisymm
    · exact Nat.find_min' (exists_missingIn_of_not_universal hparent)
        ⟨ternaryEscalatorTruant_pos certificate.parentIndex, hnot⟩
    · by_contra hle
      have hlt : truantIn node.quaternaryForm certificate.parentSublattice hparent <
          ternaryEscalatorTruant certificate.parentIndex := Nat.lt_of_not_ge hle
      have hlt' : truantIn node.quaternaryForm certificate.parentSublattice hparent <
          truant (ternaryEscalatorForm certificate.parentIndex) hparentForm := by
        simpa [hparentTruant] using hlt
      have hrep := represents_of_lt_truant hparentForm (truantIn_pos hparent) hlt'
      exact truantIn_not_represents hparent (hrep_iff.mpr hrep)
  refine ⟨hparent, htruant, ⟨{
    parent_nonuniversal := hparent
    vector := certificate.truantVector
    norm_vector := ?_
    child_eq := rfl
  }⟩⟩
  rw [htruant]
  exact hvalid.2.1

theorem RankFourParentCertificate.has_escalationEdge_top
    {node : TernaryEscalatorCertificate} {certificate : RankFourParentCertificate}
    (hvalid : certificate.IsValid node) :
    ∃ hparent : ¬ IsUniversalIn node.quaternaryForm certificate.parentSublattice,
      truantIn node.quaternaryForm certificate.parentSublattice hparent =
          ternaryEscalatorTruant certificate.parentIndex ∧
        Nonempty (EscalationEdge node.quaternaryForm certificate.parentSublattice ⊤) := by
  obtain ⟨hparent, htruant, ⟨edge⟩⟩ := certificate.has_escalationEdge hvalid
  refine ⟨hparent, htruant, ⟨{
    parent_nonuniversal := hparent
    vector := certificate.truantVector
    norm_vector := ?_
    child_eq := (certificate.generatedSublattice_eq_top hvalid).symm
  }⟩⟩
  rw [htruant]
  exact hvalid.2.1

theorem EmbeddedNode.universal_ambient_of_unique_exception {n r : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (node : EmbeddedNode Q r) (exception : ℕ)
    (hother : ∀ m : ℕ, 0 < m → m ≠ exception → Represents node.form (m : ℤ))
    (hexception : Represents Q (exception : ℤ)) : IsUniversal Q := by
  intro m hm
  by_cases h : m = exception
  · simpa [h] using hexception
  · exact node.represents_ambient (hother m hm h)

def exceptionalFormOne : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 2, 0, 1; 0, 0, 3, 0; 0, 1, 0, 4]

def exceptionalFormTwo : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 2, 1, 0; 0, 1, 4, 1; 0, 0, 1, 5]

def exceptionalFormThree : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 2, 1, 0; 0, 1, 5, 1; 0, 0, 1, 5]

def exceptionalFormFour : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 5, 0; 0, 0, 0, 5]

def exceptionalFormFive : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 2, 0, 1; 0, 0, 5, 2; 0, 1, 2, 8]

def exceptionalFormSix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 2, 0, 1; 0, 0, 5, 1; 0, 1, 1, 9]

theorem exceptionalFormOne_not_represents : ¬ Represents exceptionalFormOne 10 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have heq : a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 + 2 * b * d + 4 * d ^ 2 = 10 := by
    simp [exceptionalFormOne, evalQ, Fin.sum_univ_four] at hx
    dsimp [a, b, c, d]
    nlinarith
  have hdecomp :
      a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 + 2 * b * d + 4 * d ^ 2 =
        a ^ 2 + b ^ 2 + (b + d) ^ 2 + 3 * c ^ 2 + 3 * d ^ 2 := by ring
  have ha_lower : -3 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg d]
  have ha_upper : a ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg d]
  have hb_lower : -3 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg d]
  have hb_upper : b ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg d]
  have hc_lower : -2 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg d]
  have hc_upper : c ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg d]
  have hd_lower : -2 ≤ d := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg d]
  have hd_upper : d ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg d]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> norm_num at heq

theorem exceptionalFormTwo_not_represents : ¬ Represents exceptionalFormTwo 10 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have heq : a ^ 2 + 2 * b ^ 2 + 2 * b * c + 4 * c ^ 2 + 2 * c * d + 5 * d ^ 2 = 10 := by
    simp [exceptionalFormTwo, evalQ, Fin.sum_univ_four] at hx
    dsimp [a, b, c, d]
    nlinarith
  have hdecomp :
      a ^ 2 + 2 * b ^ 2 + 2 * b * c + 4 * c ^ 2 + 2 * c * d + 5 * d ^ 2 =
        a ^ 2 + b ^ 2 + (b + c) ^ 2 + 2 * c ^ 2 + (c + d) ^ 2 + 4 * d ^ 2 := by ring
  have ha_lower : -3 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have ha_upper : a ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hb_lower : -3 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hb_upper : b ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hc_lower : -2 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hc_upper : c ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hd_lower : -1 ≤ d := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hd_upper : d ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> norm_num at heq

theorem exceptionalFormThree_not_represents : ¬ Represents exceptionalFormThree 15 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have heq : a ^ 2 + 2 * b ^ 2 + 2 * b * c + 5 * c ^ 2 + 2 * c * d + 5 * d ^ 2 = 15 := by
    simp [exceptionalFormThree, evalQ, Fin.sum_univ_four] at hx
    dsimp [a, b, c, d]
    nlinarith
  have hdecomp :
      a ^ 2 + 2 * b ^ 2 + 2 * b * c + 5 * c ^ 2 + 2 * c * d + 5 * d ^ 2 =
        a ^ 2 + b ^ 2 + (b + c) ^ 2 + 3 * c ^ 2 + (c + d) ^ 2 + 4 * d ^ 2 := by ring
  have ha_lower : -3 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have ha_upper : a ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hb_lower : -3 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hb_upper : b ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hc_lower : -2 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hc_upper : c ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hd_lower : -1 ≤ d := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hd_upper : d ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + c), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> norm_num at heq

theorem exceptionalFormFour_not_represents : ¬ Represents exceptionalFormFour 15 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have heq : a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + 5 * d ^ 2 = 15 := by
    simp [exceptionalFormFour, evalQ, Fin.sum_univ_four] at hx
    dsimp [a, b, c, d]
    nlinarith
  have ha_lower : -3 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have ha_upper : a ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hb_lower : -2 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hb_upper : b ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hc_lower : -1 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hc_upper : c ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hd_lower : -1 ≤ d := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hd_upper : d ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> norm_num at heq

theorem exceptionalFormFive_not_represents : ¬ Represents exceptionalFormFive 15 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have heq : a ^ 2 + 2 * b ^ 2 + 2 * b * d + 5 * c ^ 2 + 4 * c * d + 8 * d ^ 2 = 15 := by
    simp [exceptionalFormFive, evalQ, Fin.sum_univ_four] at hx
    dsimp [a, b, c, d]
    nlinarith
  have hdecomp :
      a ^ 2 + 2 * b ^ 2 + 2 * b * d + 5 * c ^ 2 + 4 * c * d + 8 * d ^ 2 =
        a ^ 2 + b ^ 2 + (b + d) ^ 2 + 4 * c ^ 2 + (c + 2 * d) ^ 2 + 3 * d ^ 2 := by ring
  have ha_lower : -3 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + 2 * d), sq_nonneg d]
  have ha_upper : a ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + 2 * d), sq_nonneg d]
  have hb_lower : -3 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + 2 * d), sq_nonneg d]
  have hb_upper : b ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + 2 * d), sq_nonneg d]
  have hc_lower : -1 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + 2 * d), sq_nonneg d]
  have hc_upper : c ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + 2 * d), sq_nonneg d]
  have hd_lower : -2 ≤ d := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + 2 * d), sq_nonneg d]
  have hd_upper : d ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + 2 * d), sq_nonneg d]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> norm_num at heq

theorem exceptionalFormSix_not_represents : ¬ Represents exceptionalFormSix 15 := by
  rintro ⟨x, hx⟩
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have heq : a ^ 2 + 2 * b ^ 2 + 2 * b * d + 5 * c ^ 2 + 2 * c * d + 9 * d ^ 2 = 15 := by
    simp [exceptionalFormSix, evalQ, Fin.sum_univ_four] at hx
    dsimp [a, b, c, d]
    nlinarith
  have hdecomp :
      a ^ 2 + 2 * b ^ 2 + 2 * b * d + 5 * c ^ 2 + 2 * c * d + 9 * d ^ 2 =
        a ^ 2 + b ^ 2 + (b + d) ^ 2 + 4 * c ^ 2 + (c + d) ^ 2 + 7 * d ^ 2 := by ring
  have ha_lower : -3 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have ha_upper : a ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hb_lower : -3 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hb_upper : b ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hc_lower : -1 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hc_upper : c ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hd_lower : -1 ≤ d := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  have hd_upper : d ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (b + d), sq_nonneg c, sq_nonneg (c + d), sq_nonneg d]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> norm_num at heq

theorem truant_eq_exception_of_initial_representations
    (certificate : ExceptionalQuaternaryCertificate) (codes : List ℕ)
    (hvalid : certificate.HasInitialRepresentations codes)
    (hexception_pos : 0 < certificate.exception)
    (hU : ¬ IsUniversal certificate.form)
    (hnot : ¬ Represents certificate.form (certificate.exception : ℤ)) :
    truant certificate.form hU = certificate.exception := by
  classical
  apply Nat.le_antisymm
  · exact Nat.find_min' (exists_missing_of_not_universal hU) ⟨hexception_pos, hnot⟩
  · by_contra hle
    have hlt : truant certificate.form hU < certificate.exception := Nat.lt_of_not_ge hle
    exact truant_not_represents hU
      (certificate.represents_of_lt_exception hvalid (truant_pos hU) hlt)

theorem exceptionalFormOne_not_universal : ¬ IsUniversal exceptionalFormOne := by
  intro hU
  exact exceptionalFormOne_not_represents (hU 10 (by norm_num))

theorem exceptionalFormTwo_not_universal : ¬ IsUniversal exceptionalFormTwo := by
  intro hU
  exact exceptionalFormTwo_not_represents (hU 10 (by norm_num))

theorem exceptionalFormThree_not_universal : ¬ IsUniversal exceptionalFormThree := by
  intro hU
  exact exceptionalFormThree_not_represents (hU 15 (by norm_num))

theorem exceptionalFormFour_not_universal : ¬ IsUniversal exceptionalFormFour := by
  intro hU
  exact exceptionalFormFour_not_represents (hU 15 (by norm_num))

theorem exceptionalFormFive_not_universal : ¬ IsUniversal exceptionalFormFive := by
  intro hU
  exact exceptionalFormFive_not_represents (hU 15 (by norm_num))

theorem exceptionalFormSix_not_universal : ¬ IsUniversal exceptionalFormSix := by
  intro hU
  exact exceptionalFormSix_not_represents (hU 15 (by norm_num))

theorem exceptionalFormOne_truant :
    truant exceptionalFormOne exceptionalFormOne_not_universal = 10 := by
  apply truant_eq_exception_of_initial_representations
      (certificate := ⟨exceptionalFormOne, 10⟩)
      (codes := [1199, 1193, 1192, 1198, 1535, 1191, 1149, 1534, 1197])
  · decide
  · norm_num
  · exact exceptionalFormOne_not_represents

theorem exceptionalFormTwo_truant :
    truant exceptionalFormTwo exceptionalFormTwo_not_universal = 10 := by
  apply truant_eq_exception_of_initial_representations
      (certificate := ⟨exceptionalFormTwo, 10⟩)
      (codes := [1199, 1193, 1192, 1198, 1241, 1191, 850, 1240, 1197])
  · decide
  · norm_num
  · exact exceptionalFormTwo_not_represents

theorem exceptionalFormThree_truant :
    truant exceptionalFormThree exceptionalFormThree_not_universal = 15 := by
  apply truant_eq_exception_of_initial_representations
      (certificate := ⟨exceptionalFormThree, 15⟩)
      (codes := [1199, 1193, 1192, 1198, 1242, 1191, 850, 849, 1197, 1234, 1190, 1184,
        1233, 1239])
  · decide
  · norm_num
  · exact exceptionalFormThree_not_represents

theorem exceptionalFormFour_truant :
    truant exceptionalFormFour exceptionalFormFour_not_universal = 15 := by
  apply truant_eq_exception_of_initial_representations
      (certificate := ⟨exceptionalFormFour, 15⟩)
      (codes := [1199, 1193, 1192, 1198, 1151, 1191, 1144, 1143, 1197, 808, 1190, 1184,
        800, 1148])
  · decide
  · norm_num
  · exact exceptionalFormFour_not_represents

theorem exceptionalFormFive_truant :
    truant exceptionalFormFive exceptionalFormFive_not_universal = 15 := by
  apply truant_eq_exception_of_initial_representations
      (certificate := ⟨exceptionalFormFive, 15⟩)
      (codes := [1199, 1193, 1192, 1198, 1151, 1191, 1144, 1143, 1197, 1486, 1190, 1184,
        1485, 1148])
  · decide
  · norm_num
  · exact exceptionalFormFive_not_represents

theorem exceptionalFormSix_truant :
    truant exceptionalFormSix exceptionalFormSix_not_universal = 15 := by
  apply truant_eq_exception_of_initial_representations
      (certificate := ⟨exceptionalFormSix, 15⟩)
      (codes := [1199, 1193, 1192, 1198, 1151, 1191, 1144, 1143, 1197, 1535, 1190, 1184,
        1534, 1148])
  · decide
  · norm_num
  · exact exceptionalFormSix_not_represents

theorem exceptionalQuaternaryCertificates_not_represents :
    exceptionalQuaternaryCertificates.Forall
      (fun certificate => ¬ Represents certificate.form certificate.exception) := by
  change List.Forall (fun certificate : ExceptionalQuaternaryCertificate =>
      ¬ Represents certificate.form certificate.exception)
    ([ ⟨exceptionalFormOne, 10⟩, ⟨exceptionalFormTwo, 10⟩,
      ⟨exceptionalFormThree, 15⟩, ⟨exceptionalFormFour, 15⟩,
      ⟨exceptionalFormFive, 15⟩, ⟨exceptionalFormSix, 15⟩ ] :
      List ExceptionalQuaternaryCertificate)
  exact ⟨exceptionalFormOne_not_represents, exceptionalFormTwo_not_represents,
    exceptionalFormThree_not_represents, exceptionalFormFour_not_represents,
    exceptionalFormFive_not_represents, exceptionalFormSix_not_represents⟩

def ExceptionalQuaternaryCertificate.HasExactTruant
    (certificate : ExceptionalQuaternaryCertificate) : Prop :=
  ∃ hU : ¬ IsUniversal certificate.form, truant certificate.form hU = certificate.exception

theorem exceptionalQuaternaryCertificates_exact_truants :
    exceptionalQuaternaryCertificates.Forall
      ExceptionalQuaternaryCertificate.HasExactTruant := by
  change List.Forall (fun certificate : ExceptionalQuaternaryCertificate =>
      ∃ hU : ¬ IsUniversal certificate.form, truant certificate.form hU = certificate.exception)
    ([ ⟨exceptionalFormOne, 10⟩, ⟨exceptionalFormTwo, 10⟩,
      ⟨exceptionalFormThree, 15⟩, ⟨exceptionalFormFour, 15⟩,
      ⟨exceptionalFormFive, 15⟩, ⟨exceptionalFormSix, 15⟩ ] :
      List ExceptionalQuaternaryCertificate)
  exact ⟨⟨exceptionalFormOne_not_universal, exceptionalFormOne_truant⟩,
    ⟨exceptionalFormTwo_not_universal, exceptionalFormTwo_truant⟩,
    ⟨exceptionalFormThree_not_universal, exceptionalFormThree_truant⟩,
    ⟨exceptionalFormFour_not_universal, exceptionalFormFour_truant⟩,
    ⟨exceptionalFormFive_not_universal, exceptionalFormFive_truant⟩,
    ⟨exceptionalFormSix_not_universal, exceptionalFormSix_truant⟩⟩

theorem exceptionalQuaternaryCertificates_critical :
    exceptionalQuaternaryCertificates.Forall
      (fun certificate => (certificate.exception : ℤ) ∈ criticalValues) := by
  norm_num [exceptionalQuaternaryCertificates, criticalValues]

def ExceptionalQuaternaryCertificate.RepresentsEveryOtherPositive
    (certificate : ExceptionalQuaternaryCertificate) : Prop :=
  ∀ m : ℕ, 0 < m → m ≠ certificate.exception → Represents certificate.form (m : ℤ)

theorem exceptionalTernaryCertificate_has_matching_quaternary
    {certificate : TernaryEscalatorCertificate}
    (hcertificate : certificate ∈ exceptionalTernaryCertificates) :
    ∃ exceptional ∈ exceptionalQuaternaryCertificates,
      certificate.quaternaryForm = exceptional.form ∧
        (exceptional.exception : ℤ) ∈ criticalValues := by
  simp only [exceptionalTernaryCertificates, List.mem_cons, List.not_mem_nil, or_false]
    at hcertificate
  rcases hcertificate with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact ⟨⟨exceptionalFormOne, 10⟩, by decide,
        by decide, by norm_num [criticalValues]⟩
    | exact ⟨⟨exceptionalFormTwo, 10⟩, by decide,
        by decide, by norm_num [criticalValues]⟩
    | exact ⟨⟨exceptionalFormThree, 15⟩, by decide,
        by decide, by norm_num [criticalValues]⟩
    | exact ⟨⟨exceptionalFormFour, 15⟩, by decide,
        by decide, by norm_num [criticalValues]⟩
    | exact ⟨⟨exceptionalFormFive, 15⟩, by decide,
        by decide, by norm_num [criticalValues]⟩
    | exact ⟨⟨exceptionalFormSix, 15⟩, by decide,
        by decide, by norm_num [criticalValues]⟩

end Submission.Escalator
