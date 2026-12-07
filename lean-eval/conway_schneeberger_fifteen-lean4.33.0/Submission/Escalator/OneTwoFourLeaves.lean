import Submission.Escalator.ThreeSquaresLeaves

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open Submission.Helpers
open GeometryOfNumbers

def oneTwoFourTernaryForm : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 2, 0; 0, 0, 4]

theorem evalQ_oneTwoFourTernaryForm (x : Fin 3 → ℤ) :
    evalQ oneTwoFourTernaryForm x = x 0 ^ 2 + 2 * x 1 ^ 2 + 4 * x 2 ^ 2 := by
  simp [oneTwoFourTernaryForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

theorem odd_modEq_four_or_neg (a b : ℕ) (ha : Odd a) (hb : Odd b) :
    (a : ℤ) ≡ (b : ℤ) [ZMOD 4] ∨ (a : ℤ) ≡ -(b : ℤ) [ZMOD 4] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have haMod : a % 2 = 1 := Nat.odd_iff.mp ha
  have hbMod : b % 2 = 1 := Nat.odd_iff.mp hb
  omega

theorem even_triple_has_modEq_four_pair (a b c : ℕ)
    (ha : Even a) (hb : Even b) (hc : Even c) :
    (a : ℤ) ≡ (b : ℤ) [ZMOD 4] ∨ (a : ℤ) ≡ (c : ℤ) [ZMOD 4] ∨
      (b : ℤ) ≡ (c : ℤ) [ZMOD 4] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have haMod : a % 2 = 0 := Nat.even_iff.mp ha
  have hbMod : b % 2 = 0 := Nat.even_iff.mp hb
  have hcMod : c % 2 = 0 := Nat.even_iff.mp hc
  omega

theorem oneTwoFourTernaryForm_represents_of_modEq_pair
    {a b : ℤ} {c m : ℕ}
    (hsum : a ^ 2 + b ^ 2 + (c : ℤ) ^ 2 = 2 * m)
    (hab : a ≡ b [ZMOD 4]) (hc : Even c) :
    Represents oneTwoFourTernaryForm (m : ℤ) := by
  obtain ⟨z, hz⟩ := hab.dvd
  obtain ⟨y, rfl⟩ := hc
  refine ⟨![a + 2 * z, y, z], ?_⟩
  rw [evalQ_oneTwoFourTernaryForm]
  simp
  push_cast at hsum
  have hb : b = a + 4 * z := by omega
  rw [hb] at hsum
  ring_nf at hsum ⊢
  nlinarith

theorem oneTwoFourTernaryForm_represents_of_not_exception (m : ℕ)
    (hnot : ¬ is_three_square_exception (2 * m)) :
    Represents oneTwoFourTernaryForm (m : ℤ) := by
  obtain ⟨a, b, c, habc⟩ := sum_three_squares_of_not_exception (2 * m) hnot
  have habcZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 2 * m := by
    exact_mod_cast habc
  rcases a.even_or_odd with ha | ha <;>
    rcases b.even_or_odd with hb | hb <;>
      rcases c.even_or_odd with hc | hc
  · rcases even_triple_has_modEq_four_pair a b c ha hb hc with hab | hac | hbc
    · exact oneTwoFourTernaryForm_represents_of_modEq_pair habcZ hab hc
    · exact oneTwoFourTernaryForm_represents_of_modEq_pair (by nlinarith [habcZ]) hac hb
    · exact oneTwoFourTernaryForm_represents_of_modEq_pair (by nlinarith [habcZ]) hbc ha
  · have haSq : a ^ 2 % 2 = 0 := by
      simp [pow_two, Nat.mul_mod, Nat.even_iff.mp ha]
    have hbSq : b ^ 2 % 2 = 0 := by
      simp [pow_two, Nat.mul_mod, Nat.even_iff.mp hb]
    have hcSq : c ^ 2 % 2 = 1 := by
      simp [pow_two, Nat.mul_mod, Nat.odd_iff.mp hc]
    have hmod := congrArg (fun n : ℕ => n % 2) habc
    norm_num [Nat.add_mod, haSq, hbSq, hcSq] at hmod
  · have haSq : a ^ 2 % 2 = 0 := by
      simp [pow_two, Nat.mul_mod, Nat.even_iff.mp ha]
    have hbSq : b ^ 2 % 2 = 1 := by
      simp [pow_two, Nat.mul_mod, Nat.odd_iff.mp hb]
    have hcSq : c ^ 2 % 2 = 0 := by
      simp [pow_two, Nat.mul_mod, Nat.even_iff.mp hc]
    have hmod := congrArg (fun n : ℕ => n % 2) habc
    norm_num [Nat.add_mod, haSq, hbSq, hcSq] at hmod
  · rcases odd_modEq_four_or_neg b c hb hc with hbc | hbc
    · exact oneTwoFourTernaryForm_represents_of_modEq_pair (by nlinarith [habcZ]) hbc ha
    · exact oneTwoFourTernaryForm_represents_of_modEq_pair (by nlinarith [habcZ]) hbc ha
  · have haSq : a ^ 2 % 2 = 1 := by
      simp [pow_two, Nat.mul_mod, Nat.odd_iff.mp ha]
    have hbSq : b ^ 2 % 2 = 0 := by
      simp [pow_two, Nat.mul_mod, Nat.even_iff.mp hb]
    have hcSq : c ^ 2 % 2 = 0 := by
      simp [pow_two, Nat.mul_mod, Nat.even_iff.mp hc]
    have hmod := congrArg (fun n : ℕ => n % 2) habc
    norm_num [Nat.add_mod, haSq, hbSq, hcSq] at hmod
  · rcases odd_modEq_four_or_neg a c ha hc with hac | hac
    · exact oneTwoFourTernaryForm_represents_of_modEq_pair (by nlinarith [habcZ]) hac hb
    · exact oneTwoFourTernaryForm_represents_of_modEq_pair (by nlinarith [habcZ]) hac hb
  · rcases odd_modEq_four_or_neg a b ha hb with hab | hab
    · exact oneTwoFourTernaryForm_represents_of_modEq_pair habcZ hab hc
    · exact oneTwoFourTernaryForm_represents_of_modEq_pair (by nlinarith [habcZ]) hab hc
  · have haSq : a ^ 2 % 2 = 1 := by
      simp [pow_two, Nat.mul_mod, Nat.odd_iff.mp ha]
    have hbSq : b ^ 2 % 2 = 1 := by
      simp [pow_two, Nat.mul_mod, Nat.odd_iff.mp hb]
    have hcSq : c ^ 2 % 2 = 1 := by
      simp [pow_two, Nat.mul_mod, Nat.odd_iff.mp hc]
    have hmod := congrArg (fun n : ℕ => n % 2) habc
    norm_num [Nat.add_mod, haSq, hbSq, hcSq] at hmod

def oneTwoFourDForm (d : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 4, 0; 0, 0, 0, d]

theorem evalQ_oneTwoFourDForm (d : ℕ) (x : Fin 4 → ℤ) :
    evalQ (oneTwoFourDForm d) x =
      x 0 ^ 2 + 2 * x 1 ^ 2 + 4 * x 2 ^ 2 + d * x 3 ^ 2 := by
  simp [oneTwoFourDForm, evalQ, Fin.sum_univ_four, pow_two]
  ring

theorem represents_oneTwoFourDForm_of_subtract (d s m : ℕ)
    (hds : d * s ^ 2 < m)
    (hrep : Represents oneTwoFourTernaryForm (m - d * s ^ 2 : ℕ)) :
    Represents (oneTwoFourDForm d) (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  refine ⟨![x 0, x 1, x 2, s], ?_⟩
  rw [evalQ_oneTwoFourDForm]
  simp
  rw [← evalQ_oneTwoFourTernaryForm, hx]
  exact_mod_cast Nat.sub_add_cancel hds.le

theorem oneTwoFourDForm_universal_of_descent (d s : ℕ)
    (hsmall : ∀ m : ℕ, 0 < m → m ≤ d * s ^ 2 → m % 16 = 14 →
      Represents (oneTwoFourDForm d) (m : ℤ))
    (havoid : ∀ m : ℕ, m % 16 = 14 → d * s ^ 2 < m →
      let doubledRemainder := 2 * (m - d * s ^ 2)
      doubledRemainder % 32 ≠ 0 ∧ doubledRemainder % 32 ≠ 7 ∧
        doubledRemainder % 32 ≠ 15 ∧ doubledRemainder % 32 ≠ 16 ∧
        doubledRemainder % 32 ≠ 23 ∧ doubledRemainder % 32 ≠ 28 ∧
        doubledRemainder % 32 ≠ 31) :
    IsUniversal (oneTwoFourDForm d) := by
  by_contra hU
  have hsquarefree := truant_squarefree hU
  have hnotTernary :
      ¬ Represents oneTwoFourTernaryForm (truant (oneTwoFourDForm d) hU : ℤ) := by
    intro hrep
    apply truant_not_represents hU
    obtain ⟨x, hx⟩ := hrep
    refine ⟨![x 0, x 1, x 2, 0], ?_⟩
    rw [evalQ_oneTwoFourDForm]
    simp
    rwa [← evalQ_oneTwoFourTernaryForm]
  have hexception : is_three_square_exception (2 * truant (oneTwoFourDForm d) hU) := by
    by_contra hnot
    exact hnotTernary (oneTwoFourTernaryForm_represents_of_not_exception _ hnot)
  have hmod : truant (oneTwoFourDForm d) hU % 16 = 14 :=
    squarefree_two_mul_three_square_exception_mod_sixteen hsquarefree hexception
  by_cases hle : truant (oneTwoFourDForm d) hU ≤ d * s ^ 2
  · exact truant_not_represents hU (hsmall _ (truant_pos hU) hle hmod)
  · have hlt : d * s ^ 2 < truant (oneTwoFourDForm d) hU := Nat.lt_of_not_ge hle
    have hremainders := havoid _ hmod hlt
    have hnotException :
        ¬ is_three_square_exception (2 * (truant (oneTwoFourDForm d) hU - d * s ^ 2)) :=
      not_three_square_exception_of_mod_thirtytwo hremainders.1 hremainders.2.1
        hremainders.2.2.1 hremainders.2.2.2.1 hremainders.2.2.2.2.1
        hremainders.2.2.2.2.2.1 hremainders.2.2.2.2.2.2
    apply truant_not_represents hU
    exact represents_oneTwoFourDForm_of_subtract d s _ hlt
      (oneTwoFourTernaryForm_represents_of_not_exception _ hnotException)

theorem oneTwoFourDForm_universal_range (d : ℕ) (hlower : 4 ≤ d) (hupper : d ≤ 14) :
    IsUniversal (oneTwoFourDForm d) := by
  interval_cases d
  · apply oneTwoFourDForm_universal_of_descent 4 1 <;> intro m hm hbound hmod
    · omega
    · dsimp
      omega
  · apply oneTwoFourDForm_universal_of_descent 5 1 <;> intro m hm hbound hmod
    · omega
    · dsimp
      omega
  · apply oneTwoFourDForm_universal_of_descent 6 2
    · intro m hm hbound hmod
      have hm14 : m = 14 := by omega
      subst m
      exact ⟨![2, 0, 1, 1], by simp [evalQ_oneTwoFourDForm]⟩
    · intro m hm hbound
      dsimp
      omega
  · apply oneTwoFourDForm_universal_of_descent 7 1 <;> intro m hm hbound hmod
    · omega
    · dsimp
      omega
  · apply oneTwoFourDForm_universal_of_descent 8 1 <;> intro m hm hbound hmod
    · omega
    · dsimp
      omega
  · apply oneTwoFourDForm_universal_of_descent 9 1 <;> intro m hm hbound hmod
    · omega
    · dsimp
      omega
  · apply oneTwoFourDForm_universal_of_descent 10 1 <;> intro m hm hbound hmod
    · omega
    · dsimp
      omega
  · apply oneTwoFourDForm_universal_of_descent 11 1 <;> intro m hm hbound hmod
    · omega
    · dsimp
      omega
  · apply oneTwoFourDForm_universal_of_descent 12 1 <;> intro m hm hbound hmod
    · omega
    · dsimp
      omega
  · apply oneTwoFourDForm_universal_of_descent 13 1 <;> intro m hm hbound hmod
    · omega
    · dsimp
      omega
  · apply oneTwoFourDForm_universal_of_descent 14 2
    · intro m hm hbound hmod
      have hmCases : m = 14 ∨ m = 30 ∨ m = 46 := by omega
      rcases hmCases with rfl | rfl | rfl
      · exact ⟨![0, 0, 0, 1], by simp [evalQ_oneTwoFourDForm]⟩
      · exact ⟨![4, 0, 0, 1], by simp [evalQ_oneTwoFourDForm]⟩
      · exact ⟨![4, 0, 2, 1], by simp [evalQ_oneTwoFourDForm]⟩
    · intro m hm hbound
      dsimp
      omega

def oneTwoFourCertificate (d : ℕ) : TernaryEscalatorCertificate :=
  ⟨8 * d, 2, 4, d, 0, 0, 0⟩

def oneTwoFourCertificates : List TernaryEscalatorCertificate :=
  [oneTwoFourCertificate 4, oneTwoFourCertificate 5, oneTwoFourCertificate 6,
    oneTwoFourCertificate 7, oneTwoFourCertificate 8, oneTwoFourCertificate 9,
    oneTwoFourCertificate 10, oneTwoFourCertificate 11, oneTwoFourCertificate 12,
    oneTwoFourCertificate 13, oneTwoFourCertificate 14]

theorem oneTwoFourCertificate_form (d : ℕ) :
    (oneTwoFourCertificate d).quaternaryForm = oneTwoFourDForm d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oneTwoFourCertificate, TernaryEscalatorCertificate.quaternaryForm, oneTwoFourDForm]

theorem oneTwoFourCertificates_nonexceptional :
    oneTwoFourCertificates.Forall (· ∈ nonexceptionalTernaryCertificates) := by
  set_option maxRecDepth 10000 in
    decide

theorem oneTwoFourCertificates_universal :
    oneTwoFourCertificates.Forall (fun certificate => IsUniversal certificate.quaternaryForm) := by
  simp only [oneTwoFourCertificates, List.forall_cons]
  constructor
  · rw [oneTwoFourCertificate_form]
    exact oneTwoFourDForm_universal_range 4 (by omega) (by omega)
  constructor
  · rw [oneTwoFourCertificate_form]
    exact oneTwoFourDForm_universal_range 5 (by omega) (by omega)
  constructor
  · rw [oneTwoFourCertificate_form]
    exact oneTwoFourDForm_universal_range 6 (by omega) (by omega)
  constructor
  · rw [oneTwoFourCertificate_form]
    exact oneTwoFourDForm_universal_range 7 (by omega) (by omega)
  constructor
  · rw [oneTwoFourCertificate_form]
    exact oneTwoFourDForm_universal_range 8 (by omega) (by omega)
  constructor
  · rw [oneTwoFourCertificate_form]
    exact oneTwoFourDForm_universal_range 9 (by omega) (by omega)
  constructor
  · rw [oneTwoFourCertificate_form]
    exact oneTwoFourDForm_universal_range 10 (by omega) (by omega)
  constructor
  · rw [oneTwoFourCertificate_form]
    exact oneTwoFourDForm_universal_range 11 (by omega) (by omega)
  constructor
  · rw [oneTwoFourCertificate_form]
    exact oneTwoFourDForm_universal_range 12 (by omega) (by omega)
  constructor
  · rw [oneTwoFourCertificate_form]
    exact oneTwoFourDForm_universal_range 13 (by omega) (by omega)
  constructor
  · rw [oneTwoFourCertificate_form]
    exact oneTwoFourDForm_universal_range 14 (by omega) (by omega)
  · simp

end Submission.Escalator
