import Submission.Escalator.Universality
import Submission.NumberTheory.ThreeSquares.Main

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open Submission.Helpers
open GeometryOfNumbers

def oneOneOneDForm (d : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, d]

theorem evalQ_oneOneOneDForm (d : ℕ) (x : Fin 4 → ℤ) :
    evalQ (oneOneOneDForm d) x =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + d * x 3 ^ 2 := by
  simp [oneOneOneDForm, evalQ, Fin.sum_univ_four, pow_two]
  ring

theorem represents_oneOneOneDForm_of_three_squares_subtract
    (d s m : ℕ) (hds : d * s ^ 2 < m)
    (hrep : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m - d * s ^ 2) :
    Represents (oneOneOneDForm d) (m : ℤ) := by
  obtain ⟨x, y, z, hxyz⟩ := hrep
  refine ⟨![x, y, z, s], ?_⟩
  rw [evalQ_oneOneOneDForm]
  simp
  have hm : m - d * s ^ 2 + d * s ^ 2 = m := Nat.sub_add_cancel hds.le
  have htotal : x ^ 2 + y ^ 2 + z ^ 2 + d * s ^ 2 = m := by omega
  exact_mod_cast htotal

theorem squarefree_three_square_exception_mod_eight {m : ℕ}
    (hsquarefree : Squarefree m) (hexception : is_three_square_exception m) :
    m % 8 = 7 := by
  obtain ⟨a, k, rfl⟩ := hexception
  cases a with
  | zero => simp
  | succ a =>
      exfalso
      rw [Nat.squarefree_iff_prime_squarefree] at hsquarefree
      apply hsquarefree 2 Nat.prime_two
      refine ⟨4 ^ a * (8 * k + 7), ?_⟩
      simp [pow_succ]
      ring

theorem not_three_square_exception_of_mod_eight {m : ℕ}
    (hzero : m % 8 ≠ 0) (hfour : m % 8 ≠ 4) (hseven : m % 8 ≠ 7) :
    ¬ is_three_square_exception m := by
  rintro ⟨a, k, rfl⟩
  cases a with
  | zero => exact hseven (by simp)
  | succ a =>
      cases a with
      | zero => exact hfour (by omega)
      | succ a =>
          apply hzero
          apply Nat.dvd_iff_mod_eq_zero.mp
          refine dvd_mul_of_dvd_left ?_ (8 * k + 7)
          refine ⟨2 * 4 ^ a, ?_⟩
          simp [pow_succ]
          ring

theorem oneOneOneDForm_universal_of_descent (d s : ℕ)
    (hsmall : ∀ m : ℕ, 0 < m → m ≤ d * s ^ 2 → m % 8 = 7 →
      Represents (oneOneOneDForm d) (m : ℤ))
    (havoid : ∀ m : ℕ, m % 8 = 7 → d * s ^ 2 < m →
      let remainder := m - d * s ^ 2
      remainder % 8 ≠ 0 ∧ remainder % 8 ≠ 4 ∧ remainder % 8 ≠ 7) :
    IsUniversal (oneOneOneDForm d) := by
  by_contra hU
  have hsquarefree := truant_squarefree hU
  have hnotThreeSquares :
      ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = truant (oneOneOneDForm d) hU := by
    rintro ⟨x, y, z, hxyz⟩
    apply truant_not_represents hU
    refine ⟨![x, y, z, 0], ?_⟩
    rw [evalQ_oneOneOneDForm]
    simp
    exact_mod_cast hxyz
  have hexception : is_three_square_exception (truant (oneOneOneDForm d) hU) := by
    by_contra hnot
    exact hnotThreeSquares (sum_three_squares_of_not_exception _ hnot)
  have hmod : truant (oneOneOneDForm d) hU % 8 = 7 :=
    squarefree_three_square_exception_mod_eight hsquarefree hexception
  by_cases hle : truant (oneOneOneDForm d) hU ≤ d * s ^ 2
  · exact truant_not_represents hU (hsmall _ (truant_pos hU) hle hmod)
  · have hlt : d * s ^ 2 < truant (oneOneOneDForm d) hU := Nat.lt_of_not_ge hle
    have hremainders := havoid _ hmod hlt
    have hnotException :
        ¬ is_three_square_exception (truant (oneOneOneDForm d) hU - d * s ^ 2) :=
      not_three_square_exception_of_mod_eight hremainders.1 hremainders.2.1 hremainders.2.2
    apply truant_not_represents hU
    exact represents_oneOneOneDForm_of_three_squares_subtract d s _ hlt
      (sum_three_squares_of_not_exception _ hnotException)

theorem oneOneOneOneForm_universal : IsUniversal (oneOneOneDForm 1) := by
  apply oneOneOneDForm_universal_of_descent 1 1
  · omega
  · intro m hm hlt
    dsimp
    omega

theorem oneOneOneTwoForm_universal : IsUniversal (oneOneOneDForm 2) := by
  apply oneOneOneDForm_universal_of_descent 2 1
  · omega
  · intro m hm hlt
    dsimp
    omega

theorem oneOneOneThreeForm_universal : IsUniversal (oneOneOneDForm 3) := by
  apply oneOneOneDForm_universal_of_descent 3 2
  · intro m hm hle hmod
    have hm7 : m = 7 := by omega
    subst m
    refine ⟨![2, 0, 0, 1], ?_⟩
    simp [evalQ_oneOneOneDForm]
  · intro m hm hlt
    dsimp
    omega

theorem oneOneOneFourForm_universal : IsUniversal (oneOneOneDForm 4) := by
  apply oneOneOneDForm_universal_of_descent 4 1
  · omega
  · intro m hm hlt
    dsimp
    omega

theorem oneOneOneFiveForm_universal : IsUniversal (oneOneOneDForm 5) := by
  apply oneOneOneDForm_universal_of_descent 5 1
  · omega
  · intro m hm hlt
    dsimp
    omega

theorem oneOneOneSixForm_universal : IsUniversal (oneOneOneDForm 6) := by
  apply oneOneOneDForm_universal_of_descent 6 1
  · omega
  · intro m hm hlt
    dsimp
    omega

theorem oneOneOneSevenForm_universal : IsUniversal (oneOneOneDForm 7) := by
  apply oneOneOneDForm_universal_of_descent 7 2
  · intro m hm hle hmod
    have hmCases : m = 7 ∨ m = 15 ∨ m = 23 := by omega
    rcases hmCases with rfl | rfl | rfl
    · exact ⟨![0, 0, 0, 1], by simp [evalQ_oneOneOneDForm]⟩
    · exact ⟨![2, 2, 0, 1], by simp [evalQ_oneOneOneDForm]⟩
    · exact ⟨![4, 0, 0, 1], by simp [evalQ_oneOneOneDForm]⟩
  · intro m hm hlt
    dsimp
    omega

def oneOneOneCertificates : List TernaryEscalatorCertificate :=
  [⟨1, 1, 1, 1, 0, 0, 0⟩, ⟨2, 1, 1, 2, 0, 0, 0⟩,
    ⟨3, 1, 1, 3, 0, 0, 0⟩, ⟨4, 1, 1, 4, 0, 0, 0⟩,
    ⟨5, 1, 1, 5, 0, 0, 0⟩, ⟨6, 1, 1, 6, 0, 0, 0⟩,
    ⟨7, 1, 1, 7, 0, 0, 0⟩]

theorem oneOneOneCertificate_form (d : ℕ) :
    (⟨d, 1, 1, d, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm =
      oneOneOneDForm d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TernaryEscalatorCertificate.quaternaryForm, oneOneOneDForm]

theorem oneOneOneCertificates_nonexceptional :
    oneOneOneCertificates.Forall (· ∈ nonexceptionalTernaryCertificates) := by
  set_option maxRecDepth 10000 in
    decide

theorem oneOneOneCertificates_universal :
    oneOneOneCertificates.Forall (fun certificate => IsUniversal certificate.quaternaryForm) := by
  change List.Forall (fun certificate : TernaryEscalatorCertificate =>
      IsUniversal certificate.quaternaryForm)
    ([⟨1, 1, 1, 1, 0, 0, 0⟩, ⟨2, 1, 1, 2, 0, 0, 0⟩,
      ⟨3, 1, 1, 3, 0, 0, 0⟩, ⟨4, 1, 1, 4, 0, 0, 0⟩,
      ⟨5, 1, 1, 5, 0, 0, 0⟩, ⟨6, 1, 1, 6, 0, 0, 0⟩,
      ⟨7, 1, 1, 7, 0, 0, 0⟩] : List TernaryEscalatorCertificate)
  exact ⟨by
      change IsUniversal (⟨1, 1, 1, 1, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [oneOneOneCertificate_form]
      exact oneOneOneOneForm_universal,
    by
      change IsUniversal (⟨2, 1, 1, 2, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [oneOneOneCertificate_form]
      exact oneOneOneTwoForm_universal,
    by
      change IsUniversal (⟨3, 1, 1, 3, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [oneOneOneCertificate_form]
      exact oneOneOneThreeForm_universal,
    by
      change IsUniversal (⟨4, 1, 1, 4, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [oneOneOneCertificate_form]
      exact oneOneOneFourForm_universal,
    by
      change IsUniversal (⟨5, 1, 1, 5, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [oneOneOneCertificate_form]
      exact oneOneOneFiveForm_universal,
    by
      change IsUniversal (⟨6, 1, 1, 6, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [oneOneOneCertificate_form]
      exact oneOneOneSixForm_universal,
    by
      change IsUniversal (⟨7, 1, 1, 7, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [oneOneOneCertificate_form]
      exact oneOneOneSevenForm_universal⟩

def oneTwoTwoTernaryForm : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 2, 0; 0, 0, 2]

theorem evalQ_oneTwoTwoTernaryForm (x : Fin 3 → ℤ) :
    evalQ oneTwoTwoTernaryForm x = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 := by
  simp [oneTwoTwoTernaryForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

theorem oneTwoTwoTernaryForm_represents_of_not_exception (m : ℕ)
    (hnot : ¬ is_three_square_exception m) :
    Represents oneTwoTwoTernaryForm (m : ℤ) := by
  obtain ⟨a, b, c, habc⟩ := sum_three_squares_of_not_exception m hnot
  have habcZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = m := by
    exact_mod_cast habc
  rcases a.even_or_odd with ha | ha
  · rcases b.even_or_odd with hb | hb
    · obtain ⟨u, v, huv⟩ := pair_squares_as_twice (Or.inl ⟨ha, hb⟩)
      refine ⟨![c, u, v], ?_⟩
      rw [evalQ_oneTwoTwoTernaryForm]
      simp
      nlinarith
    · rcases c.even_or_odd with hc | hc
      · obtain ⟨u, v, huv⟩ := pair_squares_as_twice (Or.inl ⟨ha, hc⟩)
        refine ⟨![b, u, v], ?_⟩
        rw [evalQ_oneTwoTwoTernaryForm]
        simp
        nlinarith
      · obtain ⟨u, v, huv⟩ := pair_squares_as_twice (Or.inr ⟨hb, hc⟩)
        refine ⟨![a, u, v], ?_⟩
        rw [evalQ_oneTwoTwoTernaryForm]
        simp
        nlinarith
  · rcases b.even_or_odd with hb | hb
    · rcases c.even_or_odd with hc | hc
      · obtain ⟨u, v, huv⟩ := pair_squares_as_twice (Or.inl ⟨hb, hc⟩)
        refine ⟨![a, u, v], ?_⟩
        rw [evalQ_oneTwoTwoTernaryForm]
        simp
        nlinarith
      · obtain ⟨u, v, huv⟩ := pair_squares_as_twice (Or.inr ⟨ha, hc⟩)
        refine ⟨![b, u, v], ?_⟩
        rw [evalQ_oneTwoTwoTernaryForm]
        simp
        nlinarith
    · obtain ⟨u, v, huv⟩ := pair_squares_as_twice (Or.inr ⟨ha, hb⟩)
      refine ⟨![c, u, v], ?_⟩
      rw [evalQ_oneTwoTwoTernaryForm]
      simp
      nlinarith

def oneTwoTwoDForm (d : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, d]

theorem evalQ_oneTwoTwoDForm (d : ℕ) (x : Fin 4 → ℤ) :
    evalQ (oneTwoTwoDForm d) x =
      x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + d * x 3 ^ 2 := by
  simp [oneTwoTwoDForm, evalQ, Fin.sum_univ_four, pow_two]
  ring

theorem represents_oneTwoTwoDForm_of_subtract (d s m : ℕ)
    (hds : d * s ^ 2 < m)
    (hrep : Represents oneTwoTwoTernaryForm (m - d * s ^ 2 : ℕ)) :
    Represents (oneTwoTwoDForm d) (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  refine ⟨![x 0, x 1, x 2, s], ?_⟩
  rw [evalQ_oneTwoTwoDForm]
  simp
  rw [← evalQ_oneTwoTwoTernaryForm, hx]
  exact_mod_cast Nat.sub_add_cancel hds.le

theorem oneTwoTwoDForm_universal_of_descent (d s : ℕ)
    (hsmall : ∀ m : ℕ, 0 < m → m ≤ d * s ^ 2 → m % 8 = 7 →
      Represents (oneTwoTwoDForm d) (m : ℤ))
    (havoid : ∀ m : ℕ, m % 8 = 7 → d * s ^ 2 < m →
      let remainder := m - d * s ^ 2
      remainder % 8 ≠ 0 ∧ remainder % 8 ≠ 4 ∧ remainder % 8 ≠ 7) :
    IsUniversal (oneTwoTwoDForm d) := by
  by_contra hU
  have hsquarefree := truant_squarefree hU
  have hbaseNotRepresents :
      ¬ Represents oneTwoTwoTernaryForm (truant (oneTwoTwoDForm d) hU : ℤ) := by
    intro hrep
    obtain ⟨x, hx⟩ := hrep
    apply truant_not_represents hU
    refine ⟨![x 0, x 1, x 2, 0], ?_⟩
    rw [evalQ_oneTwoTwoDForm]
    simp
    rw [← evalQ_oneTwoTwoTernaryForm, hx]
  have hexception : is_three_square_exception (truant (oneTwoTwoDForm d) hU) := by
    by_contra hnot
    exact hbaseNotRepresents (oneTwoTwoTernaryForm_represents_of_not_exception _ hnot)
  have hmod : truant (oneTwoTwoDForm d) hU % 8 = 7 :=
    squarefree_three_square_exception_mod_eight (truant_squarefree hU) hexception
  by_cases hle : truant (oneTwoTwoDForm d) hU ≤ d * s ^ 2
  · exact truant_not_represents hU (hsmall _ (truant_pos hU) hle hmod)
  · have hlt : d * s ^ 2 < truant (oneTwoTwoDForm d) hU := Nat.lt_of_not_ge hle
    have hremainders := havoid _ hmod hlt
    have hnotException :
        ¬ is_three_square_exception (truant (oneTwoTwoDForm d) hU - d * s ^ 2) :=
      not_three_square_exception_of_mod_eight hremainders.1 hremainders.2.1 hremainders.2.2
    apply truant_not_represents hU
    exact represents_oneTwoTwoDForm_of_subtract d s _ hlt
      (oneTwoTwoTernaryForm_represents_of_not_exception _ hnotException)

theorem oneTwoTwoTwoForm_universal : IsUniversal (oneTwoTwoDForm 2) := by
  apply oneTwoTwoDForm_universal_of_descent 2 1
  · omega
  · intro m hm hlt
    dsimp
    omega

theorem oneTwoTwoThreeForm_universal : IsUniversal (oneTwoTwoDForm 3) := by
  apply oneTwoTwoDForm_universal_of_descent 3 2
  · intro m hm hle hmod
    have hm7 : m = 7 := by omega
    subst m
    exact ⟨![2, 0, 0, 1], by simp [evalQ_oneTwoTwoDForm]⟩
  · intro m hm hlt
    dsimp
    omega

theorem oneTwoTwoFourForm_universal : IsUniversal (oneTwoTwoDForm 4) := by
  apply oneTwoTwoDForm_universal_of_descent 4 1
  · omega
  · intro m hm hlt
    dsimp
    omega

theorem oneTwoTwoFiveForm_universal : IsUniversal (oneTwoTwoDForm 5) := by
  apply oneTwoTwoDForm_universal_of_descent 5 1
  · omega
  · intro m hm hlt
    dsimp
    omega

theorem oneTwoTwoSixForm_universal : IsUniversal (oneTwoTwoDForm 6) := by
  apply oneTwoTwoDForm_universal_of_descent 6 1
  · omega
  · intro m hm hlt
    dsimp
    omega

theorem oneTwoTwoSevenForm_universal : IsUniversal (oneTwoTwoDForm 7) := by
  apply oneTwoTwoDForm_universal_of_descent 7 2
  · intro m hm hle hmod
    have hmCases : m = 7 ∨ m = 15 ∨ m = 23 := by omega
    rcases hmCases with rfl | rfl | rfl
    · exact ⟨![0, 0, 0, 1], by simp [evalQ_oneTwoTwoDForm]⟩
    · exact ⟨![0, 2, 0, 1], by simp [evalQ_oneTwoTwoDForm]⟩
    · exact ⟨![0, 2, 2, 1], by simp [evalQ_oneTwoTwoDForm]⟩
  · intro m hm hlt
    dsimp
    omega

def oneTwoTwoCertificates : List TernaryEscalatorCertificate :=
  [⟨8, 2, 2, 2, 0, 0, 0⟩, ⟨12, 2, 2, 3, 0, 0, 0⟩,
    ⟨16, 2, 2, 4, 0, 0, 0⟩, ⟨20, 2, 2, 5, 0, 0, 0⟩,
    ⟨24, 2, 2, 6, 0, 0, 0⟩, ⟨28, 2, 2, 7, 0, 0, 0⟩]

theorem oneTwoTwoCertificate_form (d : ℕ) :
    (⟨4 * d, 2, 2, d, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm =
      oneTwoTwoDForm d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TernaryEscalatorCertificate.quaternaryForm, oneTwoTwoDForm]

theorem oneTwoTwoCertificates_nonexceptional :
    oneTwoTwoCertificates.Forall (· ∈ nonexceptionalTernaryCertificates) := by
  set_option maxRecDepth 10000 in
    decide

theorem oneTwoTwoCertificates_universal :
    oneTwoTwoCertificates.Forall (fun certificate => IsUniversal certificate.quaternaryForm) := by
  change List.Forall (fun certificate : TernaryEscalatorCertificate =>
      IsUniversal certificate.quaternaryForm)
    ([⟨8, 2, 2, 2, 0, 0, 0⟩, ⟨12, 2, 2, 3, 0, 0, 0⟩,
      ⟨16, 2, 2, 4, 0, 0, 0⟩, ⟨20, 2, 2, 5, 0, 0, 0⟩,
      ⟨24, 2, 2, 6, 0, 0, 0⟩, ⟨28, 2, 2, 7, 0, 0, 0⟩] :
      List TernaryEscalatorCertificate)
  exact ⟨by
      change IsUniversal (⟨8, 2, 2, 2, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [show (⟨8, 2, 2, 2, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm =
        oneTwoTwoDForm 2 by decide]
      exact oneTwoTwoTwoForm_universal,
    by
      change IsUniversal (⟨12, 2, 2, 3, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [show (⟨12, 2, 2, 3, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm =
        oneTwoTwoDForm 3 by decide]
      exact oneTwoTwoThreeForm_universal,
    by
      change IsUniversal (⟨16, 2, 2, 4, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [show (⟨16, 2, 2, 4, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm =
        oneTwoTwoDForm 4 by decide]
      exact oneTwoTwoFourForm_universal,
    by
      change IsUniversal (⟨20, 2, 2, 5, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [show (⟨20, 2, 2, 5, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm =
        oneTwoTwoDForm 5 by decide]
      exact oneTwoTwoFiveForm_universal,
    by
      change IsUniversal (⟨24, 2, 2, 6, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [show (⟨24, 2, 2, 6, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm =
        oneTwoTwoDForm 6 by decide]
      exact oneTwoTwoSixForm_universal,
    by
      change IsUniversal (⟨28, 2, 2, 7, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm
      rw [show (⟨28, 2, 2, 7, 0, 0, 0⟩ : TernaryEscalatorCertificate).quaternaryForm =
        oneTwoTwoDForm 7 by decide]
      exact oneTwoTwoSevenForm_universal⟩

def oneOneTwoTernaryForm : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 2]

theorem evalQ_oneOneTwoTernaryForm (x : Fin 3 → ℤ) :
    evalQ oneOneTwoTernaryForm x = x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 := by
  simp [oneOneTwoTernaryForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

theorem oneOneTwoTernaryForm_represents_of_pair
    {a b c m : ℕ}
    (hsum : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 2 * m)
    (hpair : (Even a ∧ Even b) ∨ (Odd a ∧ Odd b)) (hc : Even c) :
    Represents oneOneTwoTernaryForm (m : ℤ) := by
  obtain ⟨u, v, huv⟩ := pair_squares_as_twice hpair
  obtain ⟨w, rfl⟩ := hc
  refine ⟨![u, v, w], ?_⟩
  rw [evalQ_oneOneTwoTernaryForm]
  simp
  push_cast at hsum
  nlinarith

theorem oneOneTwoTernaryForm_represents_of_not_exception (m : ℕ)
    (hnot : ¬ is_three_square_exception (2 * m)) :
    Represents oneOneTwoTernaryForm (m : ℤ) := by
  obtain ⟨a, b, c, habc⟩ := sum_three_squares_of_not_exception (2 * m) hnot
  have habcZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 2 * m := by
    exact_mod_cast habc
  rcases a.even_or_odd with ha | ha <;>
    rcases b.even_or_odd with hb | hb <;>
      rcases c.even_or_odd with hc | hc
  · exact oneOneTwoTernaryForm_represents_of_pair habcZ (Or.inl ⟨ha, hb⟩) hc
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
  · exact oneOneTwoTernaryForm_represents_of_pair (by nlinarith [habcZ])
      (Or.inr ⟨hb, hc⟩) ha
  · have haSq : a ^ 2 % 2 = 1 := by
      simp [pow_two, Nat.mul_mod, Nat.odd_iff.mp ha]
    have hbSq : b ^ 2 % 2 = 0 := by
      simp [pow_two, Nat.mul_mod, Nat.even_iff.mp hb]
    have hcSq : c ^ 2 % 2 = 0 := by
      simp [pow_two, Nat.mul_mod, Nat.even_iff.mp hc]
    have hmod := congrArg (fun n : ℕ => n % 2) habc
    norm_num [Nat.add_mod, haSq, hbSq, hcSq] at hmod
  · exact oneOneTwoTernaryForm_represents_of_pair (by nlinarith [habcZ])
      (Or.inr ⟨ha, hc⟩) hb
  · exact oneOneTwoTernaryForm_represents_of_pair habcZ (Or.inr ⟨ha, hb⟩) hc
  · have haSq : a ^ 2 % 2 = 1 := by
      simp [pow_two, Nat.mul_mod, Nat.odd_iff.mp ha]
    have hbSq : b ^ 2 % 2 = 1 := by
      simp [pow_two, Nat.mul_mod, Nat.odd_iff.mp hb]
    have hcSq : c ^ 2 % 2 = 1 := by
      simp [pow_two, Nat.mul_mod, Nat.odd_iff.mp hc]
    have hmod := congrArg (fun n : ℕ => n % 2) habc
    norm_num [Nat.add_mod, haSq, hbSq, hcSq] at hmod

theorem squarefree_two_mul_three_square_exception_mod_sixteen {m : ℕ}
    (hsquarefree : Squarefree m) (hexception : is_three_square_exception (2 * m)) :
    m % 16 = 14 := by
  obtain ⟨a, k, heq⟩ := hexception
  cases a with
  | zero => omega
  | succ a =>
      cases a with
      | zero =>
          norm_num [pow_succ] at heq
          omega
      | succ a =>
          exfalso
          rw [Nat.squarefree_iff_prime_squarefree] at hsquarefree
          apply hsquarefree 2 Nat.prime_two
          refine ⟨2 * 4 ^ a * (8 * k + 7), ?_⟩
          have heq' : 2 * m = 16 * 4 ^ a * (8 * k + 7) := by
            calc
              2 * m = 4 ^ (Nat.succ (Nat.succ a)) * (8 * k + 7) := heq
              _ = 16 * 4 ^ a * (8 * k + 7) := by
                simp [pow_succ]
                ring
          have hm : m = 8 * 4 ^ a * (8 * k + 7) := by
            apply Nat.mul_left_cancel (by norm_num : 0 < 2)
            calc
              2 * m = 16 * 4 ^ a * (8 * k + 7) := heq'
              _ = 2 * (8 * 4 ^ a * (8 * k + 7)) := by ring
          rw [hm]
          ring

theorem not_three_square_exception_of_mod_thirtytwo {m : ℕ}
    (hzero : m % 32 ≠ 0) (hseven : m % 32 ≠ 7) (hfifteen : m % 32 ≠ 15)
    (hsixteen : m % 32 ≠ 16) (htwentyThree : m % 32 ≠ 23)
    (htwentyEight : m % 32 ≠ 28) (hthirtyOne : m % 32 ≠ 31) :
    ¬ is_three_square_exception m := by
  rintro ⟨a, k, rfl⟩
  cases a with
  | zero => omega
  | succ a =>
      cases a with
      | zero => exact htwentyEight (by omega)
      | succ a =>
          cases a with
          | zero => exact hsixteen (by omega)
          | succ a =>
              apply hzero
              apply Nat.dvd_iff_mod_eq_zero.mp
              refine dvd_mul_of_dvd_left ?_ (8 * k + 7)
              refine ⟨2 * 4 ^ a, ?_⟩
              simp [pow_succ]
              ring

def oneOneTwoDForm (d : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 2, 0; 0, 0, 0, d]

theorem evalQ_oneOneTwoDForm (d : ℕ) (x : Fin 4 → ℤ) :
    evalQ (oneOneTwoDForm d) x =
      x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + d * x 3 ^ 2 := by
  simp [oneOneTwoDForm, evalQ, Fin.sum_univ_four, pow_two]
  ring

theorem represents_oneOneTwoDForm_of_subtract (d s m : ℕ)
    (hds : d * s ^ 2 < m)
    (hrep : Represents oneOneTwoTernaryForm (m - d * s ^ 2 : ℕ)) :
    Represents (oneOneTwoDForm d) (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  refine ⟨![x 0, x 1, x 2, s], ?_⟩
  rw [evalQ_oneOneTwoDForm]
  simp
  rw [← evalQ_oneOneTwoTernaryForm, hx]
  exact_mod_cast Nat.sub_add_cancel hds.le

theorem oneOneTwoDForm_universal_of_descent (d s : ℕ)
    (hsmall : ∀ m : ℕ, 0 < m → m ≤ d * s ^ 2 → m % 16 = 14 →
      Represents (oneOneTwoDForm d) (m : ℤ))
    (havoid : ∀ m : ℕ, m % 16 = 14 → d * s ^ 2 < m →
      let doubledRemainder := 2 * (m - d * s ^ 2)
      doubledRemainder % 32 ≠ 0 ∧ doubledRemainder % 32 ≠ 7 ∧
        doubledRemainder % 32 ≠ 15 ∧ doubledRemainder % 32 ≠ 16 ∧
        doubledRemainder % 32 ≠ 23 ∧ doubledRemainder % 32 ≠ 28 ∧
        doubledRemainder % 32 ≠ 31) :
    IsUniversal (oneOneTwoDForm d) := by
  by_contra hU
  have hbaseNotRepresents :
      ¬ Represents oneOneTwoTernaryForm (truant (oneOneTwoDForm d) hU : ℤ) := by
    intro hrep
    obtain ⟨x, hx⟩ := hrep
    apply truant_not_represents hU
    refine ⟨![x 0, x 1, x 2, 0], ?_⟩
    rw [evalQ_oneOneTwoDForm]
    simp
    rw [← evalQ_oneOneTwoTernaryForm, hx]
  have hexception : is_three_square_exception (2 * truant (oneOneTwoDForm d) hU) := by
    by_contra hnot
    exact hbaseNotRepresents (oneOneTwoTernaryForm_represents_of_not_exception _ hnot)
  have hmod : truant (oneOneTwoDForm d) hU % 16 = 14 :=
    squarefree_two_mul_three_square_exception_mod_sixteen (truant_squarefree hU) hexception
  by_cases hle : truant (oneOneTwoDForm d) hU ≤ d * s ^ 2
  · exact truant_not_represents hU (hsmall _ (truant_pos hU) hle hmod)
  · have hlt : d * s ^ 2 < truant (oneOneTwoDForm d) hU := Nat.lt_of_not_ge hle
    have hremainders := havoid _ hmod hlt
    have hnotException :
        ¬ is_three_square_exception (2 * (truant (oneOneTwoDForm d) hU - d * s ^ 2)) :=
      not_three_square_exception_of_mod_thirtytwo hremainders.1 hremainders.2.1
        hremainders.2.2.1 hremainders.2.2.2.1 hremainders.2.2.2.2.1
        hremainders.2.2.2.2.2.1 hremainders.2.2.2.2.2.2
    apply truant_not_represents hU
    exact represents_oneOneTwoDForm_of_subtract d s _ hlt
      (oneOneTwoTernaryForm_represents_of_not_exception _ hnotException)

theorem oneOneTwoTwoD_universal : IsUniversal (oneOneTwoDForm 2) := by
  apply oneOneTwoDForm_universal_of_descent 2 1
  · omega
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoThreeD_universal : IsUniversal (oneOneTwoDForm 3) := by
  apply oneOneTwoDForm_universal_of_descent 3 1
  · omega
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoFourD_universal : IsUniversal (oneOneTwoDForm 4) := by
  apply oneOneTwoDForm_universal_of_descent 4 1
  · omega
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoFiveD_universal : IsUniversal (oneOneTwoDForm 5) := by
  apply oneOneTwoDForm_universal_of_descent 5 1
  · omega
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoSixD_universal : IsUniversal (oneOneTwoDForm 6) := by
  apply oneOneTwoDForm_universal_of_descent 6 2
  · intro m hm hle hmod
    have hm14 : m = 14 := by omega
    subst m
    exact ⟨![2, 2, 0, 1], by simp [evalQ_oneOneTwoDForm]⟩
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoSevenD_universal : IsUniversal (oneOneTwoDForm 7) := by
  apply oneOneTwoDForm_universal_of_descent 7 1
  · omega
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoEightD_universal : IsUniversal (oneOneTwoDForm 8) := by
  apply oneOneTwoDForm_universal_of_descent 8 1
  · omega
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoNineD_universal : IsUniversal (oneOneTwoDForm 9) := by
  apply oneOneTwoDForm_universal_of_descent 9 1
  · omega
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoTenD_universal : IsUniversal (oneOneTwoDForm 10) := by
  apply oneOneTwoDForm_universal_of_descent 10 1
  · omega
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoElevenD_universal : IsUniversal (oneOneTwoDForm 11) := by
  apply oneOneTwoDForm_universal_of_descent 11 1
  · omega
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoTwelveD_universal : IsUniversal (oneOneTwoDForm 12) := by
  apply oneOneTwoDForm_universal_of_descent 12 1
  · omega
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoThirteenD_universal : IsUniversal (oneOneTwoDForm 13) := by
  apply oneOneTwoDForm_universal_of_descent 13 1
  · omega
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoFourteenD_universal : IsUniversal (oneOneTwoDForm 14) := by
  apply oneOneTwoDForm_universal_of_descent 14 2
  · intro m hm hle hmod
    have hmCases : m = 14 ∨ m = 30 ∨ m = 46 := by omega
    rcases hmCases with rfl | rfl | rfl
    · exact ⟨![0, 0, 0, 1], by simp [evalQ_oneOneTwoDForm]⟩
    · exact ⟨![4, 0, 0, 1], by simp [evalQ_oneOneTwoDForm]⟩
    · exact ⟨![4, 4, 0, 1], by simp [evalQ_oneOneTwoDForm]⟩
  · intro m hmod hlt
    dsimp
    have hmEq : m = 16 * (m / 16) + 14 := by omega
    omega

theorem oneOneTwoDForm_universal_range (d : ℕ) (hlower : 2 ≤ d) (hupper : d ≤ 14) :
    IsUniversal (oneOneTwoDForm d) := by
  interval_cases d
  · exact oneOneTwoTwoD_universal
  · exact oneOneTwoThreeD_universal
  · exact oneOneTwoFourD_universal
  · exact oneOneTwoFiveD_universal
  · exact oneOneTwoSixD_universal
  · exact oneOneTwoSevenD_universal
  · exact oneOneTwoEightD_universal
  · exact oneOneTwoNineD_universal
  · exact oneOneTwoTenD_universal
  · exact oneOneTwoElevenD_universal
  · exact oneOneTwoTwelveD_universal
  · exact oneOneTwoThirteenD_universal
  · exact oneOneTwoFourteenD_universal

def oneOneTwoCertificate (d : ℕ) : TernaryEscalatorCertificate :=
  ⟨2 * d, 1, 2, d, 0, 0, 0⟩

def oneOneTwoCertificates : List TernaryEscalatorCertificate :=
  (List.range 13).map (fun index => oneOneTwoCertificate (index + 2))

theorem oneOneTwoCertificate_form (d : ℕ) :
    (oneOneTwoCertificate d).quaternaryForm = oneOneTwoDForm d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oneOneTwoCertificate, TernaryEscalatorCertificate.quaternaryForm, oneOneTwoDForm]

theorem oneOneTwoCertificates_nonexceptional :
    oneOneTwoCertificates.Forall (· ∈ nonexceptionalTernaryCertificates) := by
  set_option maxRecDepth 10000 in
    decide

theorem oneOneTwoCertificates_universal :
    oneOneTwoCertificates.Forall (fun certificate => IsUniversal certificate.quaternaryForm) := by
  rw [oneOneTwoCertificates, List.forall_iff_forall_mem, List.forall_mem_map]
  intro index hindex
  rw [oneOneTwoCertificate_form]
  have hindex' : index < 13 := by simpa using hindex
  exact oneOneTwoDForm_universal_range _ (by omega) (by omega)

end Submission.Escalator
