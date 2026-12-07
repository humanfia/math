import Submission.Escalator.Universality

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

def oneOneThreeTernaryForm : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 3]

theorem evalQ_oneOneThreeTernaryForm (x : Fin 3 → ℤ) :
    evalQ oneOneThreeTernaryForm x = x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2 := by
  simp [oneOneThreeTernaryForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

private theorem zmod_three_sq_add_sq_eq_zero :
    ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide

private theorem zmod_three_sq_eq_zero :
    ∀ a : ZMod 3, a ^ 2 = 0 → a = 0 := by decide

private theorem zmod_nine_oneOneThree_ne_six :
    ∀ a b c : ZMod 9, a ^ 2 + b ^ 2 + 3 * c ^ 2 ≠ 6 := by decide

theorem oneOneThreeTernaryForm_not_represents_mod_nine_six (m : ℕ)
    (hm : m % 9 = 6) : ¬ Represents oneOneThreeTernaryForm (m : ℤ) := by
  rintro ⟨x, hx⟩
  rw [evalQ_oneOneThreeTernaryForm] at hx
  have hcast := congrArg (fun value : ℤ => (value : ZMod 9)) hx
  push_cast at hcast
  have hmcast : (m : ZMod 9) = 6 := by
    exact (ZMod.natCast_eq_natCast_iff' m 6 9).mpr (by simpa using hm)
  rw [hmcast] at hcast
  exact zmod_nine_oneOneThree_ne_six _ _ _ hcast

theorem oneOneThreeTernaryForm_represents_of_nine_mul_represents (m : ℕ)
    (hrep : Represents oneOneThreeTernaryForm (9 * m : ℤ)) :
    Represents oneOneThreeTernaryForm (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  rw [evalQ_oneOneThreeTernaryForm] at hx
  have hcast3 := congrArg (fun value : ℤ => (value : ZMod 3)) hx
  push_cast at hcast3
  have hthree : (3 : ZMod 3) = 0 := by decide
  have hnine : (9 : ZMod 3) = 0 := by decide
  rw [hthree, hnine] at hcast3
  have hxycast : (x 0 : ZMod 3) ^ 2 + (x 1 : ZMod 3) ^ 2 = 0 := by
    simpa using hcast3
  obtain ⟨hx0, hy0⟩ := zmod_three_sq_add_sq_eq_zero (x 0) (x 1) hxycast
  have hxdiv : (3 : ℤ) ∣ x 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x 0) 3).mp hx0
  have hydiv : (3 : ℤ) ∣ x 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x 1) 3).mp hy0
  obtain ⟨a, ha⟩ := hxdiv
  obtain ⟨b, hb⟩ := hydiv
  have hzsq : (x 2 : ZMod 3) ^ 2 = 0 := by
    have hx' := hx
    rw [ha, hb] at hx'
    have hdivided : 3 * a ^ 2 + 3 * b ^ 2 + (x 2) ^ 2 = 3 * m := by
      nlinarith [hx']
    have hcast := congrArg (fun value : ℤ => (value : ZMod 3)) hdivided
    push_cast at hcast
    rw [hthree] at hcast
    simpa using hcast
  have hz0 := zmod_three_sq_eq_zero (x 2) hzsq
  have hzdiv : (3 : ℤ) ∣ x 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x 2) 3).mp hz0
  obtain ⟨c, hc⟩ := hzdiv
  refine ⟨![a, b, c], ?_⟩
  rw [evalQ_oneOneThreeTernaryForm]
  simp
  rw [ha, hb, hc] at hx
  nlinarith

def IsOneOneThreeException (m : ℕ) : Prop :=
  ∃ a k : ℕ, m = 9 ^ a * (9 * k + 6)

theorem oneOneThreeTernaryForm_not_represents_of_exception {m : ℕ}
    (hm : IsOneOneThreeException m) : ¬ Represents oneOneThreeTernaryForm (m : ℤ) := by
  obtain ⟨a, k, rfl⟩ := hm
  induction a with
  | zero =>
      apply oneOneThreeTernaryForm_not_represents_mod_nine_six
      simp
  | succ a ih =>
      intro hrep
      apply ih
      apply oneOneThreeTernaryForm_represents_of_nine_mul_represents
      convert hrep using 1
      norm_num [pow_succ]
      ring

theorem squarefree_oneOneThree_exception_mod_nine {m : ℕ}
    (hsquarefree : Squarefree m) (hm : IsOneOneThreeException m) : m % 9 = 6 := by
  obtain ⟨a, k, rfl⟩ := hm
  cases a with
  | zero => simp
  | succ a =>
      exfalso
      rw [Nat.squarefree_iff_prime_squarefree] at hsquarefree
      apply hsquarefree 3 (by norm_num)
      refine ⟨9 ^ a * (9 * k + 6), ?_⟩
      simp [pow_succ]
      ring

def oneTwoFiveTernaryForm : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 2, 0; 0, 0, 5]

theorem evalQ_oneTwoFiveTernaryForm (x : Fin 3 → ℤ) :
    evalQ oneTwoFiveTernaryForm x = x 0 ^ 2 + 2 * x 1 ^ 2 + 5 * x 2 ^ 2 := by
  simp [oneTwoFiveTernaryForm, evalQ, Fin.sum_univ_three, pow_two]
  ring

private theorem zmod_five_sq_add_two_sq_eq_zero :
    ∀ a b : ZMod 5, a ^ 2 + 2 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide

private theorem zmod_five_sq_eq_zero :
    ∀ a : ZMod 5, a ^ 2 = 0 → a = 0 := by decide

private theorem zmod_twentyFive_oneTwoFive_ne_ten_or_fifteen :
    ∀ a b c : ZMod 25,
      a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 ≠ 10 ∧
        a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 ≠ 15 := by decide

theorem oneTwoFiveTernaryForm_not_represents_mod_twentyFive (m : ℕ)
    (hm : m % 25 = 10 ∨ m % 25 = 15) : ¬ Represents oneTwoFiveTernaryForm (m : ℤ) := by
  rintro ⟨x, hx⟩
  rw [evalQ_oneTwoFiveTernaryForm] at hx
  have hcast := congrArg (fun value : ℤ => (value : ZMod 25)) hx
  push_cast at hcast
  rcases hm with hm | hm
  · have hmcast : (m : ZMod 25) = 10 :=
      (ZMod.natCast_eq_natCast_iff' m 10 25).mpr (by simpa using hm)
    rw [hmcast] at hcast
    exact (zmod_twentyFive_oneTwoFive_ne_ten_or_fifteen _ _ _).1 hcast
  · have hmcast : (m : ZMod 25) = 15 :=
      (ZMod.natCast_eq_natCast_iff' m 15 25).mpr (by simpa using hm)
    rw [hmcast] at hcast
    exact (zmod_twentyFive_oneTwoFive_ne_ten_or_fifteen _ _ _).2 hcast

theorem oneTwoFiveTernaryForm_represents_of_twentyFive_mul_represents (m : ℕ)
    (hrep : Represents oneTwoFiveTernaryForm (25 * m : ℤ)) :
    Represents oneTwoFiveTernaryForm (m : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  rw [evalQ_oneTwoFiveTernaryForm] at hx
  have hcast5 := congrArg (fun value : ℤ => (value : ZMod 5)) hx
  push_cast at hcast5
  have hfive : (5 : ZMod 5) = 0 := by decide
  have htwentyFive : (25 : ZMod 5) = 0 := by decide
  rw [hfive, htwentyFive] at hcast5
  have hxycast : (x 0 : ZMod 5) ^ 2 + 2 * (x 1 : ZMod 5) ^ 2 = 0 := by
    simpa using hcast5
  obtain ⟨hx0, hy0⟩ := zmod_five_sq_add_two_sq_eq_zero (x 0) (x 1) hxycast
  have hxdiv : (5 : ℤ) ∣ x 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x 0) 5).mp hx0
  have hydiv : (5 : ℤ) ∣ x 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x 1) 5).mp hy0
  obtain ⟨a, ha⟩ := hxdiv
  obtain ⟨b, hb⟩ := hydiv
  have hzsq : (x 2 : ZMod 5) ^ 2 = 0 := by
    have hx' := hx
    rw [ha, hb] at hx'
    have hdivided : 5 * a ^ 2 + 10 * b ^ 2 + (x 2) ^ 2 = 5 * m := by
      nlinarith [hx']
    have hcast := congrArg (fun value : ℤ => (value : ZMod 5)) hdivided
    push_cast at hcast
    have hten : (10 : ZMod 5) = 0 := by decide
    rw [hfive, hten] at hcast
    simpa using hcast
  have hz0 := zmod_five_sq_eq_zero (x 2) hzsq
  have hzdiv : (5 : ℤ) ∣ x 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x 2) 5).mp hz0
  obtain ⟨c, hc⟩ := hzdiv
  refine ⟨![a, b, c], ?_⟩
  rw [evalQ_oneTwoFiveTernaryForm]
  simp
  rw [ha, hb, hc] at hx
  nlinarith

def IsOneTwoFiveException (m : ℕ) : Prop :=
  ∃ a k : ℕ, m = 25 ^ a * (25 * k + 10) ∨ m = 25 ^ a * (25 * k + 15)

theorem oneTwoFiveTernaryForm_not_represents_of_exception {m : ℕ}
    (hm : IsOneTwoFiveException m) : ¬ Represents oneTwoFiveTernaryForm (m : ℤ) := by
  obtain ⟨a, k, hm | hm⟩ := hm
  all_goals subst m
  · induction a with
    | zero =>
        apply oneTwoFiveTernaryForm_not_represents_mod_twentyFive
        exact Or.inl (by simp)
    | succ a ih =>
        intro hrep
        apply ih
        apply oneTwoFiveTernaryForm_represents_of_twentyFive_mul_represents
        convert hrep using 1
        norm_num [pow_succ]
        ring
  · induction a with
    | zero =>
        apply oneTwoFiveTernaryForm_not_represents_mod_twentyFive
        exact Or.inr (by simp)
    | succ a ih =>
        intro hrep
        apply ih
        apply oneTwoFiveTernaryForm_represents_of_twentyFive_mul_represents
        convert hrep using 1
        norm_num [pow_succ]
        ring

theorem squarefree_oneTwoFive_exception_mod_twentyFive {m : ℕ}
    (hsquarefree : Squarefree m) (hm : IsOneTwoFiveException m) :
    m % 25 = 10 ∨ m % 25 = 15 := by
  obtain ⟨a, k, hm | hm⟩ := hm
  · subst m
    cases a with
    | zero => simp
    | succ a =>
        exfalso
        rw [Nat.squarefree_iff_prime_squarefree] at hsquarefree
        apply hsquarefree 5 (by norm_num)
        refine ⟨25 ^ a * (25 * k + 10), ?_⟩
        simp [pow_succ]
        ring
  · subst m
    cases a with
    | zero => simp
    | succ a =>
        exfalso
        rw [Nat.squarefree_iff_prime_squarefree] at hsquarefree
        apply hsquarefree 5 (by norm_num)
        refine ⟨25 ^ a * (25 * k + 15), ?_⟩
        simp [pow_succ]
        ring

end Submission.Escalator
