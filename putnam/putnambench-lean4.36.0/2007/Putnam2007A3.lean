import Mathlib

open Set
open scoped Nat

private def putnamVal (n : ℕ) (i : Fin n) : ℤ := (i : ℕ) + 1

private def putnamFromPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Fin n → ℤ :=
  fun x => putnamVal n (e x)

private lemma putnamVal_injective (n : ℕ) : Function.Injective (putnamVal n) := by
  intro i j h
  ext
  dsimp [putnamVal] at h
  omega

private lemma putnamVal_mem_Icc {n : ℕ} (i : Fin n) :
    putnamVal n i ∈ Icc (1 : ℤ) (n : ℤ) := by
  dsimp [putnamVal]
  constructor <;> omega

private lemma existsUnique_putnamVal_of_mem_Icc {n : ℕ} {y : ℤ}
    (hy : y ∈ Icc (1 : ℤ) (n : ℤ)) : ∃! i : Fin n, putnamVal n i = y := by
  rcases hy with ⟨hy1, hyn⟩
  have hy0 : 0 ≤ y := by omega
  lift y to ℕ using hy0
  use ⟨y - 1, by omega⟩
  constructor
  · dsimp [putnamVal]
    omega
  · intro j hj
    apply Fin.ext
    change (j : ℕ) = y - 1
    dsimp [putnamVal] at hj
    omega

private lemma putnamFromPerm_mem {n : ℕ} (e : Equiv.Perm (Fin n)) :
    ∀ y ∈ Icc (1 : ℤ) (n : ℤ), ∃! x : Fin n, putnamFromPerm e x = y := by
  intro y hy
  rcases existsUnique_putnamVal_of_mem_Icc hy with ⟨a, ha, huniq⟩
  refine ⟨e.symm a, ?_, ?_⟩
  · simp [putnamFromPerm, ha]
  · intro x hx
    have hxea : e x = a := huniq (e x) hx
    calc
      x = e.symm (e x) := (e.symm_apply_apply x).symm
      _ = e.symm a := by rw [hxea]

private lemma putnamFromPerm_injective (n : ℕ) :
    Function.Injective (@putnamFromPerm n) := by
  intro e₁ e₂ h
  ext x
  have hv := congr_fun h x
  dsimp [putnamFromPerm, putnamVal] at hv
  omega

private lemma putnam_permPredicate_eq_range (n : ℕ) :
    {f : Fin n → ℤ | ∀ y ∈ Icc (1 : ℤ) (n : ℤ), ∃! x : Fin n, f x = y} =
      Set.range (@putnamFromPerm n) := by
  ext f
  constructor
  · intro hf
    let pre : Fin n → Fin n :=
      fun a => Classical.choose (hf (putnamVal n a) (putnamVal_mem_Icc a))
    have pre_spec : ∀ a : Fin n, f (pre a) = putnamVal n a := by
      intro a
      exact (Classical.choose_spec (hf (putnamVal n a) (putnamVal_mem_Icc a))).1
    have hpre_inj : Function.Injective pre := by
      intro a b hab
      apply putnamVal_injective n
      rw [← pre_spec a, ← pre_spec b, hab]
    have hpre_bij : Function.Bijective pre := by
      exact (Fintype.bijective_iff_injective_and_card pre).2 ⟨hpre_inj, by simp⟩
    let epre : Equiv.Perm (Fin n) := Equiv.ofBijective pre hpre_bij
    refine ⟨epre.symm, funext ?_⟩
    intro x
    dsimp [putnamFromPerm]
    have hspec := pre_spec (epre.symm x)
    have hpre : pre (epre.symm x) = x := epre.apply_symm_apply x
    rw [hpre] at hspec
    exact hspec.symm
  · rintro ⟨e, rfl⟩
    exact putnamFromPerm_mem e

private lemma putnamVal_mem_Icc_nat {n : ℕ} (i : Fin n) : (i : ℕ) + 1 ∈ Icc 1 n := by
  constructor <;> omega

private lemma existsUnique_putnamVal_of_mem_Icc_nat {n y : ℕ}
    (hy : y ∈ Icc 1 n) : ∃! i : Fin n, putnamVal n i = (y : ℤ) := by
  rcases hy with ⟨hy1, hyn⟩
  use ⟨y - 1, by omega⟩
  constructor
  · dsimp [putnamVal]
    omega
  · intro j hj
    apply Fin.ext
    change (j : ℕ) = y - 1
    dsimp [putnamVal] at hj
    omega

private lemma putnamFromPerm_mem_nat {n : ℕ} (e : Equiv.Perm (Fin n)) :
    ∀ y ∈ Icc 1 n, ∃! x : Fin n, putnamFromPerm e x = (y : ℤ) := by
  intro y hy
  rcases existsUnique_putnamVal_of_mem_Icc_nat hy with ⟨a, ha, huniq⟩
  refine ⟨e.symm a, ?_, ?_⟩
  · simp [putnamFromPerm, ha]
  · intro x hx
    have hxea : e x = a := huniq (e x) hx
    calc
      x = e.symm (e x) := (e.symm_apply_apply x).symm
      _ = e.symm a := by rw [hxea]

private lemma putnam_permPredicate_nat_eq_range (n : ℕ) :
    {f : Fin n → ℤ | ∀ y ∈ Icc 1 n, ∃! x : Fin n, f x = (y : ℤ)} =
      Set.range (@putnamFromPerm n) := by
  ext f
  constructor
  · intro hf
    let pre : Fin n → Fin n :=
      fun a => Classical.choose (hf ((a : ℕ) + 1) (putnamVal_mem_Icc_nat a))
    have pre_spec : ∀ a : Fin n, f (pre a) = putnamVal n a := by
      intro a
      exact (Classical.choose_spec (hf ((a : ℕ) + 1) (putnamVal_mem_Icc_nat a))).1
    have hpre_inj : Function.Injective pre := by
      intro a b hab
      apply putnamVal_injective n
      rw [← pre_spec a, ← pre_spec b, hab]
    have hpre_bij : Function.Bijective pre := by
      exact (Fintype.bijective_iff_injective_and_card pre).2 ⟨hpre_inj, by simp⟩
    let epre : Equiv.Perm (Fin n) := Equiv.ofBijective pre hpre_bij
    refine ⟨epre.symm, funext ?_⟩
    intro x
    dsimp [putnamFromPerm]
    have hspec := pre_spec (epre.symm x)
    have hpre : pre (epre.symm x) = x := epre.apply_symm_apply x
    rw [hpre] at hspec
    exact hspec.symm
  · rintro ⟨e, rfl⟩
    exact putnamFromPerm_mem_nat e

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private def putnamPrefix {L : ℕ} (q : Fin L → Fin 3) (m : ℕ) (hm : m < L) :
    ZMod 3 :=
  ∑ t : Fin (m + 1), (((q ⟨t, by omega⟩ : Fin 3) : ℕ) : ZMod 3)

private lemma putnamPrefix_succ {L : ℕ} (q : Fin L → Fin 3) {m : ℕ}
    (hm : m + 1 < L) :
    putnamPrefix q (m + 1) hm =
      putnamPrefix q m (by omega) + (((q ⟨m + 1, hm⟩ : Fin 3) : ℕ) : ZMod 3) := by
  rw [putnamPrefix, putnamPrefix, Fin.sum_univ_castSucc]
  congr

private def putnamPat1 (m : ℕ) : Fin 3 := if m = 0 ∨ Odd m then 1 else 2

private def putnamState1 (m : ℕ) : ZMod 3 := if Even m then 1 else 2

private def putnamPat2 (m : ℕ) : Fin 3 := if m = 0 ∨ Odd m then 2 else 1

private def putnamState2 (m : ℕ) : ZMod 3 := if Even m then 2 else 1

private lemma putnam_step_one {L : ℕ} (q : Fin L → Fin 3) {m : ℕ}
    (hm : m + 1 < L) (hno0 : q ⟨m + 1, hm⟩ ≠ 0)
    (hpref : putnamPrefix q m (by omega) = putnamState1 m)
    (hgood : putnamPrefix q (m + 1) hm ≠ 0) :
    q ⟨m + 1, hm⟩ = putnamPat1 (m + 1) ∧
      putnamPrefix q (m + 1) hm = putnamState1 (m + 1) := by
  rw [putnamPrefix_succ q hm, hpref] at hgood ⊢
  by_cases he : Even m
  · have hoddSucc : Odd (m + 1) := by
      rw [Nat.odd_add_one]
      exact (Nat.not_odd_iff_even.mpr he)
    have hnotEvenSucc : ¬ Even (m + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr he
    have hstate : putnamState1 m = (1 : ZMod 3) := by simp [putnamState1, he]
    rw [hstate] at hgood ⊢
    rcases fin3_cases (q ⟨m + 1, hm⟩) with hq | hq | hq
    · exact (hno0 hq).elim
    · constructor
      · simp [putnamPat1, hoddSucc, hq]
      · simp [putnamState1, hnotEvenSucc, hq]
        decide
    · exfalso
      apply hgood
      simp [hq]
      decide
  · have hoddm : Odd m := Nat.not_even_iff_odd.mp he
    have hEvenSucc : Even (m + 1) := by
      rw [Nat.even_add_one]
      exact he
    have hnotOddSucc : ¬ Odd (m + 1) := by
      rw [Nat.odd_add_one]
      exact not_not.mpr hoddm
    have hstate : putnamState1 m = (2 : ZMod 3) := by simp [putnamState1, he]
    rw [hstate] at hgood ⊢
    rcases fin3_cases (q ⟨m + 1, hm⟩) with hq | hq | hq
    · exact (hno0 hq).elim
    · exfalso
      apply hgood
      simp [hq]
      decide
    · constructor
      · simp [putnamPat1, hnotOddSucc, hq]
      · simp [putnamState1, hEvenSucc, hq]
        decide

private lemma putnam_forced_one {L : ℕ} (q : Fin L → Fin 3) (hL : 0 < L)
    (hno0 : ∀ i, q i ≠ 0)
    (hgoodNat : ∀ m (hm : m < L), putnamPrefix q m hm ≠ 0)
    (hfirst : q ⟨0, hL⟩ = 1) :
    ∀ m (hm : m < L), q ⟨m, hm⟩ = putnamPat1 m ∧
      putnamPrefix q m hm = putnamState1 m := by
  intro m
  induction m with
  | zero =>
      intro hm
      constructor
      · simpa [putnamPat1] using hfirst
      · simp [putnamPrefix, putnamState1, hfirst]
  | succ m ih =>
      intro hm
      have hm' : m < L := by omega
      have ih' := ih hm'
      exact putnam_step_one q hm (hno0 ⟨m + 1, hm⟩) ih'.2 (hgoodNat (m + 1) hm)

private lemma putnam_step_two {L : ℕ} (q : Fin L → Fin 3) {m : ℕ}
    (hm : m + 1 < L) (hno0 : q ⟨m + 1, hm⟩ ≠ 0)
    (hpref : putnamPrefix q m (by omega) = putnamState2 m)
    (hgood : putnamPrefix q (m + 1) hm ≠ 0) :
    q ⟨m + 1, hm⟩ = putnamPat2 (m + 1) ∧
      putnamPrefix q (m + 1) hm = putnamState2 (m + 1) := by
  rw [putnamPrefix_succ q hm, hpref] at hgood ⊢
  by_cases he : Even m
  · have hoddSucc : Odd (m + 1) := by
      rw [Nat.odd_add_one]
      exact (Nat.not_odd_iff_even.mpr he)
    have hnotEvenSucc : ¬ Even (m + 1) := by
      rw [Nat.even_add_one]
      exact not_not.mpr he
    have hstate : putnamState2 m = (2 : ZMod 3) := by simp [putnamState2, he]
    rw [hstate] at hgood ⊢
    rcases fin3_cases (q ⟨m + 1, hm⟩) with hq | hq | hq
    · exact (hno0 hq).elim
    · exfalso
      apply hgood
      simp [hq]
      decide
    · constructor
      · simp [putnamPat2, hoddSucc, hq]
      · simp [putnamState2, hnotEvenSucc, hq]
        decide
  · have hoddm : Odd m := Nat.not_even_iff_odd.mp he
    have hEvenSucc : Even (m + 1) := by
      rw [Nat.even_add_one]
      exact he
    have hnotOddSucc : ¬ Odd (m + 1) := by
      rw [Nat.odd_add_one]
      exact not_not.mpr hoddm
    have hstate : putnamState2 m = (1 : ZMod 3) := by simp [putnamState2, he]
    rw [hstate] at hgood ⊢
    rcases fin3_cases (q ⟨m + 1, hm⟩) with hq | hq | hq
    · exact (hno0 hq).elim
    · constructor
      · simp [putnamPat2, hnotOddSucc, hq]
      · simp [putnamState2, hEvenSucc, hq]
        decide
    · exfalso
      apply hgood
      simp [hq]
      decide

private lemma putnam_forced_two {L : ℕ} (q : Fin L → Fin 3) (hL : 0 < L)
    (hno0 : ∀ i, q i ≠ 0)
    (hgoodNat : ∀ m (hm : m < L), putnamPrefix q m hm ≠ 0)
    (hfirst : q ⟨0, hL⟩ = 2) :
    ∀ m (hm : m < L), q ⟨m, hm⟩ = putnamPat2 m ∧
      putnamPrefix q m hm = putnamState2 m := by
  intro m
  induction m with
  | zero =>
      intro hm
      constructor
      · simpa [putnamPat2] using hfirst
      · simp [putnamPrefix, putnamState2, hfirst]
  | succ m ih =>
      intro hm
      have hm' : m < L := by omega
      have ih' := ih hm'
      exact putnam_step_two q hm (hno0 ⟨m + 1, hm⟩) ih'.2 (hgoodNat (m + 1) hm)

private def positiveEvenEquiv (k : ℕ) :
    {i : Fin (2 * k + 1) // (i : ℕ) ≠ 0 ∧ Even (i : ℕ)} ≃ Fin k where
  toFun i := ⟨(i.1 : ℕ) / 2 - 1, by
    rcases i.2 with ⟨hpos, heven⟩
    have h2 : (i.1 : ℕ) / 2 * 2 = (i.1 : ℕ) := Nat.div_two_mul_two_of_even heven
    have hle : (i.1 : ℕ) / 2 < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      nlinarith [i.1.2]
    have hdivpos : 0 < (i.1 : ℕ) / 2 := by
      by_contra h
      have hzero : (i.1 : ℕ) / 2 = 0 := by omega
      have : (i.1 : ℕ) = 0 := by nlinarith
      exact hpos this
    omega⟩
  invFun r := ⟨⟨2 * (r.1 + 1), by have hr := r.2; omega⟩, by
    constructor
    · exact Nat.mul_ne_zero (by decide : 2 ≠ 0) (Nat.succ_ne_zero r.1)
    · exact even_two_mul (r.1 + 1)⟩
  left_inv i := by
    rcases i.2 with ⟨hpos, heven⟩
    apply Subtype.ext
    apply Fin.ext
    dsimp
    have h2 : (i.1 : ℕ) / 2 * 2 = (i.1 : ℕ) := Nat.div_two_mul_two_of_even heven
    have hdivpos : 0 < (i.1 : ℕ) / 2 := by
      by_contra h
      have hzero : (i.1 : ℕ) / 2 = 0 := by omega
      have : (i.1 : ℕ) = 0 := by nlinarith
      exact hpos this
    omega
  right_inv r := by
    apply Fin.ext
    dsimp
    rw [show 2 * (r.1 + 1) = (r.1 + 1) * 2 by ring, Nat.mul_div_left]
    omega
    decide

private lemma putnamPat2_eq_one_iff (m : ℕ) :
    putnamPat2 m = 1 ↔ m ≠ 0 ∧ Even m := by
  by_cases h : m = 0 ∨ Odd m
  · constructor
    · intro hp
      exfalso
      simp [putnamPat2, h] at hp
    · intro hr
      rcases h with hm | hodd
      · exact (hr.1 hm).elim
      · exact ((Nat.not_even_iff_odd.mpr hodd) hr.2).elim
  · have hm0 : m ≠ 0 := by intro hm; exact h (Or.inl hm)
    have hnotOdd : ¬ Odd m := by intro ho; exact h (Or.inr ho)
    have heven : Even m := Nat.not_odd_iff_even.mp hnotOdd
    simp [putnamPat2, hm0, heven]

private lemma putnamPat2_count_one (k : ℕ) :
    Fintype.card {i : Fin (2 * k + 1) // putnamPat2 (i : ℕ) = 1} = k := by
  simpa using
    Fintype.card_congr
      ((Equiv.subtypeEquiv (Equiv.refl (Fin (2 * k + 1)))
          (fun i => putnamPat2_eq_one_iff (i : ℕ))).trans (positiveEvenEquiv k))

private lemma putnamPat1_ne_zero (m : ℕ) : putnamPat1 m ≠ 0 := by
  by_cases h : m = 0 ∨ Odd m <;> simp [putnamPat1, h]

private lemma putnamPat1_prefix_state {L : ℕ} (m : ℕ) (hm : m < L) :
    putnamPrefix (fun i : Fin L => putnamPat1 (i : ℕ)) m hm = putnamState1 m := by
  induction m with
  | zero =>
      simp [putnamPrefix, putnamPat1, putnamState1]
  | succ m ih =>
      rw [putnamPrefix_succ]
      rw [ih (by omega)]
      by_cases he : Even m
      · have hoddSucc : Odd (m + 1) := by
          rw [Nat.odd_add_one]
          exact (Nat.not_odd_iff_even.mpr he)
        have hnotEvenSucc : ¬ Even (m + 1) := by
          rw [Nat.even_add_one]
          exact not_not.mpr he
        simp [putnamPat1, putnamState1, he, hoddSucc, hnotEvenSucc]
        decide
      · have hoddm : Odd m := Nat.not_even_iff_odd.mp he
        have hEvenSucc : Even (m + 1) := by
          rw [Nat.even_add_one]
          exact he
        have hnotOddSucc : ¬ Odd (m + 1) := by
          rw [Nat.odd_add_one]
          exact not_not.mpr hoddm
        simp [putnamPat1, putnamState1, he, hEvenSucc, hnotOddSucc]
        decide

private lemma putnamState1_ne_zero (m : ℕ) : putnamState1 m ≠ 0 := by
  by_cases h : Even m <;> simp [putnamState1, h] <;> decide

private lemma putnamPat1_eq_two_iff (m : ℕ) :
    putnamPat1 m = 2 ↔ m ≠ 0 ∧ Even m := by
  by_cases h : m = 0 ∨ Odd m
  · constructor
    · intro hp
      exfalso
      simp [putnamPat1, h] at hp
    · intro hr
      rcases h with hm | hodd
      · exact (hr.1 hm).elim
      · exact ((Nat.not_even_iff_odd.mpr hodd) hr.2).elim
  · have hm0 : m ≠ 0 := by intro hm; exact h (Or.inl hm)
    have hnotOdd : ¬ Odd m := by intro ho; exact h (Or.inr ho)
    have heven : Even m := Nat.not_odd_iff_even.mp hnotOdd
    simp [putnamPat1, hm0, heven]

private lemma putnamPat1_eq_one_iff_not_two (m : ℕ) :
    putnamPat1 m = 1 ↔ putnamPat1 m ≠ 2 := by
  by_cases h : m = 0 ∨ Odd m <;> simp [putnamPat1, h]

private lemma putnamPat1_count_two (k : ℕ) :
    Fintype.card {i : Fin (2 * k + 1) // putnamPat1 (i : ℕ) = 2} = k := by
  simpa using
    Fintype.card_congr
      ((Equiv.subtypeEquiv (Equiv.refl (Fin (2 * k + 1)))
          (fun i => putnamPat1_eq_two_iff (i : ℕ))).trans (positiveEvenEquiv k))

private lemma putnamPat1_count_one (k : ℕ) :
    Fintype.card {i : Fin (2 * k + 1) // putnamPat1 (i : ℕ) = 1} = k + 1 := by
  have hnot :
      Fintype.card {i : Fin (2 * k + 1) // putnamPat1 (i : ℕ) ≠ 2} = k + 1 := by
    rw [Fintype.card_subtype_compl
      (fun i : Fin (2 * k + 1) => putnamPat1 (i : ℕ) = 2)]
    rw [putnamPat1_count_two, Fintype.card_fin]
    omega
  calc
    Fintype.card {i : Fin (2 * k + 1) // putnamPat1 (i : ℕ) = 1}
        = Fintype.card {i : Fin (2 * k + 1) // putnamPat1 (i : ℕ) ≠ 2} := by
          exact Fintype.card_congr
            (Equiv.subtypeEquiv (Equiv.refl (Fin (2 * k + 1)))
              (fun i => putnamPat1_eq_one_iff_not_two (i : ℕ)))
    _ = k + 1 := hnot

private lemma putnam_rational_identity (k : ℕ) :
    ((((3 * k).choose k * (k + 1)! * (k)! * (k)! : ℕ) : ℚ) =
      (((3 * k + 1)! : ℕ) : ℚ) * ((((k)! * (k + 1)! : ℕ) : ℚ) /
        ((((3 * k + 1) * (2 * k)! : ℕ) : ℚ)))) := by
  have hk : k ≤ 3 * k := by nlinarith
  have hchooseNat : (3 * k).choose k * (k)! * (3 * k - k)! = (3 * k)! :=
    Nat.choose_mul_factorial_mul_factorial hk
  have hsub : 3 * k - k = 2 * k := by omega
  rw [hsub] at hchooseNat
  have hchooseQ :
      (((3 * k).choose k : ℚ) * ((k)! : ℚ) * (((2 * k)! : ℕ) : ℚ) =
        (((3 * k)! : ℕ) : ℚ)) := by
    exact_mod_cast hchooseNat
  have hfacQ :
      ((((3 * k + 1)! : ℕ) : ℚ) =
        (((3 * k + 1 : ℕ) : ℚ) * (((3 * k)! : ℕ) : ℚ))) := by
    rw [show 3 * k + 1 = Nat.succ (3 * k) by omega]
    simp [Nat.factorial_succ, Nat.cast_mul]
  have hden : ((((3 * k + 1) * (2 * k)! : ℕ) : ℚ) ≠ 0) := by positivity
  have hden1 : ((((3 * k + 1 : ℕ) : ℚ)) ≠ 0) := by positivity
  have hden2 : (((((2 * k)! : ℕ) : ℚ)) ≠ 0) := by positivity
  rw [hfacQ, ← hchooseQ]
  field_simp [hden, hden1, hden2]
  push_cast
  ring_nf

private abbrev putnamZeroChoices (k : ℕ) : Finset (Finset (Fin (3 * k + 1))) :=
  Finset.powersetCard k ((Finset.univ : Finset (Fin (3 * k + 1))).erase 0)

private abbrev putnamZeroChoice (k : ℕ) :=
  {s : Finset (Fin (3 * k + 1)) // s ∈ putnamZeroChoices k}

private lemma putnamZeroChoice_card (k : ℕ) :
    Fintype.card (putnamZeroChoice k) = (3 * k).choose k := by
  rw [Fintype.card_coe, Finset.card_powersetCard]
  have hmem : (0 : Fin (3 * k + 1)) ∈ (Finset.univ : Finset (Fin (3 * k + 1))) := by
    simp
  have herase :
      ((Finset.univ : Finset (Fin (3 * k + 1))).erase 0).card = 3 * k := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_univ, Fintype.card_fin]
    omega
  rw [herase]

private def putnamNZFinset {k : ℕ} (s : putnamZeroChoice k) :
    Finset (Fin (3 * k + 1)) :=
  Finset.univ \ s.1

private lemma putnamZeroChoice_subset_erase {k : ℕ} (s : putnamZeroChoice k) :
    s.1 ⊆ (Finset.univ : Finset (Fin (3 * k + 1))).erase 0 := by
  exact (Finset.mem_powersetCard.mp s.2).1

private lemma putnamZeroChoice_val_card {k : ℕ} (s : putnamZeroChoice k) :
    s.1.card = k := by
  exact (Finset.mem_powersetCard.mp s.2).2

private lemma putnamZeroChoice_not_zero {k : ℕ} (s : putnamZeroChoice k) :
    (0 : Fin (3 * k + 1)) ∉ s.1 := by
  intro h
  have h' := putnamZeroChoice_subset_erase s h
  simp at h'

private lemma putnamNZFinset_card {k : ℕ} (s : putnamZeroChoice k) :
    (putnamNZFinset s).card = 2 * k + 1 := by
  have hsub : s.1 ⊆ (Finset.univ : Finset (Fin (3 * k + 1))) := by
    intro x hx
    simp
  have hadd :
      (putnamNZFinset s).card + s.1.card =
        (Finset.univ : Finset (Fin (3 * k + 1))).card := by
    simpa [putnamNZFinset] using Finset.card_sdiff_add_card_eq_card hsub
  rw [putnamZeroChoice_val_card s, Finset.card_univ, Fintype.card_fin] at hadd
  omega

private noncomputable def putnamNZIso {k : ℕ} (s : putnamZeroChoice k) :
    Fin (2 * k + 1) ≃o {i : Fin (3 * k + 1) // i ∈ putnamNZFinset s} :=
  (putnamNZFinset s).orderIsoOfFin (putnamNZFinset_card s)

private noncomputable def putnamForcedResidue {k : ℕ} (s : putnamZeroChoice k) :
    Fin (3 * k + 1) → Fin 3 :=
  fun i =>
    if h : i ∈ s.1 then 0
    else
      putnamPat1 (((putnamNZIso s).symm
        ⟨i, by simp [putnamNZFinset, h]⟩ : Fin (2 * k + 1)) : ℕ)

private lemma putnamForcedResidue_zero_iff {k : ℕ} (s : putnamZeroChoice k)
    (i : Fin (3 * k + 1)) :
    putnamForcedResidue s i = 0 ↔ i ∈ s.1 := by
  unfold putnamForcedResidue
  by_cases h : i ∈ s.1
  · simp [h]
  · simp [h, putnamPat1_ne_zero]

private lemma putnamForcedResidue_on_nz {k : ℕ} (s : putnamZeroChoice k)
    (r : Fin (2 * k + 1)) :
    putnamForcedResidue s ((putnamNZIso s r).1) = putnamPat1 (r : ℕ) := by
  unfold putnamForcedResidue
  have hnz : ((putnamNZIso s r).1 : Fin (3 * k + 1)) ∉ s.1 := by
    exact (Finset.mem_sdiff.mp (putnamNZIso s r).2).2
  rw [dif_neg hnz]
  exact congrArg (fun j : Fin (2 * k + 1) => putnamPat1 (j : ℕ))
    ((putnamNZIso s).symm_apply_apply r)

private noncomputable def putnamForcedResidueNZEquiv {k : ℕ} (s : putnamZeroChoice k)
    (a : Fin 3) (ha : a ≠ 0) :
    {i : Fin (3 * k + 1) // putnamForcedResidue s i = a} ≃
      {r : Fin (2 * k + 1) // putnamPat1 (r : ℕ) = a} where
  toFun i := by
    have hinz : i.1 ∈ putnamNZFinset s := by
      have hnot : (i.1 : Fin (3 * k + 1)) ∉ s.1 := by
        intro hs
        have hz : putnamForcedResidue s i.1 = 0 := (putnamForcedResidue_zero_iff s i.1).2 hs
        exact ha (i.2.symm.trans hz)
      simp [putnamNZFinset, hnot]
    let r : Fin (2 * k + 1) := (putnamNZIso s).symm ⟨i.1, hinz⟩
    refine ⟨r, ?_⟩
    have hri : ((putnamNZIso s r).1 : Fin (3 * k + 1)) = i.1 := by
      exact congrArg Subtype.val ((putnamNZIso s).apply_symm_apply ⟨i.1, hinz⟩)
    have hforce : putnamForcedResidue s i.1 = putnamPat1 (r : ℕ) := by
      simpa [hri] using putnamForcedResidue_on_nz s r
    exact hforce.symm.trans i.2
  invFun r := ⟨(putnamNZIso s r.1).1, by
    exact (putnamForcedResidue_on_nz s r.1).trans r.2⟩
  left_inv i := by
    apply Subtype.ext
    dsimp
    have hinz : i.1 ∈ putnamNZFinset s := by
      have hnot : (i.1 : Fin (3 * k + 1)) ∉ s.1 := by
        intro hs
        have hz : putnamForcedResidue s i.1 = 0 := (putnamForcedResidue_zero_iff s i.1).2 hs
        exact ha (i.2.symm.trans hz)
      simp [putnamNZFinset, hnot]
    exact congrArg Subtype.val ((putnamNZIso s).apply_symm_apply ⟨i.1, hinz⟩)
  right_inv r := by
    apply Subtype.ext
    dsimp
    exact (putnamNZIso s).symm_apply_apply r.1

private lemma putnamForcedResidue_zero_card {k : ℕ} (s : putnamZeroChoice k) :
    Fintype.card {i : Fin (3 * k + 1) // putnamForcedResidue s i = 0} = k := by
  calc
    Fintype.card {i : Fin (3 * k + 1) // putnamForcedResidue s i = 0}
        = Fintype.card {i : Fin (3 * k + 1) // i ∈ s.1} := by
          exact Fintype.card_congr
            (Equiv.subtypeEquiv (Equiv.refl (Fin (3 * k + 1)))
              (fun i => putnamForcedResidue_zero_iff s i))
    _ = k := by
      simpa [putnamZeroChoice_val_card s] using (Fintype.card_coe s.1)

private lemma putnamForcedResidue_one_card {k : ℕ} (s : putnamZeroChoice k) :
    Fintype.card {i : Fin (3 * k + 1) // putnamForcedResidue s i = 1} = k + 1 := by
  calc
    Fintype.card {i : Fin (3 * k + 1) // putnamForcedResidue s i = 1}
        = Fintype.card {r : Fin (2 * k + 1) // putnamPat1 (r : ℕ) = 1} := by
          exact Fintype.card_congr (putnamForcedResidueNZEquiv s 1 (by decide))
    _ = k + 1 := putnamPat1_count_one k

private lemma putnamForcedResidue_two_card {k : ℕ} (s : putnamZeroChoice k) :
    Fintype.card {i : Fin (3 * k + 1) // putnamForcedResidue s i = 2} = k := by
  calc
    Fintype.card {i : Fin (3 * k + 1) // putnamForcedResidue s i = 2}
        = Fintype.card {r : Fin (2 * k + 1) // putnamPat1 (r : ℕ) = 2} := by
          exact Fintype.card_congr (putnamForcedResidueNZEquiv s 2 (by decide))
    _ = k := putnamPat1_count_two k

private lemma putnamForcedResidue_cutoff_eq_pat1_filter {k : ℕ}
    (s : putnamZeroChoice k) (j : Fin (3 * k + 1)) :
    (∑ i : Fin (3 * k + 1),
      ite (i ≤ j) ((((putnamForcedResidue s i : Fin 3) : ℕ) : ZMod 3)) 0) =
      ∑ r : Fin (2 * k + 1),
        ite (((putnamNZIso s r).1 : Fin (3 * k + 1)) ≤ j)
          ((((putnamPat1 (r : ℕ) : Fin 3) : ℕ) : ZMod 3)) 0 := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_filter]
  let B : Finset (Fin (3 * k + 1)) :=
    (Finset.univ.filter (fun i : Fin (3 * k + 1) => i ≤ j)).filter
      (fun i => i ∈ putnamNZFinset s)
  have hleft :
      (∑ x ∈ Finset.univ.filter (fun i : Fin (3 * k + 1) => i ≤ j),
        ((((putnamForcedResidue s x : Fin 3) : ℕ) : ZMod 3))) =
        ∑ x ∈ B, ((((putnamForcedResidue s x : Fin 3) : ℕ) : ZMod 3)) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      simp [B] at hx ⊢
      exact hx.1
    · intro x hx hxB
      have hnotnz : x ∉ putnamNZFinset s := by
        intro hnz
        exact hxB (by simpa [B] using And.intro hx hnz)
      have hsx : x ∈ s.1 := by
        have : x ∉ Finset.univ \ s.1 := by simpa [putnamNZFinset] using hnotnz
        by_contra hxs
        exact this (by simp [hxs])
      have hz := (putnamForcedResidue_zero_iff s x).2 hsx
      simp [hz]
  rw [hleft]
  let A : Finset (Fin (2 * k + 1)) :=
    Finset.univ.filter
      (fun r : Fin (2 * k + 1) => ((putnamNZIso s r).1 : Fin (3 * k + 1)) ≤ j)
  have hbij :
      (∑ x ∈ B, ((((putnamForcedResidue s x : Fin 3) : ℕ) : ZMod 3))) =
        ∑ r ∈ A, ((((putnamPat1 (r : ℕ) : Fin 3) : ℕ) : ZMod 3)) := by
    refine Finset.sum_bij (s := B) (t := A)
      (f := fun x => ((((putnamForcedResidue s x : Fin 3) : ℕ) : ZMod 3)))
      (g := fun r => ((((putnamPat1 (r : ℕ) : Fin 3) : ℕ) : ZMod 3)))
      (fun x hx => (putnamNZIso s).symm ⟨x, by
        have hx' : x ∈ putnamNZFinset s := by simpa [B] using (Finset.mem_filter.mp hx).2
        exact hx'⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp [A, B] at hx ⊢
      have hle : x ≤ j := hx.1
      have hval :
          ((putnamNZIso s ((putnamNZIso s).symm ⟨x, by exact hx.2⟩)).1 :
            Fin (3 * k + 1)) = x := by
        exact congrArg Subtype.val ((putnamNZIso s).apply_symm_apply ⟨x, hx.2⟩)
      simpa [hval] using hle
    · intro x₁ hx₁ x₂ hx₂ h
      have hv := congrArg
        (fun r : Fin (2 * k + 1) => ((putnamNZIso s r).1 : Fin (3 * k + 1))) h
      simpa using hv
    · intro r hr
      refine ⟨(putnamNZIso s r).1, ?_, ?_⟩
      · simpa [B, A] using hr
      · simp
    · intro x hx
      have hx' : x ∈ putnamNZFinset s := by simpa [B] using (Finset.mem_filter.mp hx).2
      have hval :
          ((putnamNZIso s ((putnamNZIso s).symm ⟨x, hx'⟩)).1 : Fin (3 * k + 1)) = x := by
        exact congrArg Subtype.val ((putnamNZIso s).apply_symm_apply ⟨x, hx'⟩)
      have hon := putnamForcedResidue_on_nz s ((putnamNZIso s).symm ⟨x, hx'⟩)
      exact congrArg (fun a : Fin 3 => (((a : Fin 3) : ℕ) : ZMod 3))
        (by simpa [hval] using hon)
  rw [hbij]

private lemma putnamPrefix_eq_cutoff {L : ℕ} (q : Fin L → Fin 3) (j : Fin L) :
    putnamPrefix q j.1 j.2 =
      ∑ i : Fin L, ite (i ≤ j) ((((q i : Fin 3) : ℕ) : ZMod 3)) 0 := by
  rw [putnamPrefix]
  rw [← Finset.sum_filter]
  let B : Finset (Fin L) := Finset.univ.filter (fun b => b ≤ j)
  have hsum :
      (∑ a : Fin (j.1 + 1), ((((q ⟨a.1, by omega⟩ : Fin 3) : ℕ) : ZMod 3))) =
        ∑ b ∈ B, ((((q b : Fin 3) : ℕ) : ZMod 3)) := by
    refine Finset.sum_bij (s := (Finset.univ : Finset (Fin (j.1 + 1)))) (t := B)
      (f := fun a => ((((q ⟨a.1, by omega⟩ : Fin 3) : ℕ) : ZMod 3)))
      (g := fun b => ((((q b : Fin 3) : ℕ) : ZMod 3)))
      (fun a _ => (⟨a.1, by omega⟩ : Fin L)) ?_ ?_ ?_ ?_
    · intro a ha
      simp [B]
      exact Nat.le_of_lt_succ a.2
    · intro a₁ _ a₂ _ h
      have hv :
          ((⟨a₁.1, by omega⟩ : Fin L) : ℕ) =
            ((⟨a₂.1, by omega⟩ : Fin L) : ℕ) :=
        congrArg (fun z : Fin L => (z : ℕ)) h
      exact Fin.ext hv
    · intro b hb
      have hbj : b ≤ j := by simpa [B] using hb
      refine ⟨⟨b.1, by simpa using hbj⟩, by simp, ?_⟩
      apply Fin.ext
      rfl
    · intro a ha
      rfl
  simpa [B] using hsum

private lemma putnamPat1_order_filter_ne_zero {k : ℕ}
    (s : putnamZeroChoice k) (j : Fin (3 * k + 1)) :
    (∑ r : Fin (2 * k + 1),
      ite (((putnamNZIso s r).1 : Fin (3 * k + 1)) ≤ j)
        ((((putnamPat1 (r : ℕ) : Fin 3) : ℕ) : ZMod 3)) 0) ≠ 0 := by
  rw [← Finset.sum_filter]
  let A : Finset (Fin (2 * k + 1)) :=
    Finset.univ.filter
      (fun r : Fin (2 * k + 1) => ((putnamNZIso s r).1 : Fin (3 * k + 1)) ≤ j)
  change (∑ r ∈ A, ((((putnamPat1 (r : ℕ) : Fin 3) : ℕ) : ZMod 3))) ≠ 0
  have h0nz : (0 : Fin (3 * k + 1)) ∈ putnamNZFinset s := by
    simp [putnamNZFinset, putnamZeroChoice_not_zero s]
  have hAne : A.Nonempty := by
    refine ⟨(putnamNZIso s).symm ⟨0, h0nz⟩, ?_⟩
    have hval :
        ((putnamNZIso s ((putnamNZIso s).symm ⟨0, h0nz⟩)).1 :
          Fin (3 * k + 1)) = 0 := by
      exact congrArg Subtype.val ((putnamNZIso s).apply_symm_apply ⟨0, h0nz⟩)
    simp [A, hval]
  let m : Fin (2 * k + 1) := A.max' hAne
  have hmA : m ∈ A := by
    exact Finset.max'_mem A hAne
  have hAeq : A = Finset.univ.filter (fun r : Fin (2 * k + 1) => r ≤ m) := by
    apply Finset.ext
    intro r
    constructor
    · intro hr
      simp
      exact Finset.le_max' A r hr
    · intro hr
      have hrle_m : r ≤ m := by
        simpa using hr
      have hmle : ((putnamNZIso s m).1 : Fin (3 * k + 1)) ≤ j := by
        simpa [A] using hmA
      have hrle :
          ((putnamNZIso s r).1 : Fin (3 * k + 1)) ≤
            ((putnamNZIso s m).1 : Fin (3 * k + 1)) := by
        exact (putnamNZIso s).monotone hrle_m
      simp [A]
      exact le_trans hrle hmle
  rw [hAeq]
  rw [Finset.sum_filter]
  have hp := putnamPrefix_eq_cutoff
    (fun r : Fin (2 * k + 1) => putnamPat1 (r : ℕ)) m
  rw [← hp]
  rw [putnamPat1_prefix_state]
  exact putnamState1_ne_zero (m : ℕ)

private lemma putnamForcedResidue_good {k : ℕ} (s : putnamZeroChoice k) :
    ∀ m (hm : m < 3 * k + 1), putnamPrefix (putnamForcedResidue s) m hm ≠ 0 := by
  intro m hm
  have h := putnamPat1_order_filter_ne_zero s (⟨m, hm⟩ : Fin (3 * k + 1))
  rw [← putnamForcedResidue_cutoff_eq_pat1_filter] at h
  rw [← putnamPrefix_eq_cutoff] at h
  simpa using h

private lemma putnamCompressed_prefix_eq {k : ℕ} (q : Fin (3 * k + 1) → Fin 3)
    (s : putnamZeroChoice k) (hzero : ∀ i, q i = 0 ↔ i ∈ s.1)
    (r : Fin (2 * k + 1)) :
    putnamPrefix (fun t : Fin (2 * k + 1) => q ((putnamNZIso s t).1)) r.1 r.2 =
      putnamPrefix q ((putnamNZIso s r).1).1 ((putnamNZIso s r).1).2 := by
  rw [putnamPrefix_eq_cutoff]
  rw [putnamPrefix_eq_cutoff]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_filter]
  let j : Fin (3 * k + 1) := (putnamNZIso s r).1
  let A : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun t => t ≤ r)
  let B : Finset (Fin (3 * k + 1)) :=
    (Finset.univ.filter (fun i : Fin (3 * k + 1) => i ≤ j)).filter
      (fun i => i ∈ putnamNZFinset s)
  have hright :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (3 * k + 1) => i ≤ j),
        ((((q i : Fin 3) : ℕ) : ZMod 3))) =
        ∑ i ∈ B, ((((q i : Fin 3) : ℕ) : ZMod 3)) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      simp [B] at hx ⊢
      exact hx.1
    · intro x hx hxB
      have hnotnz : x ∉ putnamNZFinset s := by
        intro hnz
        exact hxB (by simpa [B] using And.intro hx hnz)
      have hsx : x ∈ s.1 := by
        have : x ∉ Finset.univ \ s.1 := by simpa [putnamNZFinset] using hnotnz
        by_contra hxs
        exact this (by simp [hxs])
      have hq0 : q x = 0 := (hzero x).2 hsx
      simp [hq0]
  rw [hright]
  have hbij :
      (∑ t ∈ A, ((((q ((putnamNZIso s t).1) : Fin 3) : ℕ) : ZMod 3))) =
        ∑ i ∈ B, ((((q i : Fin 3) : ℕ) : ZMod 3)) := by
    refine Finset.sum_bij (s := A) (t := B)
      (f := fun t => ((((q ((putnamNZIso s t).1) : Fin 3) : ℕ) : ZMod 3)))
      (g := fun i => ((((q i : Fin 3) : ℕ) : ZMod 3)))
      (fun t _ => ((putnamNZIso s t).1 : Fin (3 * k + 1))) ?_ ?_ ?_ ?_
    · intro t ht
      have ht_le : t ≤ r := by simpa [A] using ht
      have hle : ((putnamNZIso s t).1 : Fin (3 * k + 1)) ≤ j := by
        exact (putnamNZIso s).monotone ht_le
      simp [B, j, hle, (putnamNZIso s t).2]
    · intro t₁ ht₁ t₂ ht₂ h
      have hsub : putnamNZIso s t₁ = putnamNZIso s t₂ := by
        apply Subtype.ext
        exact h
      exact (putnamNZIso s).injective hsub
    · intro i hi
      have hinz : i ∈ putnamNZFinset s := by simpa [B] using (Finset.mem_filter.mp hi).2
      let t : Fin (2 * k + 1) := (putnamNZIso s).symm ⟨i, hinz⟩
      refine ⟨t, ?_, ?_⟩
      · have hile : i ≤ j := by simpa [B] using (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have ht_le : t ≤ r := by
          have hle_sub : putnamNZIso s t ≤ putnamNZIso s r := by
            have hval :
                ((putnamNZIso s t).1 : Fin (3 * k + 1)) ≤
                  ((putnamNZIso s r).1 : Fin (3 * k + 1)) := by
              simpa [t, j] using hile
            exact hval
          exact (putnamNZIso s).le_iff_le.mp hle_sub
        simpa [A] using ht_le
      · exact congrArg Subtype.val ((putnamNZIso s).apply_symm_apply ⟨i, hinz⟩)
    · intro t ht
      rfl
  rw [← hbij]

private noncomputable def putnamCompressedResidueNZEquiv {k : ℕ}
    (q : Fin (3 * k + 1) → Fin 3) (s : putnamZeroChoice k)
    (hzero : ∀ i, q i = 0 ↔ i ∈ s.1) (a : Fin 3) (ha : a ≠ 0) :
    {i : Fin (3 * k + 1) // q i = a} ≃
      {r : Fin (2 * k + 1) // q ((putnamNZIso s r).1) = a} where
  toFun i := by
    have hinz : i.1 ∈ putnamNZFinset s := by
      have hnot : (i.1 : Fin (3 * k + 1)) ∉ s.1 := by
        intro hs
        have hq0 : q i.1 = 0 := (hzero i.1).2 hs
        exact ha (i.2.symm.trans hq0)
      simp [putnamNZFinset, hnot]
    let r : Fin (2 * k + 1) := (putnamNZIso s).symm ⟨i.1, hinz⟩
    refine ⟨r, ?_⟩
    have hri : ((putnamNZIso s r).1 : Fin (3 * k + 1)) = i.1 := by
      exact congrArg Subtype.val ((putnamNZIso s).apply_symm_apply ⟨i.1, hinz⟩)
    simpa [hri] using i.2
  invFun r := ⟨(putnamNZIso s r.1).1, r.2⟩
  left_inv i := by
    apply Subtype.ext
    dsimp
    have hinz : i.1 ∈ putnamNZFinset s := by
      have hnot : (i.1 : Fin (3 * k + 1)) ∉ s.1 := by
        intro hs
        have hq0 : q i.1 = 0 := (hzero i.1).2 hs
        exact ha (i.2.symm.trans hq0)
      simp [putnamNZFinset, hnot]
    exact congrArg Subtype.val ((putnamNZIso s).apply_symm_apply ⟨i.1, hinz⟩)
  right_inv r := by
    apply Subtype.ext
    dsimp
    exact (putnamNZIso s).symm_apply_apply r.1

private lemma putnamResidue_forced_of_good {k : ℕ} (q : Fin (3 * k + 1) → Fin 3)
    (s : putnamZeroChoice k) (hzero : ∀ i, q i = 0 ↔ i ∈ s.1)
    (hone : Fintype.card {i : Fin (3 * k + 1) // q i = 1} = k + 1)
    (hgood : ∀ m (hm : m < 3 * k + 1), putnamPrefix q m hm ≠ 0) :
    q = putnamForcedResidue s := by
  let qnz : Fin (2 * k + 1) → Fin 3 := fun r => q ((putnamNZIso s r).1)
  have hno0 : ∀ r : Fin (2 * k + 1), qnz r ≠ 0 := by
    intro r hq
    have hzmem : ((putnamNZIso s r).1 : Fin (3 * k + 1)) ∈ s.1 := (hzero _).1 hq
    exact (Finset.mem_sdiff.mp (putnamNZIso s r).2).2 hzmem
  have hgoodNZ : ∀ m (hm : m < 2 * k + 1), putnamPrefix qnz m hm ≠ 0 := by
    intro m hm
    have horig :=
      hgood ((putnamNZIso s (⟨m, hm⟩ : Fin (2 * k + 1))).1).1
        ((putnamNZIso s (⟨m, hm⟩ : Fin (2 * k + 1))).1).2
    rw [putnamCompressed_prefix_eq q s hzero (⟨m, hm⟩ : Fin (2 * k + 1))]
    exact horig
  rcases fin3_cases (qnz 0) with hfirst0 | hfirst1 | hfirst2
  · exact (hno0 0 hfirst0).elim
  · have hforced := putnam_forced_one qnz (by omega) hno0 hgoodNZ hfirst1
    ext i
    by_cases hi : i ∈ s.1
    · have hq0 : q i = 0 := (hzero i).2 hi
      have hf0 : putnamForcedResidue s i = 0 := (putnamForcedResidue_zero_iff s i).2 hi
      rw [hq0, hf0]
    · have hinz : i ∈ putnamNZFinset s := by
        simp [putnamNZFinset, hi]
      let r : Fin (2 * k + 1) := (putnamNZIso s).symm ⟨i, hinz⟩
      have hri : ((putnamNZIso s r).1 : Fin (3 * k + 1)) = i := by
        exact congrArg Subtype.val ((putnamNZIso s).apply_symm_apply ⟨i, hinz⟩)
      have hqi : q i = putnamPat1 (r : ℕ) := by
        have hqnr := (hforced r.1 r.2).1
        simpa [qnz, hri] using hqnr
      have hfi : putnamForcedResidue s i = putnamPat1 (r : ℕ) := by
        have hon := putnamForcedResidue_on_nz s r
        simpa [hri] using hon
      rw [hqi, hfi]
  · have hforced := putnam_forced_two qnz (by omega) hno0 hgoodNZ hfirst2
    have hqNZone :
        Fintype.card {r : Fin (2 * k + 1) // qnz r = 1} = k + 1 := by
      calc
        Fintype.card {r : Fin (2 * k + 1) // qnz r = 1}
            = Fintype.card {i : Fin (3 * k + 1) // q i = 1} := by
              exact (Fintype.card_congr
                (putnamCompressedResidueNZEquiv q s hzero 1 (by decide))).symm
        _ = k + 1 := hone
    have hqNZPat2one :
        Fintype.card {r : Fin (2 * k + 1) // qnz r = 1} = k := by
      calc
        Fintype.card {r : Fin (2 * k + 1) // qnz r = 1}
            = Fintype.card {r : Fin (2 * k + 1) // putnamPat2 (r : ℕ) = 1} := by
              exact Fintype.card_congr
                (Equiv.subtypeEquiv (Equiv.refl (Fin (2 * k + 1)))
                  (fun r => by
                    have hr := (hforced r.1 r.2).1
                    change qnz r = 1 ↔ putnamPat2 (r : ℕ) = 1
                    rw [hr]))
        _ = k := putnamPat2_count_one k
    have : k + 1 = k := by
      rw [← hqNZone, hqNZPat2one]
    omega

private def fiberSigmaEquiv {α ι : Type*} (g : α → ι) :
    α ≃ Sigma (fun r : ι => {a : α // g a = r}) where
  toFun a := ⟨g a, ⟨a, rfl⟩⟩
  invFun x := x.2.1
  left_inv a := rfl
  right_inv x := by
    rcases x with ⟨r, a, ha⟩
    cases ha
    rfl

private def fiberEquivPermSubtype {α β ι : Type*} [DecidableEq ι]
    (f : β → ι) (g : α → ι) :
    {e : α ≃ β // f ∘ e = g} ≃
      (∀ r : ι, {a : α // g a = r} ≃ {b : β // f b = r}) :=
{ toFun := fun e r =>
    { toFun := fun a => ⟨e.1 a.1, by
        have h := congr_fun e.2 a.1
        exact h.trans a.2⟩
      invFun := fun b => ⟨e.1.symm b.1, by
        have h := congr_fun e.2 (e.1.symm b.1)
        have hfg : f b.1 = g (e.1.symm b.1) := by
          simpa [Function.comp_apply] using h
        exact hfg.symm.trans b.2⟩
      left_inv := by
        intro a
        apply Subtype.ext
        simp
      right_inv := by
        intro b
        apply Subtype.ext
        simp },
  invFun := fun phi =>
    let E : α ≃ β :=
      (fiberSigmaEquiv g).trans ((Equiv.sigmaCongrRight phi).trans (fiberSigmaEquiv f).symm)
    ⟨E, by
      ext a
      exact (phi (g a) ⟨a, rfl⟩).2⟩,
  left_inv := by
    intro e
    apply Subtype.ext
    ext a
    rfl,
  right_inv := by
    intro phi
    funext r
    apply Equiv.ext
    intro a
    apply Subtype.ext
    rcases a with ⟨a, ha⟩
    cases ha
    rfl }

private lemma card_equiv_comp_eq {α β ι : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq ι] [Fintype α] [Fintype β] [Fintype ι]
    (f : β → ι) (g : α → ι)
    (hcard : ∀ r : ι, Fintype.card {a : α // g a = r} =
      Fintype.card {b : β // f b = r}) :
    Fintype.card {e : α ≃ β // f ∘ e = g} =
      ∏ r : ι, (Fintype.card {a : α // g a = r})! := by
  rw [Fintype.card_congr (fiberEquivPermSubtype f g)]
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl ?_
  intro r hr
  exact Fintype.card_equiv (Fintype.equivOfCardEq (hcard r))

private def putnamLabelResidue {n : ℕ} (a : Fin n) : Fin 3 :=
  ⟨((a : ℕ) + 1) % 3, Nat.mod_lt _ (by decide)⟩

private lemma putnamLabelResidue_cast {n : ℕ} (a : Fin n) :
    ((((putnamLabelResidue a : Fin 3) : ℕ) : ZMod 3) =
      (putnamVal n a : ZMod 3)) := by
  norm_num [putnamLabelResidue, putnamVal]

private lemma putnamFromPerm_prefix_cast {n : ℕ} (e : Equiv.Perm (Fin n)) (j : Fin n) :
    (((∑ i : Fin n, ite (i ≤ j) (putnamFromPerm e i) 0 : ℤ) : ZMod 3) =
      ∑ i : Fin n, ite (i ≤ j)
        ((((putnamLabelResidue (e i) : Fin 3) : ℕ) : ZMod 3)) 0) := by
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hij : i ≤ j
  · simp [hij, putnamFromPerm, putnamLabelResidue_cast]
  · simp [hij]

private lemma putnamGoodPerm_iff_residue {k : ℕ} (e : Equiv.Perm (Fin (3 * k + 1))) :
    (¬∃ j : Fin (3 * k + 1),
      3 ∣ ∑ i : Fin (3 * k + 1), ite (i ≤ j) (putnamFromPerm e i) 0) ↔
      ∀ m (hm : m < 3 * k + 1),
        putnamPrefix (fun i : Fin (3 * k + 1) => putnamLabelResidue (e i)) m hm ≠ 0 := by
  constructor
  · intro h m hm hp
    apply h
    refine ⟨⟨m, hm⟩, ?_⟩
    let z : ℤ := ∑ i : Fin (3 * k + 1), ite (i ≤ (⟨m, hm⟩ : Fin (3 * k + 1)))
      (putnamFromPerm e i) 0
    have hzcast : ((z : ℤ) : ZMod 3) = 0 := by
      dsimp [z]
      rw [putnamFromPerm_prefix_cast, ← putnamPrefix_eq_cutoff]
      exact hp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp hzcast
  · intro h
    rintro ⟨j, hdiv⟩
    let z : ℤ := ∑ i : Fin (3 * k + 1), ite (i ≤ j) (putnamFromPerm e i) 0
    have hzcast : ((z : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mpr hdiv
    have hp : putnamPrefix (fun i : Fin (3 * k + 1) => putnamLabelResidue (e i)) j.1 j.2 = 0 := by
      rw [putnamPrefix_eq_cutoff]
      rw [← putnamFromPerm_prefix_cast]
      exact hzcast
    exact h j.1 j.2 hp

private def labelResidueZeroEquiv (k : ℕ) :
    {a : Fin (3 * k + 1) // putnamLabelResidue a = 0} ≃ Fin k where
  toFun a := ⟨((a.1 : ℕ) + 1) / 3 - 1, by
    have ha := a.1.2
    have hp : ((a.1 : ℕ) + 1) % 3 = 0 := by
      simpa [putnamLabelResidue] using congrArg Fin.val a.2
    have hdiv := Nat.div_add_mod ((a.1 : ℕ) + 1) 3
    have hpos : 0 < ((a.1 : ℕ) + 1) / 3 := by omega
    have hle : ((a.1 : ℕ) + 1) / 3 ≤ k := by
      rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 3)]
      omega
    omega⟩
  invFun r := ⟨⟨3 * (r.1 + 1) - 1, by have hr := r.2; omega⟩, by
    apply Fin.ext
    dsimp [putnamLabelResidue]
    have : 3 * (r.1 + 1) - 1 + 1 = 3 * (r.1 + 1) := by omega
    rw [this]
    omega⟩
  left_inv a := by
    apply Subtype.ext
    apply Fin.ext
    dsimp
    have hp : ((a.1 : ℕ) + 1) % 3 = 0 := by
      simpa [putnamLabelResidue] using congrArg Fin.val a.2
    have hdiv := Nat.div_add_mod ((a.1 : ℕ) + 1) 3
    have hpos : 0 < ((a.1 : ℕ) + 1) / 3 := by omega
    omega
  right_inv r := by
    apply Fin.ext
    dsimp
    have hcalc : (3 * (r.1 + 1) - 1 + 1) = 3 * (r.1 + 1) := by omega
    rw [hcalc]
    have hdiv : (3 * (r.1 + 1)) / 3 = r.1 + 1 := by
      rw [Nat.mul_div_right _ (by decide : 0 < 3)]
    rw [hdiv]
    rw [Nat.add_sub_cancel]

private def labelResidueOneEquiv (k : ℕ) :
    {a : Fin (3 * k + 1) // putnamLabelResidue a = 1} ≃ Fin (k + 1) where
  toFun a := ⟨(a.1 : ℕ) / 3, by
    have ha := a.1.2
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 3)]
    omega⟩
  invFun r := ⟨⟨3 * (r : ℕ), by have hr := r.2; omega⟩, by
    apply Fin.ext
    dsimp [putnamLabelResidue]
    omega⟩
  left_inv a := by
    apply Subtype.ext
    apply Fin.ext
    dsimp
    have hp : ((a.1 : ℕ) + 1) % 3 = 1 := by
      simpa [putnamLabelResidue] using congrArg Fin.val a.2
    have hmod : (a.1 : ℕ) % 3 = 0 := by omega
    have hdiv := Nat.div_add_mod (a.1 : ℕ) 3
    omega
  right_inv r := by
    apply Fin.ext
    dsimp
    rw [Nat.mul_div_right _ (by decide : 0 < 3)]

private def labelResidueTwoEquiv (k : ℕ) :
    {a : Fin (3 * k + 1) // putnamLabelResidue a = 2} ≃ Fin k where
  toFun a := ⟨(a.1 : ℕ) / 3, by
    have ha := a.1.2
    have hp : ((a.1 : ℕ) + 1) % 3 = 2 := by
      simpa [putnamLabelResidue] using congrArg Fin.val a.2
    have hmod : (a.1 : ℕ) % 3 = 1 := by omega
    have hdiv := Nat.div_add_mod (a.1 : ℕ) 3
    omega⟩
  invFun r := ⟨⟨3 * (r : ℕ) + 1, by have hr := r.2; omega⟩, by
    apply Fin.ext
    dsimp [putnamLabelResidue]
    omega⟩
  left_inv a := by
    apply Subtype.ext
    apply Fin.ext
    dsimp
    have hp : ((a.1 : ℕ) + 1) % 3 = 2 := by
      simpa [putnamLabelResidue] using congrArg Fin.val a.2
    have hmod : (a.1 : ℕ) % 3 = 1 := by omega
    have hdiv := Nat.div_add_mod (a.1 : ℕ) 3
    omega
  right_inv r := by
    apply Fin.ext
    dsimp
    rw [show 3 * (r : ℕ) + 1 = 1 + (r : ℕ) * 3 by omega]
    rw [Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
    norm_num

private lemma labelResidueZero_card (k : ℕ) :
    Fintype.card {a : Fin (3 * k + 1) // putnamLabelResidue a = 0} = k := by
  simpa using Fintype.card_congr (labelResidueZeroEquiv k)

private lemma labelResidueOne_card (k : ℕ) :
    Fintype.card {a : Fin (3 * k + 1) // putnamLabelResidue a = 1} = k + 1 := by
  simpa using Fintype.card_congr (labelResidueOneEquiv k)

private lemma labelResidueTwo_card (k : ℕ) :
    Fintype.card {a : Fin (3 * k + 1) // putnamLabelResidue a = 2} = k := by
  simpa using Fintype.card_congr (labelResidueTwoEquiv k)

private def putnamGoodPermSet (k : ℕ) : Set (Equiv.Perm (Fin (3 * k + 1))) :=
  {e | ¬∃ j : Fin (3 * k + 1),
    3 ∣ ∑ i : Fin (3 * k + 1), ite (i ≤ j) (putnamFromPerm e i) 0}

private lemma putnamPermResidue_zero_card {k : ℕ} (e : Equiv.Perm (Fin (3 * k + 1))) :
    Fintype.card {i : Fin (3 * k + 1) // putnamLabelResidue (e i) = 0} = k := by
  calc
    Fintype.card {i : Fin (3 * k + 1) // putnamLabelResidue (e i) = 0}
        = Fintype.card {a : Fin (3 * k + 1) // putnamLabelResidue a = 0} := by
          exact Fintype.card_congr
            (Equiv.subtypeEquiv e (fun i => Iff.rfl))
    _ = k := labelResidueZero_card k

private lemma putnamPermResidue_one_card {k : ℕ} (e : Equiv.Perm (Fin (3 * k + 1))) :
    Fintype.card {i : Fin (3 * k + 1) // putnamLabelResidue (e i) = 1} = k + 1 := by
  calc
    Fintype.card {i : Fin (3 * k + 1) // putnamLabelResidue (e i) = 1}
        = Fintype.card {a : Fin (3 * k + 1) // putnamLabelResidue a = 1} := by
          exact Fintype.card_congr
            (Equiv.subtypeEquiv e (fun i => Iff.rfl))
    _ = k + 1 := labelResidueOne_card k

private def putnamZeroChoiceOfGoodPerm {k : ℕ} (e : Equiv.Perm (Fin (3 * k + 1)))
    (hgood : e ∈ putnamGoodPermSet k) : putnamZeroChoice k :=
  ⟨Finset.univ.filter (fun i : Fin (3 * k + 1) => putnamLabelResidue (e i) = 0), by
    rw [Finset.mem_powersetCard]
    constructor
    · intro i hi
      rw [Finset.mem_erase]
      constructor
      · intro hi0
        have hresgood := (putnamGoodPerm_iff_residue e).1 hgood
        have hq0 : putnamLabelResidue (e (0 : Fin (3 * k + 1))) = 0 := by
          simpa [hi0] using (Finset.mem_filter.mp hi).2
        have hp :
            putnamPrefix (fun i : Fin (3 * k + 1) => putnamLabelResidue (e i)) 0
              (by omega : 0 < 3 * k + 1) = 0 := by
          simp [putnamPrefix, hq0]
        exact (hresgood 0 (by omega) hp).elim
      · simp
    · rw [← Fintype.card_subtype
        (fun i : Fin (3 * k + 1) => putnamLabelResidue (e i) = 0)]
      exact putnamPermResidue_zero_card e⟩

private abbrev putnamGoodData (k : ℕ) :=
  Sigma (fun s : putnamZeroChoice k =>
    {e : Equiv.Perm (Fin (3 * k + 1)) //
      putnamLabelResidue ∘ e = putnamForcedResidue s})

private lemma putnamForcedFiber_card {k : ℕ} (s : putnamZeroChoice k) :
    Fintype.card {e : Equiv.Perm (Fin (3 * k + 1)) //
      putnamLabelResidue ∘ e = putnamForcedResidue s} =
      (k + 1)! * (k)! * (k)! := by
  rw [card_equiv_comp_eq]
  · rw [Fin.prod_univ_three]
    simp [putnamForcedResidue_zero_card, putnamForcedResidue_one_card,
      putnamForcedResidue_two_card]
    left
    ac_rfl
  · intro r
    fin_cases r <;>
      simp [putnamForcedResidue_zero_card, putnamForcedResidue_one_card,
        putnamForcedResidue_two_card, labelResidueZero_card, labelResidueOne_card,
        labelResidueTwo_card]

private lemma putnamGoodData_card (k : ℕ) :
    Fintype.card (putnamGoodData k) = (3 * k).choose k * (k + 1)! * (k)! * (k)! := by
  rw [Fintype.card_sigma]
  have hconst :
      (∑ s : putnamZeroChoice k,
        Fintype.card {e : Equiv.Perm (Fin (3 * k + 1)) //
          putnamLabelResidue ∘ e = putnamForcedResidue s}) =
        ∑ _s : putnamZeroChoice k, ((k + 1)! * (k)! * (k)!) := by
    refine Finset.sum_congr rfl ?_
    intro s hs
    exact putnamForcedFiber_card s
  rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, putnamZeroChoice_card]
  simp
  ring

private lemma putnamGoodPermSet_ncard (k : ℕ) :
    (putnamGoodPermSet k).ncard = (3 * k).choose k * (k + 1)! * (k)! * (k)! := by
  classical
  have hcongr :
      (Set.univ : Set (putnamGoodData k)).ncard = (putnamGoodPermSet k).ncard := by
    refine Set.ncard_congr (fun d _ => d.2.1) ?_ ?_ ?_
    · intro d hd
      rcases d with ⟨s, e, hres⟩
      have hresgood :
          ∀ m (hm : m < 3 * k + 1),
            putnamPrefix (fun i : Fin (3 * k + 1) => putnamLabelResidue (e i)) m hm ≠ 0 := by
        intro m hm
        change putnamPrefix (putnamLabelResidue ∘ e) m hm ≠ 0
        rw [hres]
        exact putnamForcedResidue_good s m hm
      exact (putnamGoodPerm_iff_residue e).2 hresgood
    · intro d₁ d₂ hd₁ hd₂ heq
      rcases d₁ with ⟨s₁, e₁, hres₁⟩
      rcases d₂ with ⟨s₂, e₂, hres₂⟩
      dsimp at heq
      subst e₂
      have hs : s₁ = s₂ := by
        apply Subtype.ext
        ext i
        have h₁ := congr_fun hres₁ i
        have h₂ := congr_fun hres₂ i
        constructor
        · intro hi
          have hz : putnamLabelResidue (e₁ i) = 0 := by
            change (putnamLabelResidue ∘ e₁) i = 0
            rw [h₁, (putnamForcedResidue_zero_iff s₁ i).2 hi]
          have hfz : putnamForcedResidue s₂ i = 0 := by
            rw [← h₂]
            exact hz
          exact (putnamForcedResidue_zero_iff s₂ i).1 hfz
        · intro hi
          have hz : putnamLabelResidue (e₁ i) = 0 := by
            change (putnamLabelResidue ∘ e₁) i = 0
            rw [h₂, (putnamForcedResidue_zero_iff s₂ i).2 hi]
          have hfz : putnamForcedResidue s₁ i = 0 := by
            rw [← h₁]
            exact hz
          exact (putnamForcedResidue_zero_iff s₁ i).1 hfz
      subst s₂
      rfl
    · intro e hegood
      let s := putnamZeroChoiceOfGoodPerm e hegood
      have hzero :
          ∀ i : Fin (3 * k + 1), putnamLabelResidue (e i) = 0 ↔ i ∈ s.1 := by
        intro i
        simp [s, putnamZeroChoiceOfGoodPerm]
      have hresgood := (putnamGoodPerm_iff_residue e).1 hegood
      have hforced :
          (fun i : Fin (3 * k + 1) => putnamLabelResidue (e i)) = putnamForcedResidue s :=
        putnamResidue_forced_of_good
          (fun i : Fin (3 * k + 1) => putnamLabelResidue (e i)) s hzero
          (putnamPermResidue_one_card e) hresgood
      refine ⟨⟨s, ⟨e, hforced⟩⟩, by trivial, rfl⟩
  rw [← hcongr]
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, putnamGoodData_card]

-- fun k ↦ (k)! * (k + 1)! / ((3 * k + 1) * (2 * k)!)
/--
Let $k$ be a positive integer. Suppose that the integers $1, 2, 3, \dots, 3k+1$ are written down in random order. What is the probability that at no time during this process, the sum of the integers that have been written up to that time is a positive integer divisible by $3$? Your answer should be in closed form, but may include factorials.
-/
theorem putnam_2007_a3
(k : ℕ)
(kpos : k > 0)
(perms : Set (Fin (3 * k + 1) → ℤ))
(goodperms : Set (Fin (3 * k + 1) → ℤ))
(hgoodperms : goodperms = {f ∈ perms | ¬∃ j : Fin (3 * k + 1), 3 ∣ ∑ i : Fin (3 * k + 1), ite (i ≤ j) (f i) 0})
(hperms : perms = {f : Fin (3 * k + 1) → ℤ | ∀ y ∈ Icc 1 (3 * k + 1), ∃! x : Fin (3 * k + 1), f x = y})
: (goodperms.ncard = perms.ncard * (((fun k ↦ (k)! * (k + 1)! / ((3 * k + 1) * (2 * k)!)) : ℕ → ℚ ) k)) := by
  classical
  have hperms_card : perms.ncard = (3 * k + 1)! := by
    rw [hperms, putnam_permPredicate_nat_eq_range]
    rw [Set.ncard_range_of_injective (putnamFromPerm_injective (3 * k + 1))]
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hgood_card :
      goodperms.ncard = (3 * k).choose k * (k + 1)! * (k)! * (k)! := by
    have hgood_eq_image :
        goodperms = putnamFromPerm '' putnamGoodPermSet k := by
      rw [hgoodperms, hperms, putnam_permPredicate_nat_eq_range]
      ext f
      constructor
      · rintro ⟨⟨e, rfl⟩, hgood⟩
        exact ⟨e, hgood, rfl⟩
      · rintro ⟨e, hgood, rfl⟩
        exact ⟨⟨e, rfl⟩, hgood⟩
    rw [hgood_eq_image]
    rw [Set.ncard_image_of_injective _ (putnamFromPerm_injective (3 * k + 1))]
    exact putnamGoodPermSet_ncard k
  rw [hgood_card, hperms_card]
  simpa [Nat.cast_mul] using putnam_rational_identity k
