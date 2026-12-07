import Mathlib

open Polynomial

set_option maxHeartbeats 1200000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

private lemma putnamB4_sorted_mid_eq
    {a b c o0 o1 o2 : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ho0 : o0 < o1) (ho1 : o1 < o2)
    (hset : ({o0, o1, o2} : Set ℝ) = {a, b, c})
    (hmid : 2 * b = a + c) : o1 - o0 = o2 - o1 := by
  have ha : a = o0 ∨ a = o1 ∨ a = o2 := by
    have : a ∈ ({o0, o1, o2} : Set ℝ) := by
      rw [hset]
      simp
    simpa using this
  have hb : b = o0 ∨ b = o1 ∨ b = o2 := by
    have : b ∈ ({o0, o1, o2} : Set ℝ) := by
      rw [hset]
      simp
    simpa using this
  have hc : c = o0 ∨ c = o1 ∨ c = o2 := by
    have : c ∈ ({o0, o1, o2} : Set ℝ) := by
      rw [hset]
      simp
    simpa using this
  rcases ha with rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl <;> first | linarith | contradiction

private lemma putnamB4_ap3_midpoint
    {ap3 : ℝ → ℝ → ℝ → Prop}
    (hap3 : ∀ x0 x1 x2, ap3 x0 x1 x2 ↔ ∀ o0 o1 o2 : ℝ,
      (o0 < o1 ∧ o1 < o2 ∧ ({o0, o1, o2} : Set ℝ) = {x0, x1, x2}) →
        (o1 - o0 = o2 - o1))
    {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : ap3 a b c) :
    2 * b = a + c ∨ 2 * a = b + c ∨ 2 * c = a + b := by
  have hprop := (hap3 a b c).mp h
  rcases lt_or_gt_of_ne hab with hablt | hbalt
  · rcases lt_or_gt_of_ne hbc with hbclt | hcb
    · left
      have hdiff := hprop a b c ⟨hablt, hbclt, rfl⟩
      linarith
    · rcases lt_or_gt_of_ne hac with haclt | hca
      · right; right
        have heqset : ({a, c, b} : Set ℝ) = {a, b, c} := by
          ext y; simp; tauto
        have hdiff := hprop a c b ⟨haclt, hcb, heqset⟩
        linarith
      · right; left
        have heqset : ({c, a, b} : Set ℝ) = {a, b, c} := by
          ext y; simp; tauto
        have hdiff := hprop c a b ⟨hca, hablt, heqset⟩
        linarith
  · rcases lt_or_gt_of_ne hac with haclt | hca
    · right; left
      have heqset : ({b, a, c} : Set ℝ) = {a, b, c} := by
        ext y; simp; tauto
      have hdiff := hprop b a c ⟨hbalt, haclt, heqset⟩
      linarith
    · rcases lt_or_gt_of_ne hbc with hbclt | hcb
      · right; right
        have heqset : ({b, c, a} : Set ℝ) = {a, b, c} := by
          ext y; simp; tauto
        have hdiff := hprop b c a ⟨hbclt, hca, heqset⟩
        linarith
      · left
        have heqset : ({c, b, a} : Set ℝ) = {a, b, c} := by
          ext y; simp; tauto
        have hdiff := hprop c b a ⟨hcb, hbalt, heqset⟩
        linarith

private lemma putnamB4_ap3_of_midpoint
    {ap3 : ℝ → ℝ → ℝ → Prop}
    (hap3 : ∀ x0 x1 x2, ap3 x0 x1 x2 ↔ ∀ o0 o1 o2 : ℝ,
      (o0 < o1 ∧ o1 < o2 ∧ ({o0, o1, o2} : Set ℝ) = {x0, x1, x2}) →
        (o1 - o0 = o2 - o1))
    {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmid : 2 * b = a + c ∨ 2 * a = b + c ∨ 2 * c = a + b) :
    ap3 a b c := by
  refine (hap3 a b c).mpr ?_
  intro o0 o1 o2 ho
  rcases ho with ⟨ho0, ho1, hset⟩
  rcases hmid with hb | ha | hc
  · exact putnamB4_sorted_mid_eq hab hac hbc ho0 ho1 hset hb
  · have hset' : ({o0, o1, o2} : Set ℝ) = {b, a, c} := by
      rw [hset]
      ext y; simp; tauto
    exact putnamB4_sorted_mid_eq hab.symm hbc hac ho0 ho1 hset' ha
  · have hset' : ({o0, o1, o2} : Set ℝ) = {a, c, b} := by
      rw [hset]
      ext y; simp; tauto
    exact putnamB4_sorted_mid_eq hac hab hbc.symm ho0 ho1 hset' hc

private lemma putnamB4_ne_mod_add_one {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) :
    i ≠ (i + 1) % n := by
  by_cases h : i + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have hi' : i + 1 = n := by omega
    rw [hi', Nat.mod_self]
    omega

private lemma putnamB4_ne_mod_add_two {n i : ℕ} (hn : 3 ≤ n) (hi : i < n) :
    i ≠ (i + 2) % n := by
  by_cases h2 : i + 2 < n
  · rw [Nat.mod_eq_of_lt h2]
    omega
  · by_cases h1 : i + 1 < n
    · have hi2 : i + 2 = n := by omega
      rw [hi2, Nat.mod_self]
      omega
    · have hi1 : i + 1 = n := by omega
      have hmod : (i + 2) % n = 1 := by
        rw [show i + 2 = n + 1 by omega, Nat.add_mod, Nat.mod_self]
        simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [hmod]
      omega

private lemma putnamB4_mod_add_one_ne_add_two {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) :
    (i + 1) % n ≠ (i + 2) % n := by
  by_cases h2 : i + 2 < n
  · rw [Nat.mod_eq_of_lt (by omega : i + 1 < n), Nat.mod_eq_of_lt h2]
    omega
  · by_cases h1 : i + 1 < n
    · have hi2 : i + 2 = n := by omega
      rw [Nat.mod_eq_of_lt h1, hi2, Nat.mod_self]
      omega
    · have hi1 : i + 1 = n := by omega
      have hmod2 : (i + 2) % n = 1 := by
        rw [show i + 2 = n + 1 by omega, Nat.add_mod, Nat.mod_self]
        simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [hi1, Nat.mod_self, hmod2]
      norm_num

private lemma putnamB4_cyclic_sum_diffs {n : ℕ} [NeZero n] (x : ℕ → ℝ) :
    (∑ i : Fin n, (x ((i.1 + 1) % n) - x i.1)) = 0 := by
  have hshift : (∑ i : Fin n, x ((i.1 + 1) % n)) = ∑ i : Fin n, x i.1 := by
    have h : (∑ i : Fin n, (fun j : Fin n => x j.1) (i + 1)) =
        ∑ i : Fin n, (fun j : Fin n => x j.1) i := by
      simpa using (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun j : Fin n => x j.1))
    simpa [Fin.val_add, Nat.add_mod] using h
  rw [Finset.sum_sub_distrib, hshift, sub_self]

private def putnamB4Inv (d0 y : ℝ) : Prop :=
  ∃ k : ℤ, ∃ e : ℕ,
    (2 : ℝ) ^ e * y = (((3 * k + (2 : ℤ) ^ e : ℤ) : ℝ) * d0)

private lemma putnamB4_inv_self (d0 : ℝ) : putnamB4Inv d0 d0 := by
  refine ⟨0, 0, ?_⟩
  norm_num

private lemma putnamB4_inv_step {d0 y z : ℝ} (hy : putnamB4Inv d0 y)
    (hrel : z = y ∨ z = -2 * y ∨ y = -2 * z) : putnamB4Inv d0 z := by
  rcases hy with ⟨k, e, heq⟩
  rcases hrel with rfl | hz | hyz
  · exact ⟨k, e, heq⟩
  · subst z
    refine ⟨-4 * k - (2 : ℤ) ^ (e + 1), e + 1, ?_⟩
    calc
      (2 : ℝ) ^ (e + 1) * (-2 * y) = -4 * ((2 : ℝ) ^ e * y) := by
        rw [pow_succ]
        ring
      _ = -4 * ((((3 * k + (2 : ℤ) ^ e : ℤ) : ℝ) * d0)) := by rw [heq]
      _ = (((3 * (-4 * k - (2 : ℤ) ^ (e + 1)) + (2 : ℤ) ^ (e + 1) : ℤ) : ℝ) * d0) := by
        rw [pow_succ]
        norm_num [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_pow]
        ring
  · refine ⟨-k - (2 : ℤ) ^ e, e + 1, ?_⟩
    calc
      (2 : ℝ) ^ (e + 1) * z = -((2 : ℝ) ^ e * y) := by
        rw [pow_succ, hyz]
        ring
      _ = -((((3 * k + (2 : ℤ) ^ e : ℤ) : ℝ) * d0)) := by rw [heq]
      _ = (((3 * (-k - (2 : ℤ) ^ e) + (2 : ℤ) ^ (e + 1) : ℤ) : ℝ) * d0) := by
        rw [pow_succ]
        norm_num [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_pow]
        ring

private lemma putnamB4_inv_path {n : ℕ} [NeZero n] (d : Fin n → ℝ)
    (hrel : ∀ i : Fin n, d (i + 1) = d i ∨ d (i + 1) = -2 * d i ∨ d i = -2 * d (i + 1)) :
    ∀ i : Fin n, putnamB4Inv (d 0) (d i) := by
  intro i
  have hinv_nat : ∀ k (hk : k < n), putnamB4Inv (d 0) (d ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
        intro hk
        simpa using putnamB4_inv_self (d 0)
    | succ k ih =>
        intro hks
        have hk : k < n := by omega
        have hprev := ih hk
        have hstep := putnamB4_inv_step hprev (hrel ⟨k, hk⟩)
        have hfin : ((⟨k, hk⟩ : Fin n) + 1) = (⟨k + 1, hks⟩ : Fin n) := by
          apply Fin.ext
          simp [Fin.val_add, Nat.mod_eq_of_lt hks]
        simpa [hfin] using hstep
  exact hinv_nat i.1 i.2

private lemma putnamB4_three_dvd_of_inv_sum {n : ℕ} [NeZero n] (d : Fin n → ℝ)
    (hd0 : d 0 ≠ 0) (hinv : ∀ i : Fin n, putnamB4Inv (d 0) (d i))
    (hsum : ∑ i : Fin n, d i = 0) : 3 ∣ n := by
  classical
  let p : Fin n → ℤ × ℕ := fun i =>
    ⟨Classical.choose (hinv i), Classical.choose (Classical.choose_spec (hinv i))⟩
  have hp : ∀ i : Fin n,
      (2 : ℝ) ^ (p i).2 * d i =
        (((3 * (p i).1 + (2 : ℤ) ^ (p i).2 : ℤ) : ℝ) * d 0) := by
    intro i
    dsimp [p]
    exact Classical.choose_spec (Classical.choose_spec (hinv i))
  let E : ℕ := ∑ i : Fin n, (p i).2
  have hEge : ∀ i : Fin n, (p i).2 ≤ E := by
    intro i
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (p j).2) (Finset.mem_univ i)
  let S : ℤ := ∑ i : Fin n,
    (3 * (p i).1 + (2 : ℤ) ^ (p i).2) * (2 : ℤ) ^ (E - (p i).2)
  have hscale : ∀ i : Fin n,
      (2 : ℝ) ^ E * d i =
        (((((3 * (p i).1 + (2 : ℤ) ^ (p i).2) *
          (2 : ℤ) ^ (E - (p i).2) : ℤ) : ℝ)) * d 0) := by
    intro i
    have hpow : (2 : ℝ) ^ E = (2 : ℝ) ^ (E - (p i).2) * (2 : ℝ) ^ (p i).2 := by
      rw [← pow_add, Nat.sub_add_cancel (hEge i)]
    calc
      (2 : ℝ) ^ E * d i =
          (2 : ℝ) ^ (E - (p i).2) * ((2 : ℝ) ^ (p i).2 * d i) := by
        rw [hpow]
        ring
      _ = (2 : ℝ) ^ (E - (p i).2) *
          ((((3 * (p i).1 + (2 : ℤ) ^ (p i).2 : ℤ) : ℝ) * d 0)) := by
        rw [hp i]
      _ = (((((3 * (p i).1 + (2 : ℤ) ^ (p i).2) *
          (2 : ℤ) ^ (E - (p i).2) : ℤ) : ℝ)) * d 0) := by
        norm_num [Int.cast_mul, Int.cast_add, Int.cast_pow]
        ring
  have hrealS : ((S : ℤ) : ℝ) * d 0 = 0 := by
    calc
      ((S : ℤ) : ℝ) * d 0 =
          ∑ i : Fin n, (((((3 * (p i).1 + (2 : ℤ) ^ (p i).2) *
              (2 : ℤ) ^ (E - (p i).2) : ℤ) : ℝ)) * d 0) := by
        simp [S, Finset.sum_mul]
      _ = ∑ i : Fin n, (2 : ℝ) ^ E * d i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hscale i).symm
      _ = (2 : ℝ) ^ E * ∑ i : Fin n, d i := by
        rw [Finset.mul_sum]
      _ = 0 := by simp [hsum]
  have hSzero : S = 0 := by
    have hcast : ((S : ℤ) : ℝ) = 0 := by
      rcases mul_eq_zero.mp hrealS with hs | hd
      · exact hs
      · exact False.elim (hd0 hd)
    exact Int.cast_eq_zero.mp hcast
  have hSmod : (S : ZMod 3) = (n : ZMod 3) * (2 : ZMod 3) ^ E := by
    simp only [S, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_pow]
    have hthree : (3 : ZMod 3) = 0 := CharP.cast_eq_zero (ZMod 3) 3
    simp only [hthree, zero_mul, zero_add]
    calc
      (∑ x : Fin n, (2 : ZMod 3) ^ (p x).2 * (2 : ZMod 3) ^ (E - (p x).2)) =
          ∑ x : Fin n, (2 : ZMod 3) ^ E := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← pow_add, Nat.add_sub_of_le (hEge i)]
      _ = (n : ZMod 3) * (2 : ZMod 3) ^ E := by simp [Fintype.card_fin]
  have hprod : (n : ZMod 3) * (2 : ZMod 3) ^ E = 0 := by
    simpa [hSzero] using hSmod.symm
  have hncast : (n : ZMod 3) = 0 := by
    have hpow : (2 : ZMod 3) ^ E ≠ 0 := pow_ne_zero E (by decide)
    exact (mul_eq_zero.mp hprod).resolve_right hpow
  exact (ZMod.natCast_eq_zero_iff n 3).mp hncast

private lemma putnamB4_no_six
    (ap3 : ℝ → ℝ → ℝ → Prop)
    (xprog : (ℕ → ℝ) → Prop)
    (hap3 : ∀ x0 x1 x2, ap3 x0 x1 x2 ↔ ∀ o0 o1 o2 : ℝ,
      (o0 < o1 ∧ o1 < o2 ∧ ({o0, o1, o2} : Set ℝ) = {x0, x1, x2}) →
        (o1 - o0 = o2 - o1))
    (hxprog : ∀ x, xprog x ↔
      ((∀ i j : Fin 6, i.1 ≠ j.1 → x i.1 ≠ x j.1) ∧
        (∀ i : Fin 6, ap3 (x i.1) (x ((i.1 + 1) % 6)) (x ((i.1 + 2) % 6))))) :
    ¬ ∃ x, xprog x := by
  rintro ⟨x, hx⟩
  rcases (hxprog x).mp hx with ⟨hd, ha⟩
  have h01 : x 0 ≠ x 1 := by simpa using hd ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (by norm_num)
  have h02 : x 0 ≠ x 2 := by simpa using hd ⟨0, by norm_num⟩ ⟨2, by norm_num⟩ (by norm_num)
  have h03 : x 0 ≠ x 3 := by simpa using hd ⟨0, by norm_num⟩ ⟨3, by norm_num⟩ (by norm_num)
  have h04 : x 0 ≠ x 4 := by simpa using hd ⟨0, by norm_num⟩ ⟨4, by norm_num⟩ (by norm_num)
  have h05 : x 0 ≠ x 5 := by simpa using hd ⟨0, by norm_num⟩ ⟨5, by norm_num⟩ (by norm_num)
  have h12 : x 1 ≠ x 2 := by simpa using hd ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ (by norm_num)
  have h13 : x 1 ≠ x 3 := by simpa using hd ⟨1, by norm_num⟩ ⟨3, by norm_num⟩ (by norm_num)
  have h14 : x 1 ≠ x 4 := by simpa using hd ⟨1, by norm_num⟩ ⟨4, by norm_num⟩ (by norm_num)
  have h15 : x 1 ≠ x 5 := by simpa using hd ⟨1, by norm_num⟩ ⟨5, by norm_num⟩ (by norm_num)
  have h23 : x 2 ≠ x 3 := by simpa using hd ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ (by norm_num)
  have h24 : x 2 ≠ x 4 := by simpa using hd ⟨2, by norm_num⟩ ⟨4, by norm_num⟩ (by norm_num)
  have h25 : x 2 ≠ x 5 := by simpa using hd ⟨2, by norm_num⟩ ⟨5, by norm_num⟩ (by norm_num)
  have h34 : x 3 ≠ x 4 := by simpa using hd ⟨3, by norm_num⟩ ⟨4, by norm_num⟩ (by norm_num)
  have h35 : x 3 ≠ x 5 := by simpa using hd ⟨3, by norm_num⟩ ⟨5, by norm_num⟩ (by norm_num)
  have h45 : x 4 ≠ x 5 := by simpa using hd ⟨4, by norm_num⟩ ⟨5, by norm_num⟩ (by norm_num)
  have h012 := putnamB4_ap3_midpoint hap3 h01 h02 h12 (by simpa using ha ⟨0, by norm_num⟩)
  have h123 := putnamB4_ap3_midpoint hap3 h12 h13 h23 (by simpa using ha ⟨1, by norm_num⟩)
  have h234 := putnamB4_ap3_midpoint hap3 h23 h24 h34 (by simpa using ha ⟨2, by norm_num⟩)
  have h345 := putnamB4_ap3_midpoint hap3 h34 h35 h45 (by simpa using ha ⟨3, by norm_num⟩)
  have h450 := putnamB4_ap3_midpoint hap3 h45 h04.symm h05.symm (by simpa using ha ⟨4, by norm_num⟩)
  have h501 := putnamB4_ap3_midpoint hap3 h05.symm h15.symm h01 (by simpa using ha ⟨5, by norm_num⟩)
  rcases h012 with h012 | h012 | h012 <;>
  rcases h123 with h123 | h123 | h123 <;>
  rcases h234 with h234 | h234 | h234 <;>
  rcases h345 with h345 | h345 | h345 <;>
  rcases h450 with h450 | h450 | h450 <;>
  rcases h501 with h501 | h501 | h501 <;>
  first
  | exact h01 (by linarith)
  | exact h02 (by linarith)
  | exact h03 (by linarith)
  | exact h04 (by linarith)
  | exact h05 (by linarith)
  | exact h12 (by linarith)
  | exact h13 (by linarith)
  | exact h14 (by linarith)
  | exact h15 (by linarith)
  | exact h23 (by linarith)
  | exact h24 (by linarith)
  | exact h25 (by linarith)
  | exact h34 (by linarith)
  | exact h35 (by linarith)
  | exact h45 (by linarith)

private def putnamB4Y (m i : ℕ) : ℤ :=
  if i ≤ 2 * m - 3 then (2 * (i : ℤ))
  else if i = 2 * m - 2 then 4 * (m : ℤ) - 7
  else if i = 2 * m - 1 then 4 * (m : ℤ) - 5
  else if i ≤ 3 * m - 2 then 12 * (m : ℤ) - 9 - 4 * (i : ℤ)
  else if i = 3 * m - 1 then 1
  else 0

private lemma putnamB4Y_first {m i : ℕ} (h : i ≤ 2 * m - 3) :
    putnamB4Y m i = 2 * (i : ℤ) := by
  simp [putnamB4Y, h]

private lemma putnamB4Y_second {m i : ℕ} (hm : 3 ≤ m) (h : i = 2 * m - 2) :
    putnamB4Y m i = 4 * (m : ℤ) - 7 := by
  simp [putnamB4Y, h, show ¬ 2 * m - 2 ≤ 2 * m - 3 by omega]

private lemma putnamB4Y_third {m i : ℕ} (hm : 3 ≤ m) (h : i = 2 * m - 1) :
    putnamB4Y m i = 4 * (m : ℤ) - 5 := by
  simp [putnamB4Y, h, show ¬ 2 * m - 1 ≤ 2 * m - 3 by omega,
    show 2 * m - 1 ≠ 2 * m - 2 by omega]

private lemma putnamB4Y_fourth {m i : ℕ} (hm : 3 ≤ m) (hlo : 2 * m ≤ i)
    (hhi : i ≤ 3 * m - 2) :
    putnamB4Y m i = 12 * (m : ℤ) - 9 - 4 * (i : ℤ) := by
  simp [putnamB4Y, show ¬ i ≤ 2 * m - 3 by omega,
    show i ≠ 2 * m - 2 by omega, show i ≠ 2 * m - 1 by omega, hhi]

private lemma putnamB4Y_tail {m i : ℕ} (hm : 3 ≤ m) (hlo : 2 * m - 1 ≤ i)
    (hhi : i ≤ 3 * m - 2) :
    putnamB4Y m i = 12 * (m : ℤ) - 9 - 4 * (i : ℤ) := by
  by_cases h : i = 2 * m - 1
  · rw [putnamB4Y_third (m := m) (i := i) hm h]
    omega
  · rw [putnamB4Y_fourth (m := m) (i := i) hm (by omega) hhi]

private lemma putnamB4Y_last {m i : ℕ} (hm : 3 ≤ m) (h : i = 3 * m - 1) :
    putnamB4Y m i = 1 := by
  simp [putnamB4Y, h, show ¬ 3 * m - 1 ≤ 2 * m - 3 by omega,
    show 3 * m - 1 ≠ 2 * m - 2 by omega, show 3 * m - 1 ≠ 2 * m - 1 by omega,
    show ¬ 3 * m - 1 ≤ 3 * m - 2 by omega]

private lemma putnamB4Y_inj {m i j : ℕ} (hm : 3 ≤ m) (hi : i < 3 * m)
    (hj : j < 3 * m) (h : putnamB4Y m i = putnamB4Y m j) : i = j := by
  unfold putnamB4Y at h
  split_ifs at h <;> omega

private lemma putnamB4Y_ap {m i : ℕ} (hm : 3 ≤ m) (hi : i < 3 * m) :
    2 * putnamB4Y m ((i + 1) % (3 * m)) =
        putnamB4Y m i + putnamB4Y m ((i + 2) % (3 * m)) ∨
    2 * putnamB4Y m i =
        putnamB4Y m ((i + 1) % (3 * m)) + putnamB4Y m ((i + 2) % (3 * m)) ∨
    2 * putnamB4Y m ((i + 2) % (3 * m)) =
        putnamB4Y m i + putnamB4Y m ((i + 1) % (3 * m)) := by
  by_cases hA : i ≤ 2 * m - 5
  · have h1 : (i + 1) % (3 * m) = i + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (i + 2) % (3 * m) = i + 2 := Nat.mod_eq_of_lt (by omega)
    left
    rw [h1, h2]
    rw [putnamB4Y_first (m := m) (i := i) (by omega),
      putnamB4Y_first (m := m) (i := i + 1) (by omega),
      putnamB4Y_first (m := m) (i := i + 2) (by omega)]
    omega
  · by_cases hi1 : i = 2 * m - 4
    · have h1 : (i + 1) % (3 * m) = i + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (i + 2) % (3 * m) = i + 2 := Nat.mod_eq_of_lt (by omega)
      right; right
      rw [h1, h2, hi1]
      rw [putnamB4Y_first (m := m) (i := 2 * m - 4) (by omega),
        putnamB4Y_first (m := m) (i := 2 * m - 4 + 1) (by omega),
        putnamB4Y_second (m := m) (i := 2 * m - 4 + 2) hm (by omega)]
      omega
    · by_cases hi2 : i = 2 * m - 3
      · have h1 : (i + 1) % (3 * m) = i + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (i + 2) % (3 * m) = i + 2 := Nat.mod_eq_of_lt (by omega)
        right; left
        rw [h1, h2, hi2]
        rw [putnamB4Y_first (m := m) (i := 2 * m - 3) (by omega),
          putnamB4Y_second (m := m) (i := 2 * m - 3 + 1) hm (by omega),
          putnamB4Y_third (m := m) (i := 2 * m - 3 + 2) hm (by omega)]
        omega
      · by_cases hi3 : i = 2 * m - 2
        · have h1 : (i + 1) % (3 * m) = i + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (i + 2) % (3 * m) = i + 2 := Nat.mod_eq_of_lt (by omega)
          right; left
          rw [h1, h2, hi3]
          rw [putnamB4Y_second (m := m) (i := 2 * m - 2) hm rfl,
            putnamB4Y_third (m := m) (i := 2 * m - 2 + 1) hm (by omega),
            putnamB4Y_tail (m := m) (i := 2 * m - 2 + 2) hm (by omega) (by omega)]
          omega
        · by_cases hB : i ≤ 3 * m - 4
          · have h1 : (i + 1) % (3 * m) = i + 1 := Nat.mod_eq_of_lt (by omega)
            have h2 : (i + 2) % (3 * m) = i + 2 := Nat.mod_eq_of_lt (by omega)
            left
            rw [h1, h2]
            rw [putnamB4Y_tail (m := m) (i := i) hm (by omega) (by omega),
              putnamB4Y_tail (m := m) (i := i + 1) hm (by omega) (by omega),
              putnamB4Y_tail (m := m) (i := i + 2) hm (by omega) (by omega)]
            omega
          · by_cases hi4 : i = 3 * m - 3
            · have h1 : (i + 1) % (3 * m) = i + 1 := Nat.mod_eq_of_lt (by omega)
              have h2 : (i + 2) % (3 * m) = i + 2 := Nat.mod_eq_of_lt (by omega)
              right; right
              rw [h1, h2, hi4]
              rw [putnamB4Y_tail (m := m) (i := 3 * m - 3) hm (by omega) (by omega),
                putnamB4Y_tail (m := m) (i := 3 * m - 3 + 1) hm (by omega) (by omega),
                putnamB4Y_last (m := m) (i := 3 * m - 3 + 2) hm (by omega)]
              omega
            · by_cases hi5 : i = 3 * m - 2
              · have h1 : (i + 1) % (3 * m) = i + 1 := Nat.mod_eq_of_lt (by omega)
                have h2 : (i + 2) % (3 * m) = 0 := by
                  rw [show i + 2 = 3 * m by omega, Nat.mod_self]
                right; right
                rw [h1, h2, hi5]
                rw [putnamB4Y_tail (m := m) (i := 3 * m - 2) hm (by omega) (by omega),
                  putnamB4Y_last (m := m) (i := 3 * m - 2 + 1) hm (by omega),
                  putnamB4Y_first (m := m) (i := 0) (by omega)]
                omega
              · have hi6 : i = 3 * m - 1 := by omega
                have h1 : (i + 1) % (3 * m) = 0 := by
                  rw [show i + 1 = 3 * m by omega, Nat.mod_self]
                have h2 : (i + 2) % (3 * m) = 1 := by
                  rw [show i + 2 = 3 * m + 1 by omega, Nat.add_mod, Nat.mod_self]
                  simp [Nat.mod_eq_of_lt (by omega : 1 < 3 * m)]
                right; left
                rw [h1, h2, hi6]
                rw [putnamB4Y_last (m := m) (i := 3 * m - 1) hm rfl,
                  putnamB4Y_first (m := m) (i := 0) (by omega),
                  putnamB4Y_first (m := m) (i := 1) (by omega)]
                omega

-- Note: uses (ℕ → ℝ) instead of (Fin n → ℝ)
-- {n : ℕ | 3 ∣ n ∧ n ≥ 9}
/--
Find all integers $n$ with $n \geq 4$ for which there exists a sequence of distinct real numbers $x_1,\dots,x_n$ such that each of the sets $\{x_1,x_2,x_3\},\{x_2,x_3,x_4\},\dots,\{x_{n-2},x_{n-1},x_n\},\{x_{n-1},x_n,x_1\}$, and $\{x_n,x_1,x_2\}$ forms a $3$-term arithmetic progression when arranged in increasing order.
-/
theorem putnam_2022_b4
  (n : ℕ)
  (hn : n ≥ 4)
  (ap3 : ℝ → ℝ → ℝ → Prop)
  (xprog : (ℕ → ℝ) → Prop)
  (hap3 : ∀ x0 x1 x2, ap3 x0 x1 x2 ↔ ∀ o0 o1 o2 : ℝ, (o0 < o1 ∧ o1 < o2 ∧ ({o0, o1, o2} : Set ℝ) = {x0, x1, x2}) → (o1 - o0 = o2 - o1))
  (hxprog : ∀ x, xprog x ↔
    ((∀ i j : Fin n, i.1 ≠ j.1 → x i.1 ≠ x j.1) ∧ (∀ i : Fin n, ap3 (x i.1) (x ((i.1 + 1) % n)) (x ((i.1 + 2) % n))))) :
  (∃ x, xprog x) ↔ n ∈ (({n : ℕ | 3 ∣ n ∧ n ≥ 9}) : Set ℕ ) := by
  constructor
  · rintro ⟨x, hx⟩
    haveI : NeZero n := ⟨by omega⟩
    rcases (hxprog x).mp hx with ⟨hd, ha⟩
    have hn_ne_six : n ≠ 6 := by
      intro hn6
      subst n
      exact (putnamB4_no_six ap3 xprog hap3 hxprog) ⟨x, hx⟩
    let d : Fin n → ℝ := fun i => x ((i.1 + 1) % n) - x i.1
    have hd0 : d 0 ≠ 0 := by
      have h01 : x 0 ≠ x 1 := by
        simpa using hd ⟨0, by omega⟩ ⟨1, by omega⟩ (by norm_num)
      intro hzero
      apply h01
      dsimp [d] at hzero
      rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hzero
      linarith
    have hrel : ∀ i : Fin n,
        d (i + 1) = d i ∨ d (i + 1) = -2 * d i ∨ d i = -2 * d (i + 1) := by
      intro i
      let j1 : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega : 0 < n)⟩
      let j2 : Fin n := ⟨(i.1 + 2) % n, Nat.mod_lt _ (by omega : 0 < n)⟩
      have hij1 : i.1 ≠ j1.1 := by
        dsimp [j1]
        exact putnamB4_ne_mod_add_one (by omega : 2 ≤ n) i.2
      have hij2 : i.1 ≠ j2.1 := by
        dsimp [j2]
        exact putnamB4_ne_mod_add_two (by omega : 3 ≤ n) i.2
      have hj12 : j1.1 ≠ j2.1 := by
        dsimp [j1, j2]
        exact putnamB4_mod_add_one_ne_add_two (by omega : 2 ≤ n) i.2
      have h01 : x i.1 ≠ x ((i.1 + 1) % n) := by
        simpa [j1] using hd i j1 hij1
      have h02 : x i.1 ≠ x ((i.1 + 2) % n) := by
        simpa [j2] using hd i j2 hij2
      have h12 : x ((i.1 + 1) % n) ≠ x ((i.1 + 2) % n) := by
        simpa [j1, j2] using hd j1 j2 hj12
      have hmid := putnamB4_ap3_midpoint hap3 h01 h02 h12 (ha i)
      have hval1 : (i + 1 : Fin n).1 = (i.1 + 1) % n := by
        simp [Fin.val_add]
      have hval2 : (((i + 1 : Fin n).1 + 1) % n) = (i.1 + 2) % n := by
        have hfin : (i + 1 : Fin n) + 1 = i + 2 := by
          apply Fin.ext
          simp [Fin.val_add]
        have h := congrArg Fin.val hfin
        simpa [Fin.val_add] using h
      rcases hmid with hb | ha' | hc
      · left
        dsimp [d]
        rw [hval2, hval1]
        linarith
      · right; left
        dsimp [d]
        rw [hval2, hval1]
        linarith
      · right; right
        dsimp [d]
        rw [hval2, hval1]
        linarith
    have hsum : ∑ i : Fin n, d i = 0 := by
      simpa [d] using putnamB4_cyclic_sum_diffs (n := n) x
    have hdiv3 : 3 ∣ n :=
      putnamB4_three_dvd_of_inv_sum d hd0 (putnamB4_inv_path d hrel) hsum
    exact ⟨hdiv3, by omega⟩
  · intro hnmem
    rcases hnmem with ⟨hdiv3, hn9⟩
    rcases hdiv3 with ⟨m, rfl⟩
    have hm : 3 ≤ m := by omega
    let x : ℕ → ℝ := fun i => (((putnamB4Y m (i % (3 * m)) : ℤ) : ℝ) / 2)
    refine ⟨x, (hxprog x).mpr ?_⟩
    have hpos : 0 < 3 * m := by omega
    have hdistinct : ∀ i j : Fin (3 * m), i.1 ≠ j.1 → x i.1 ≠ x j.1 := by
      intro i j hij heq
      have hi : i.1 % (3 * m) = i.1 := Nat.mod_eq_of_lt i.2
      have hj : j.1 % (3 * m) = j.1 := Nat.mod_eq_of_lt j.2
      have hyreal : (((putnamB4Y m i.1 : ℤ) : ℝ)) =
          (((putnamB4Y m j.1 : ℤ) : ℝ)) := by
        dsimp [x] at heq
        rw [hi, hj] at heq
        nlinarith
      have hyint : putnamB4Y m i.1 = putnamB4Y m j.1 := by
        exact_mod_cast hyreal
      exact hij (putnamB4Y_inj hm i.2 j.2 hyint)
    refine ⟨hdistinct, ?_⟩
    intro i
    let j1 : Fin (3 * m) := ⟨(i.1 + 1) % (3 * m), Nat.mod_lt _ hpos⟩
    let j2 : Fin (3 * m) := ⟨(i.1 + 2) % (3 * m), Nat.mod_lt _ hpos⟩
    have hij1 : i.1 ≠ j1.1 := by
      dsimp [j1]
      exact putnamB4_ne_mod_add_one (by omega : 2 ≤ 3 * m) i.2
    have hij2 : i.1 ≠ j2.1 := by
      dsimp [j2]
      exact putnamB4_ne_mod_add_two (by omega : 3 ≤ 3 * m) i.2
    have hj12 : j1.1 ≠ j2.1 := by
      dsimp [j1, j2]
      exact putnamB4_mod_add_one_ne_add_two (by omega : 2 ≤ 3 * m) i.2
    have h01 : x i.1 ≠ x ((i.1 + 1) % (3 * m)) := by
      simpa [j1] using hdistinct i j1 hij1
    have h02 : x i.1 ≠ x ((i.1 + 2) % (3 * m)) := by
      simpa [j2] using hdistinct i j2 hij2
    have h12 : x ((i.1 + 1) % (3 * m)) ≠ x ((i.1 + 2) % (3 * m)) := by
      simpa [j1, j2] using hdistinct j1 j2 hj12
    have hy_mid := putnamB4Y_ap hm i.2
    have hx_mid :
        2 * x ((i.1 + 1) % (3 * m)) = x i.1 + x ((i.1 + 2) % (3 * m)) ∨
        2 * x i.1 = x ((i.1 + 1) % (3 * m)) + x ((i.1 + 2) % (3 * m)) ∨
        2 * x ((i.1 + 2) % (3 * m)) = x i.1 + x ((i.1 + 1) % (3 * m)) := by
      have hi0 : i.1 % (3 * m) = i.1 := Nat.mod_eq_of_lt i.2
      rcases hy_mid with hy | hy | hy
      · left
        have hyr : (2 * (((putnamB4Y m ((i.1 + 1) % (3 * m)) : ℤ) : ℝ)) =
            (((putnamB4Y m i.1 : ℤ) : ℝ)) +
              (((putnamB4Y m ((i.1 + 2) % (3 * m)) : ℤ) : ℝ))) := by
          exact_mod_cast hy
        dsimp [x]
        rw [hi0, Nat.mod_mod, Nat.mod_mod]
        nlinarith
      · right; left
        have hyr : (2 * (((putnamB4Y m i.1 : ℤ) : ℝ)) =
            (((putnamB4Y m ((i.1 + 1) % (3 * m)) : ℤ) : ℝ)) +
              (((putnamB4Y m ((i.1 + 2) % (3 * m)) : ℤ) : ℝ))) := by
          exact_mod_cast hy
        dsimp [x]
        rw [hi0, Nat.mod_mod, Nat.mod_mod]
        nlinarith
      · right; right
        have hyr : (2 * (((putnamB4Y m ((i.1 + 2) % (3 * m)) : ℤ) : ℝ)) =
            (((putnamB4Y m i.1 : ℤ) : ℝ)) +
              (((putnamB4Y m ((i.1 + 1) % (3 * m)) : ℤ) : ℝ))) := by
          exact_mod_cast hy
        dsimp [x]
        rw [hi0, Nat.mod_mod, Nat.mod_mod]
        nlinarith
    exact putnamB4_ap3_of_midpoint hap3 h01 h02 h12 hx_mid
