import ChallengeDeps
import Submission.Alg
import Submission.DP

set_option autoImplicit false

open Finset

namespace Submission.Bridge

open Submission.Alg
open Submission.DP

/-! ## Units of `ℤ` -/

lemma unit_eq_one_or_neg_one (u : ℤˣ) : u = 1 ∨ u = -1 := by
  have h : (u : ℤ) * ((u⁻¹ : ℤˣ) : ℤ) = 1 := Units.mul_inv u
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext h1)

lemma neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by
  intro h
  have h2 := congrArg (fun z : ℤˣ => (z : ℤ)) h
  norm_num at h2

lemma mul_neg_one_eq_neg_one_iff (a : ℤˣ) : a * (-1) = -1 ↔ a = 1 := by
  constructor
  · intro h
    have h2 := congrArg (fun z : ℤˣ => z * (-1)) h
    simp only [mul_assoc, neg_mul_neg, mul_one] at h2
    exact h2
  · intro h
    rw [h]
    simp

lemma mul_neg_one_eq_one_iff (a : ℤˣ) : a * (-1) = 1 ↔ a = -1 := by
  rw [mul_eq_one_iff_eq_inv]
  simp

lemma neg_one_pow_eq_one_iff_even (k : ℕ) : ((-1 : ℤˣ) ^ k = 1) ↔ Even k := by
  induction k with
  | zero => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  | succ k ih =>
    rw [pow_succ, Nat.even_add_one]
    constructor
    · intro h
      have h2 : ((-1 : ℤˣ) ^ k) = -1 := (mul_neg_one_eq_one_iff _).mp h
      exact fun hk => neg_one_ne_one (by rw [ih.mpr hk] at h2; exact h2.symm)
    · intro hk
      have h2 : ((-1 : ℤˣ) ^ k) ≠ 1 := fun h1 => hk (ih.mp h1)
      rcases unit_eq_one_or_neg_one ((-1 : ℤˣ) ^ k) with h1 | h1
      · exact absurd h1 h2
      · exact (mul_neg_one_eq_one_iff _).mpr h1

lemma neg_one_pow_eq_neg_one_iff_even (k : ℕ) : ((-1 : ℤˣ) ^ (k + 1) = -1) ↔ Even k := by
  rw [pow_succ, mul_neg_one_eq_neg_one_iff, neg_one_pow_eq_one_iff_even]

lemma neg_one_pow_eq_neg_one_iff_not_even (k : ℕ) :
    ((-1 : ℤˣ) ^ k = -1) ↔ ¬ Even k := by
  constructor
  · intro h hk
    rw [(neg_one_pow_eq_one_iff_even k).mpr hk] at h
    exact neg_one_ne_one h.symm
  · intro hk
    rcases unit_eq_one_or_neg_one ((-1 : ℤˣ) ^ k) with h1 | h1
    · exact absurd ((neg_one_pow_eq_one_iff_even k).mp h1) hk
    · exact h1

/-! ## The alternating patterns, arithmetically -/

lemma altD_eq_false_iff_even : ∀ (r : ℕ) (i : Fin r), (altD r i = false ↔ Even i.val)
  | 0, i => i.elim0
  | r + 1, i => by
    induction i using Fin.cases with
    | zero =>
      rw [altD_zero_val]
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    | succ j =>
      have ih := altD_eq_false_iff_even r j
      rw [altD_succ_val, Fin.val_succ, Bool.not_eq_false', Nat.even_add_one, ← ih]
      cases h : altD r j <;> simp

lemma altU_eq_true_iff_even (r : ℕ) (i : Fin r) : (altU r i = true ↔ Even i.val) := by
  have h : altU r i = Bool.not (altD r i) := rfl
  rw [h, Bool.not_eq_true', altD_eq_false_iff_even]

/-! ## The dictionary between a sign sequence and its pattern -/

lemma decide_eq_false_iff_eq_neg_one {u : ℤˣ} : (decide (u = 1) = false ↔ u = -1) := by
  rw [decide_eq_false_iff_not]
  constructor
  · intro h
    rcases unit_eq_one_or_neg_one u with h1 | h1
    · exact absurd h1 h
    · exact h1
  · intro h h1
    rw [h1] at h
    exact neg_one_ne_one h.symm

lemma decide_eq_altD_iff (n : ℕ) (s : Fin n → ℤˣ) (i : Fin n) :
    (decide (s i = 1) = altD n i) ↔ s i = (-1 : ℤˣ) ^ (i.val + 1) := by
  by_cases hk : Even i.val
  · have hD : altD n i = false := (altD_eq_false_iff_even n i).mpr hk
    have hp : (-1 : ℤˣ) ^ (i.val + 1) = -1 := (neg_one_pow_eq_neg_one_iff_even i.val).mpr hk
    rw [hD, hp, decide_eq_false_iff_eq_neg_one]
  · have hD : altD n i = true := by
      cases h : altD n i
      · exact absurd ((altD_eq_false_iff_even n i).mp h) hk
      · rfl
    have hp : (-1 : ℤˣ) ^ (i.val + 1) = 1 := by
      rcases unit_eq_one_or_neg_one ((-1 : ℤˣ) ^ (i.val + 1)) with h1 | h1
      · exact h1
      · exact absurd ((neg_one_pow_eq_neg_one_iff_even i.val).mp h1) hk
    rw [hD, hp]
    exact decide_eq_true_iff

lemma decide_eq_altU_iff (n : ℕ) (s : Fin n → ℤˣ) (i : Fin n) :
    (decide (s i = 1) = altU n i) ↔ s i = (-1 : ℤˣ) ^ i.val := by
  by_cases hk : Even i.val
  · have hD : altU n i = true := (altU_eq_true_iff_even n i).mpr hk
    have hp : (-1 : ℤˣ) ^ i.val = 1 := (neg_one_pow_eq_one_iff_even i.val).mpr hk
    rw [hD, hp]
    exact decide_eq_true_iff
  · have hD : altU n i = false := by
      cases h : altU n i
      · rfl
      · exact absurd ((altU_eq_true_iff_even n i).mp h) hk
    have hp : (-1 : ℤˣ) ^ i.val = -1 := (neg_one_pow_eq_neg_one_iff_not_even i.val).mpr hk
    rw [hD, hp, decide_eq_false_iff_eq_neg_one]

lemma dictD (n : ℕ) (s : Fin n → ℤˣ) :
    ((fun i => decide (s i = 1)) = altD n) ↔ (∀ i : Fin n, s i = (-1 : ℤˣ) ^ (i.val + 1)) := by
  constructor
  · intro h i
    rw [← decide_eq_altD_iff n s i]
    exact congrFun h i
  · intro h
    funext i
    rw [decide_eq_altD_iff n s i, h i]

lemma dictU (n : ℕ) (s : Fin n → ℤˣ) :
    ((fun i => decide (s i = 1)) = altU n) ↔ (∀ i : Fin n, s i = (-1 : ℤˣ) ^ i.val) := by
  constructor
  · intro h i
    rw [← decide_eq_altU_iff n s i]
    exact congrFun h i
  · intro h
    funext i
    rw [decide_eq_altU_iff n s i, h i]

/-! ## `f` counts the permutations with a given pattern -/

lemma mem_pat_iff (n : ℕ) (s : Fin n → ℤˣ) (σ : Equiv.Perm (Fin (n + 1))) :
    (∀ i : Fin n, 0 < (s i : ℤ) * ((σ i.succ : ℤ) - (σ i.castSucc : ℤ))) ↔
      Pat n (fun i => decide (s i = 1)) σ := by
  have hne : ∀ i : Fin n, σ i.castSucc ≠ σ i.succ := by
    intro i h
    have h2 : i.castSucc = i.succ := σ.injective h
    have h3 : i.castSucc < i.succ := Fin.castSucc_lt_succ_iff.mpr le_rfl
    rw [h2] at h3
    exact absurd h3 (lt_irrefl _)
  constructor
  · intro h i
    rcases unit_eq_one_or_neg_one (s i) with h1 | h1
    · have hs : (s i : ℤ) = 1 := by rw [h1]; rfl
      have h2 := h i
      rw [hs, one_mul] at h2
      show decide (s i = 1) = true ↔ σ i.castSucc < σ i.succ
      rw [decide_eq_true_iff, h1, Fin.lt_def]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      have h3 : ((σ i.castSucc).val : ℤ) < ((σ i.succ).val : ℤ) := by omega
      exact_mod_cast h3
    · have hs : (s i : ℤ) = -1 := by rw [h1]; rfl
      have h2 := h i
      rw [hs] at h2
      show decide (s i = 1) = true ↔ σ i.castSucc < σ i.succ
      rw [decide_eq_true_iff, h1, Fin.lt_def]
      refine ⟨fun hh => absurd hh neg_one_ne_one, fun hc => ?_⟩
      have h3 : ((σ i.succ).val : ℤ) < ((σ i.castSucc).val : ℤ) := by omega
      have h4 : (σ i.succ : Fin (n + 1)).val < (σ i.castSucc : Fin (n + 1)).val := by
        exact_mod_cast h3
      omega
  · intro h i
    rcases unit_eq_one_or_neg_one (s i) with h1 | h1
    · have hs : (s i : ℤ) = 1 := by rw [h1]; rfl
      have h2 : decide (s i = 1) = true := by
        rw [decide_eq_true_iff]
        exact h1
      have h3 : σ i.castSucc < σ i.succ := (h i).mp h2
      rw [hs, one_mul]
      have h4 : (σ i.castSucc).val < (σ i.succ).val := Fin.lt_def.mp h3
      have h5 : ((σ i.castSucc).val : ℤ) < ((σ i.succ).val : ℤ) := by exact_mod_cast h4
      omega
    · have hs : (s i : ℤ) = -1 := by rw [h1]; rfl
      have h2 : decide (s i = 1) = false := by
        rw [decide_eq_false_iff_eq_neg_one]
        exact h1
      have h3 : ¬ (σ i.castSucc < σ i.succ) := fun hc => by
        have h4 : decide (s i = 1) = true := (h i).mpr hc
        rw [h2] at h4
        exact Bool.noConfusion h4
      rw [hs]
      have h4 : (σ i.succ).val < (σ i.castSucc).val := by
        have h5 : ¬ ((σ i.castSucc).val < (σ i.succ).val) := fun hc => h3 (Fin.lt_def.mpr hc)
        have h6 : (σ i.succ).val ≠ (σ i.castSucc).val := fun he => hne i (Fin.ext he.symm)
        omega
      have h5 : ((σ i.succ).val : ℤ) < ((σ i.castSucc).val : ℤ) := by exact_mod_cast h4
      omega

/-! ## `f` is a dual evaluation -/

lemma dot_const_one (j : ℕ) (e : ℕ → ℕ) : dot j e (fun _ => 1) = tot j e := by
  simp only [dot, tot]
  exact sum_congr rfl fun i _ => Nat.mul_one _

lemma dot_one (e y : ℕ → ℕ) : dot 1 e y = e 0 * y 0 := by
  rw [dot, sum_range_one]

/-- `f` counts the permutations with the pattern of `s`, which is a dual evaluation. -/
theorem f_eq_dual (n : ℕ) (s : Fin n → ℤˣ) :
    f n s = dual n (fun i => decide (s i = 1)) 1 0 := by
  have h1 : f n s = cntAll n (fun i => decide (s i = 1)) := by
    rw [f, cntAll_eq]
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact mem_pat_iff n s σ
  rw [h1, cnt_fiber]
  rw [show (∑ k ∈ range (n + 1), cnt n (fun i => decide (s i = 1)) k)
      = ∑ k ∈ range (n + 1), E n (fun i => decide (s i = 1)) 1 (fun _ => 1) k from
    sum_congr rfl fun k hk => (E_eq_cnt n _ k (mem_range.mp hk)).symm]
  show tot (n + 1) (E n (fun i => decide (s i = 1)) 1 (fun _ => 1))
      = dual n (fun i => decide (s i = 1)) 1 0
  rw [← dot_const_one (n + 1) (E n (fun i => decide (s i = 1)) 1 (fun _ => 1)),
    show n + 1 = 1 + n from by omega,
    dot_E n 1 (fun i => decide (s i = 1)) (fun _ => 1) (fun _ => 1), dot_one,
    Nat.one_mul]
  rfl

/-! ## The bound at `j = 1` -/

lemma Atr_one_zero : Atr (fun _ => 1) 0 = 0 := rfl

lemma Atr_one_one : Atr (fun _ => 1) 1 = 1 := by rw [Atr, sum_range_one]

lemma Dtr_one_zero : Dtr 1 (fun _ => 1) 0 = 1 := by rw [Dtr_zero, tot, sum_range_one]

lemma Dtr_one_one : Dtr 1 (fun _ => 1) 1 = 0 := Dtr_last 1 _

lemma AtrT_one (y : ℕ → ℕ) : AtrT 1 y 0 = y 1 := by rw [AtrT, sum_range_one]

lemma DtrT_zero (y : ℕ → ℕ) : DtrT y 0 = y 0 := by rw [DtrT, sum_range_one]

lemma rev2_zero (y : ℕ → ℕ) : rev 2 y 0 = y 1 := by rw [rev]

lemma rev1_zero (y : ℕ → ℕ) : rev 1 y 0 = y 0 := by rw [rev]

lemma dot2_Atr_one (y : ℕ → ℕ) : dot 2 y (Atr (fun _ => 1)) = y 1 := by
  rw [dot, sum_range_succ, sum_range_succ, sum_range_zero, Atr_one_zero, Atr_one_one]
  norm_num

lemma dot2_Dtr_one (y : ℕ → ℕ) : dot 2 y (Dtr 1 (fun _ => 1)) = y 0 := by
  rw [dot, sum_range_succ, sum_range_succ, sum_range_zero, Dtr_one_zero, Dtr_one_one]
  norm_num

lemma cvec_one_zero (m : ℕ) : cvec (m + 1) 1 0 = cvec m 2 1 := by
  rw [cvec_succ, DtrT, sum_range_one, rev]

/-- The value `f n s` is at most the extremal value, with equality exactly for the two
alternating sign sequences. -/
theorem dual_one_le (n : ℕ) (hn : 1 ≤ n) (w : Fin n → Bool) :
    dual n w 1 0 ≤ cvec n 1 0 ∧
      (dual n w 1 0 = cvec n 1 0 ↔ w = altD n ∨ w = altU n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmono : MonoUpto 2 (Atr (fun _ => 1)) := Atr_mono _ 2
  have hmono_ne : Atr (fun _ => 1) 0 < Atr (fun _ => 1) (2 - 1) := by
    rw [Atr_one_zero, Atr_one_one]
    omega
  have hanti : AntiMonoUpto 2 (Dtr 1 (fun _ => 1)) := Dtr_anti 1 _
  have hanti_ne : Dtr 1 (fun _ => 1) (2 - 1) < Dtr 1 (fun _ => 1) 0 := by
    rw [Dtr_one_zero, Dtr_one_one]
    omega
  by_cases hw : w 0 = true
  · have hdual : dual (m + 1) w 1 = AtrT 1 (dual m (Fin.tail w) 2) := by
      rw [dual_succ, if_pos hw]
    have hval : dual (m + 1) w 1 0 = dot 2 (dual m (Fin.tail w) 2) (Atr (fun _ => 1)) := by
      rw [hdual, AtrT_one, dot2_Atr_one]
    obtain ⟨hle, heq⟩ :=
      (dual_main m).1 2 (Atr (fun _ => 1)) le_rfl hmono hmono_ne (Fin.tail w)
    have hbound : dot 2 (cvec m 2) (Atr (fun _ => 1)) = cvec (m + 1) 1 0 := by
      rw [dot2_Atr_one, cvec_one_zero]
    constructor
    · rw [hval, ← hbound]
      exact hle
    · constructor
      · intro heq2
        have htail : Fin.tail w = altD m := heq (by rw [hval, ← hbound] at heq2; exact heq2)
        exact Or.inr (eq_altU_of_tail hw htail)
      · rintro (h | h)
        · rw [h, altD_zero_val] at hw
          exact absurd hw (by simp)
        · rw [h, (dual_alt (m + 1) 1).2 0 (by omega), rev1_zero]
  · have hw' : w 0 = false := by cases h : w 0 <;> simp_all
    have hdual : dual (m + 1) w 1 = DtrT (dual m (Fin.tail w) 2) := by
      rw [dual_succ, if_neg hw]
    have hval : dual (m + 1) w 1 0 = dot 2 (dual m (Fin.tail w) 2) (Dtr 1 (fun _ => 1)) := by
      rw [hdual, DtrT_zero, dot2_Dtr_one]
    obtain ⟨hle, heq⟩ :=
      (dual_main m).2 2 (Dtr 1 (fun _ => 1)) le_rfl hanti hanti_ne (Fin.tail w)
    have hbound : dot 2 (rev 2 (cvec m 2)) (Dtr 1 (fun _ => 1)) = cvec (m + 1) 1 0 := by
      rw [dot2_Dtr_one, rev2_zero, cvec_one_zero]
    constructor
    · rw [hval, ← hbound]
      exact hle
    · constructor
      · intro heq2
        have htail : Fin.tail w = altU m := heq (by rw [hval, ← hbound] at heq2; exact heq2)
        exact Or.inl (eq_altD_of_tail hw' htail)
      · rintro (h | h)
        · rw [h, (dual_alt (m + 1) 1).1 0 (by omega)]
        · rw [h, altU_zero_val] at hw
          exact absurd hw (by simp)

end Submission.Bridge
