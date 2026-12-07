import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two

set_option linter.unusedVariables false

/-!
# Toolkit for `Submission.toponly_low_many` (o052)

Sorted-list lemmas and the arithmetic of `F t = (2^t - (-1)^t)/3` used by the proof of the
general lower bound that implies o052; see `.lot/notes/x0105.md` (§1–§3 of the proof there).

Nothing here is specific to the frozen statement; every lemma is about an arbitrary list of
real numbers and can be reused by the sibling obligations o050, o051 and the parent o031.
-/

namespace Submission.Obl.toponly_low_many

noncomputable section

open LiuBangXiangYu
open Submission.Obl.push_step_two

/-! ## The extremal sequence `F` -/

/-- `F t = (2^t - (-1)^t)/3`.  `F 0 = 0`, `F 1 = 1`, `F 2 = 1`, `F 3 = 3`, `F 4 = 5`, `F 5 = 11`.
For `1 ≤ t` this is `(2^t + (-1)^(t-1))/3`, the value in the statement of o052. -/
def F (t : ℕ) : ℝ := ((2 : ℝ) ^ t - (-1 : ℝ) ^ t) / 3

lemma F_zero : F 0 = 0 := by norm_num [F]

lemma F_one : F 1 = 1 := by norm_num [F]

/-- The recursion of the sequence. -/
lemma F_succ (t : ℕ) : F (t + 1) = 2 * F t + (-1 : ℝ) ^ t := by
  rw [F, F, pow_succ, pow_succ]
  ring

/-- The forward difference. -/
lemma F_succ_sub (t : ℕ) : F (t + 1) - F t = ((2 : ℝ) ^ t + 2 * (-1 : ℝ) ^ t) / 3 := by
  rw [F_succ, F]
  ring

lemma neg_one_pow_eq_or' (t : ℕ) : (-1 : ℝ) ^ t = 1 ∨ (-1 : ℝ) ^ t = -1 := by
  induction t with
  | zero => left; norm_num
  | succ n ih =>
      rw [pow_succ]
      rcases ih with h | h <;> rw [h] <;> norm_num

lemma neg_one_pow_of_even {t : ℕ} (h : Even t) : (-1 : ℝ) ^ t = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [show k + k = 2 * k by ring, pow_mul]
  norm_num

/-- `2 F (t-1) - F t = (-1)^t` for `t ≥ 1`; the parity identity closing the "remove a
minimum" step. -/
lemma two_mul_F_pred_sub {t : ℕ} (ht : 1 ≤ t) : 2 * F (t - 1) - F t = (-1 : ℝ) ^ t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel, F_succ, pow_succ]
  ring

/-- `F (t+2) - F t = 2^t`. -/
lemma F_add_two (t : ℕ) : F (t + 1 + 1) - F t = (2 : ℝ) ^ t := by
  have h1 := F_succ_sub (t + 1)
  have h2 := F_succ_sub t
  have h : F (t + 1 + 1) - F t = (F (t + 1 + 1) - F (t + 1)) + (F (t + 1) - F t) := by ring
  rw [h, h1, h2, pow_succ]
  ring

/-- For even `t ≥ 2` the forward difference of `F` is at least `2` (with values in units of
`c`, this is what absorbs a removed piece `q < c`). -/
lemma F_succ_sub_ge_two {t : ℕ} (he : Even t) (ht : 2 ≤ t) :
    2 ≤ F (t + 1) - F t := by
  rw [F_succ_sub, neg_one_pow_of_even he]
  have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ t := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
  nlinarith

lemma two_pow_add_two_neg_one_pow_nonneg (t : ℕ) :
    (0 : ℝ) ≤ (2 : ℝ) ^ t + 2 * (-1 : ℝ) ^ t := by
  rcases t with _ | s
  · norm_num
  · rcases neg_one_pow_eq_or' (s + 1) with h | h <;> rw [h]
    · have := pow_pos (by norm_num : (0 : ℝ) < 2) (s + 1); nlinarith
    · have h2 : (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ s := by rw [pow_succ]; ring
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      rw [h2]; nlinarith

/-- `F` is nondecreasing. -/
lemma F_succ_ge (t : ℕ) : F t ≤ F (t + 1) := by
  have h := F_succ_sub t
  have h2 := two_pow_add_two_neg_one_pow_nonneg t
  linarith

lemma F_nonneg (t : ℕ) : 0 ≤ F t := by
  induction t with
  | zero => rw [F_zero]
  | succ n ih => exact le_trans ih (F_succ_ge n)

/-- `F` is monotone. -/
lemma F_mono {a b : ℕ} (h : a ≤ b) : F a ≤ F b := by
  obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rw [hd]
  clear hd h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
      have h2 : F (a + d) ≤ F (a + d + 1) := F_succ_ge (a + d)
      have h3 : a + (d + 1) = a + d + 1 := by omega
      rw [h3]
      linarith

/-- `F t ≥ 1` for `t ≥ 1`. -/
lemma one_le_F {t : ℕ} (ht : 1 ≤ t) : 1 ≤ F t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 1 + s := ⟨t - 1, by omega⟩
  have h : F 1 ≤ F (1 + s) := F_mono (by omega)
  rwa [F_one] at h

/-! ## Appending a minimum to a decreasing list -/

/-- Appending an element dominated by every entry keeps the descending sort sorted. -/
lemma sortD_append_singleton_of_forall_ge {L : List ℝ} {b : ℝ} (h : ∀ x ∈ L, b ≤ x) :
    sortD (L ++ [b]) = sortD L ++ [b] := by
  have hS : (sortD L).SortedGE := sortD_sorted L
  have hmem : ∀ x ∈ sortD L, b ≤ x := fun x hx => h x ((sortD_perm L).mem_iff.mp hx)
  have hsorted : (sortD L ++ [b]).SortedGE := by
    rw [List.sortedGE_iff_pairwise] at hS ⊢
    exact List.pairwise_append.mpr
      ⟨hS, by simp, by intro a ha c hc; simp only [List.mem_singleton] at hc; subst hc; exact hmem a ha⟩
  have hp : List.Perm (sortD L ++ [b]) (L ++ [b]) := List.Perm.append_right [b] (sortD_perm L)
  have hperm : List.Perm (sortD (L ++ [b])) (sortD L ++ [b]) :=
    (sortD_perm (L ++ [b])).trans hp.symm
  exact List.Perm.eq_of_sortedGE (sortD_sorted (L ++ [b])) hsorted hperm

/-- The append-minimum rule: a minimum joins the end of the descending sort, so it changes
the alternating sum by `(-1)^|L| * b`. -/
lemma alt_append_min {L : List ℝ} {b : ℝ} (h : ∀ x ∈ L, b ≤ x) :
    alt (L ++ [b]) = alt L + (-1 : ℝ) ^ L.length * b := by
  show altSum (sortD (L ++ [b])) = altSum (sortD L) + (-1 : ℝ) ^ L.length * b
  rw [sortD_append_singleton_of_forall_ge h, altSum_append]
  simp only [altSum_cons, altSum_nil, sub_zero]
  rw [List.Perm.length_eq (sortD_perm L)]

/-! ## Inserting one element: the alternating sum moves by at most the element -/

/-- Inserting a nonnegative `b` anywhere into a nonnegative list moves the alternating sum by
at most `b`. -/
lemma alt_append_le {L : List ℝ} (h0 : ∀ x ∈ L, 0 ≤ x) {b : ℝ} (hb : 0 ≤ b) :
    alt L - b ≤ alt (L ++ [b]) := by
  have hS : (sortD L).SortedGE := sortD_sorted L
  have hSL : List.Perm (sortD L) L := sortD_perm L
  have h0S : ∀ x ∈ sortD L, 0 ≤ x := fun x hx => h0 x (hSL.mem_iff.mp hx)
  have hsplit : sortD L = (sortD L).filter (fun x => decide (b ≤ x)) ++
      (sortD L).filter (fun x => !decide (b ≤ x)) := by
    have hsorted : ((sortD L).filter (fun x => decide (b ≤ x)) ++
        (sortD L).filter (fun x => !decide (b ≤ x))).SortedGE := by
      rw [List.sortedGE_iff_pairwise]
      refine List.pairwise_append.mpr ⟨hS.pairwise.filter _, hS.pairwise.filter _, ?_⟩
      intro a ha c hc
      have ha' : b ≤ a := by
        have := (List.mem_filter.mp ha).2; simpa using this
      have hc' : c < b := by
        have h1 := (List.mem_filter.mp hc).2
        have h2 : decide (b ≤ c) = false := by simpa using h1
        have h3 : ¬ (b ≤ c) := by simpa using h2
        linarith
      linarith
    have hperm : List.Perm ((sortD L).filter (fun x => decide (b ≤ x)) ++
        (sortD L).filter (fun x => !decide (b ≤ x))) (sortD L) :=
      List.filter_append_perm (fun x => decide (b ≤ x)) (sortD L)
    exact (List.Perm.eq_of_sortedGE hsorted hS hperm).symm
  have hVp : ((sortD L).filter (fun x => !decide (b ≤ x))).Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hVsorted : ((sortD L).filter (fun x => !decide (b ≤ x))).SortedGE :=
    List.sortedGE_iff_pairwise.mpr hVp
  have hVnonneg : ∀ x ∈ (sortD L).filter (fun x => !decide (b ≤ x)), 0 ≤ x :=
    fun x hx => h0S x (List.mem_filter.mp hx).1
  have hVlt : ∀ x ∈ (sortD L).filter (fun x => !decide (b ≤ x)), x < b := by
    intro x hx
    have h1 := (List.mem_filter.mp hx).2
    have h2 : decide (b ≤ x) = false := by simpa using h1
    have h3 : ¬ (b ≤ x) := by simpa using h2
    linarith
  have hVle : altSum ((sortD L).filter (fun x => !decide (b ≤ x))) ≤ b :=
    altSum_le_of_forall_le _ hVsorted hVnonneg (fun x hx => le_of_lt (hVlt x hx)) hb
  have hV0 : 0 ≤ altSum ((sortD L).filter (fun x => !decide (b ≤ x))) :=
    (altSum_facts _ hVsorted hVnonneg).1
  have h1 : altSum (sortD (L ++ [b])) =
      altSum ((sortD L).filter (fun x => decide (b ≤ x))) +
        (-1 : ℝ) ^ ((sortD L).filter (fun x => decide (b ≤ x))).length *
          (b - altSum ((sortD L).filter (fun x => !decide (b ≤ x)))) := by
    rw [sortD_append_singleton_eq, altSum_append_insert]
  have h2 : altSum (sortD L) =
      altSum ((sortD L).filter (fun x => decide (b ≤ x))) +
        (-1 : ℝ) ^ ((sortD L).filter (fun x => decide (b ≤ x))).length *
          altSum ((sortD L).filter (fun x => !decide (b ≤ x))) := by
    nth_rewrite 1 [hsplit]
    rw [altSum_append]
  have hkey : alt (L ++ [b]) - alt L =
      (-1 : ℝ) ^ ((sortD L).filter (fun x => decide (b ≤ x))).length *
        (b - 2 * altSum ((sortD L).filter (fun x => !decide (b ≤ x)))) := by
    show altSum (sortD (L ++ [b])) - altSum (sortD L) = _
    rw [h1, h2]
    ring
  have hfin : alt (L ++ [b]) - alt L ≥ -b := by
    rw [hkey]
    rcases neg_one_pow_eq_or' ((sortD L).filter (fun x => decide (b ≤ x))).length with hs | hs
    · rw [hs]; nlinarith
    · rw [hs]; nlinarith
  linarith

/-! ## Removing a whole list of pieces -/

/-- Removing a list of nonnegative pieces from a nonnegative list lowers the alternating sum
by at most their total. -/
lemma alt_le_alt_append_of_nonneg {A Q : List ℝ} (hA : ∀ x ∈ A, 0 ≤ x)
    (hQ : ∀ x ∈ Q, 0 ≤ x) : alt Q - A.sum ≤ alt (A ++ Q) := by
  induction A with
  | nil => simp
  | cons a A ih =>
      have hA' : ∀ x ∈ A, 0 ≤ x := fun x hx => hA x (List.mem_cons_of_mem _ hx)
      have ha : 0 ≤ a := hA a (by simp)
      have h1 : alt Q - A.sum ≤ alt (A ++ Q) := ih hA'
      have h2 : alt (A ++ Q) - a ≤ alt ((A ++ Q) ++ [a]) :=
        alt_append_le (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hA' x hx
          · exact hQ x hx) ha
      have h3 : alt (a :: (A ++ Q)) = alt ((A ++ Q) ++ [a]) :=
        alt_perm (List.perm_append_singleton a (A ++ Q)).symm
      have h4 : alt ((a :: A) ++ Q) = alt (a :: (A ++ Q)) := by rw [List.cons_append]
      rw [h4, h3, List.sum_cons]
      linarith

lemma alt_nonneg {L : List ℝ} (h0 : ∀ x ∈ L, 0 ≤ x) : 0 ≤ alt L :=
  (altSum_facts (sortD L) (sortD_sorted L)
    (fun x hx => h0 x ((sortD_perm L).mem_iff.mp hx))).1

/-! ## Converting an alternating-sum bound into a first-player-share bound -/

/-- `F` in the form of the exponent occurring in o052's statement. -/
lemma F_eq_formula {t : ℕ} (ht : 1 ≤ t) : F t = ((2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1)) / 3 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [F, Nat.add_sub_cancel]
  rw [pow_succ]
  ring

/-- For a list of total `1`, an alternating-sum lower bound gives a first-player-share
lower bound. -/
lemma firstPlayerShare_ge_of_alt {Q : List ℝ} {v : ℝ} (h : v ≤ alt Q) (hs : Q.sum = 1) :
    (1 + v) / 2 ≤ LiuBangXiangYu.firstPlayerShare Q := by
  have h2 := two_mul_firstPlayerShare Q
  linarith

end

end Submission.Obl.toponly_low_many
