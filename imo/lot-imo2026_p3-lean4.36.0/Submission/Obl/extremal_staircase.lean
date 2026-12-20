import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

/-! # `Submission.extremal_staircase` -/

namespace Submission.Obl.extremal_staircase

open LiuBangXiangYu

/-- `altSum l = l[0] - l[1] + l[2] - ...` -/
def altSum : List ℝ → ℝ
  | [] => 0
  | a :: l => a - altSum l

@[simp] theorem altSum_nil : altSum [] = 0 := rfl
@[simp] theorem altSum_cons (a : ℝ) (l : List ℝ) : altSum (a :: l) = a - altSum l := rfl

/-- `alt l` is the alternating sum of `l` in decreasing order. -/
noncomputable def alt (l : List ℝ) : ℝ := altSum (l.mergeSort (· ≥ ·))

theorem alt_perm {l l' : List ℝ} (h : l.Perm l') : alt l = alt l' := by
  haveI : Std.Antisymm (fun a b : ℝ => a ≥ b) := ⟨fun a b hab hba => le_antisymm hba hab⟩
  have h1 : (l.mergeSort (· ≥ ·)).Pairwise (fun a b : ℝ => a ≥ b) :=
    List.pairwise_mergeSort' (fun a b : ℝ => a ≥ b) l
  have h2 : (l'.mergeSort (· ≥ ·)).Pairwise (fun a b : ℝ => a ≥ b) :=
    List.pairwise_mergeSort' (fun a b : ℝ => a ≥ b) l'
  have hp : (l.mergeSort (· ≥ ·)).Perm (l'.mergeSort (· ≥ ·)) :=
    (List.mergeSort_perm l _).trans (h.trans (List.mergeSort_perm l' _).symm)
  exact congrArg altSum (List.Perm.eq_of_pairwise' h1 h2 hp)

theorem alt_cons_max (a : ℝ) (l : List ℝ) (h : ∀ b ∈ l, b ≤ a) : alt (a :: l) = a - alt l := by
  unfold alt
  have e1 : (a :: l).mergeSort (· ≥ ·) = (a :: l).insertionSort (fun x y : ℝ => x ≥ y) :=
    List.mergeSort_eq_insertionSort (fun x y : ℝ => x ≥ y) _
  have e2 : l.mergeSort (· ≥ ·) = l.insertionSort (fun x y : ℝ => x ≥ y) :=
    List.mergeSort_eq_insertionSort (fun x y : ℝ => x ≥ y) _
  rw [e1, e2, List.insertionSort_cons_of_forall_rel (fun x y : ℝ => x ≥ y) h, altSum_cons]


open LiuBangXiangYu

/-- sum of the entries at even positions of `l` (0-indexed). -/
def evenSum (l : List ℝ) : ℝ :=
  ((l.zipIdx.filter (fun p => p.2 % 2 = 0)).map (fun p => p.1)).sum
/-- sum of the entries at odd positions of `l` (0-indexed). -/
def oddSum (l : List ℝ) : ℝ :=
  ((l.zipIdx.filter (fun p => p.2 % 2 = 1)).map (fun p => p.1)).sum

theorem firstPlayerShare_eq_evenSum (l : List ℝ) :
    firstPlayerShare l = evenSum (l.mergeSort (· ≥ ·)) := rfl

theorem zipIdx_shift : ∀ (l : List ℝ) (n : ℕ),
    l.zipIdx (n + 1) = (l.zipIdx n).map (fun p => (p.1, p.2 + 1)) := by
  intro l
  induction l with
  | nil => intro n; simp
  | cons a l ih =>
    intro n
    rw [List.zipIdx_cons (i := n + 1), List.zipIdx_cons (i := n), List.map_cons, ih (n + 1)]

theorem filter_shift_even (L : List (ℝ × ℕ)) :
    ((L.map (fun p => (p.1, p.2 + 1))).filter (fun p => p.2 % 2 = 0)).map (fun p => p.1)
      = (L.filter (fun p => p.2 % 2 = 1)).map (fun p => p.1) := by
  rw [List.filter_map, List.map_map]
  have h : ((fun p : ℝ × ℕ => decide (p.2 % 2 = 0)) ∘ fun p => (p.1, p.2 + 1))
      = (fun p : ℝ × ℕ => decide (p.2 % 2 = 1)) := by
    funext p
    simp only [Function.comp_apply]
    have hp : (p.2 + 1) % 2 = 0 ↔ p.2 % 2 = 1 := by omega
    by_cases h1 : (p.2 + 1) % 2 = 0
    · rw [decide_eq_true h1, decide_eq_true (hp.1 h1)]
    · rw [decide_eq_false h1, decide_eq_false (fun h2 => h1 (hp.2 h2))]
  rw [h]
  rfl

theorem filter_shift_odd (L : List (ℝ × ℕ)) :
    ((L.map (fun p => (p.1, p.2 + 1))).filter (fun p => p.2 % 2 = 1)).map (fun p => p.1)
      = (L.filter (fun p => p.2 % 2 = 0)).map (fun p => p.1) := by
  rw [List.filter_map, List.map_map]
  have h : ((fun p : ℝ × ℕ => decide (p.2 % 2 = 1)) ∘ fun p => (p.1, p.2 + 1))
      = (fun p : ℝ × ℕ => decide (p.2 % 2 = 0)) := by
    funext p
    simp only [Function.comp_apply]
    have hp : (p.2 + 1) % 2 = 1 ↔ p.2 % 2 = 0 := by omega
    by_cases h1 : (p.2 + 1) % 2 = 1
    · rw [decide_eq_true h1, decide_eq_true (hp.1 h1)]
    · rw [decide_eq_false h1, decide_eq_false (fun h2 => h1 (hp.2 h2))]
  rw [h]
  rfl

theorem evenSum_cons (a : ℝ) (l : List ℝ) : evenSum (a :: l) = a + oddSum l := by
  unfold evenSum oddSum
  rw [List.zipIdx_cons, zipIdx_shift]
  have h0 : ((fun p : ℝ × ℕ => decide (p.2 % 2 = 0)) (a, 0)) = true := rfl
  rw [List.filter_cons, if_pos h0, List.map_cons, List.sum_cons, filter_shift_even]

theorem oddSum_cons (a : ℝ) (l : List ℝ) : oddSum (a :: l) = evenSum l := by
  unfold evenSum oddSum
  rw [List.zipIdx_cons, zipIdx_shift]
  have h0 : ¬ ((fun p : ℝ × ℕ => decide (p.2 % 2 = 1)) (a, 0)) = true := by
    simp [Nat.zero_mod]
  rw [List.filter_cons, if_neg h0, filter_shift_odd]

theorem evenSum_add_oddSum : ∀ (l : List ℝ), evenSum l + oddSum l = l.sum := by
  intro l
  induction l with
  | nil => simp [evenSum, oddSum]
  | cons a l ih =>
    rw [evenSum_cons, oddSum_cons, List.sum_cons]
    linarith

/-- `altSum` (defined on the given order) agrees with the `evenSum - oddSum` difference. -/
theorem evenSum_sub_oddSum : ∀ (l : List ℝ), evenSum l - oddSum l = altSum l := by
  intro l
  induction l with
  | nil => simp [evenSum, oddSum, altSum]
  | cons a l ih =>
    rw [evenSum_cons, oddSum_cons, altSum_cons]
    linarith

/-- The key identity: `2 * firstPlayerShare l = l.sum + alt l`. -/
theorem two_mul_firstPlayerShare (l : List ℝ) :
    2 * firstPlayerShare l = l.sum + alt l := by
  have h1 := evenSum_add_oddSum (l.mergeSort (· ≥ ·))
  have h2 := evenSum_sub_oddSum (l.mergeSort (· ≥ ·))
  have h3 : firstPlayerShare l = evenSum (l.mergeSort (· ≥ ·)) := rfl
  have h4 : (l.mergeSort (· ≥ ·)).sum = l.sum :=
    List.Perm.sum_eq (List.mergeSort_perm l _)
  have h5 : alt l = altSum (l.mergeSort (· ≥ ·)) := rfl
  rw [h3, h5, ← h4]
  linarith




/-! ## the decreasing geometric list -/

/-- `geomList c n = [2^(n-1) c, ..., 2c, c]`. -/
noncomputable def geomList (c : ℝ) (n : ℕ) : List ℝ :=
  (List.range n).reverse.map (fun i => (2 : ℝ) ^ i * c)

theorem geomList_succ (c : ℝ) (n : ℕ) :
    geomList c (n + 1) = (2 : ℝ) ^ n * c :: geomList c n := by
  unfold geomList
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append]
  simp

theorem geomList_le_head (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    ∀ b ∈ geomList c n, b ≤ (2 : ℝ) ^ n * c := by
  intro b hb
  unfold geomList at hb
  rw [List.mem_map] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  rw [List.mem_reverse, List.mem_range] at hi
  have h1 : (2:ℝ)^i ≤ (2:ℝ)^n := by
    apply pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith [hc, show (0:ℝ) < 2^i by positivity]

theorem geomList_sum (c : ℝ) : ∀ n : ℕ, (geomList c n).sum = ((2 : ℝ) ^ n - 1) * c := by
  intro n
  induction n with
  | zero => simp [geomList]
  | succ n ih =>
    rw [geomList_succ, List.sum_cons, ih]
    have h2 : (2:ℝ)^(n+1) = (2:ℝ)^n * 2 := pow_succ (2:ℝ) n
    rw [h2]; ring

theorem geomList_alt (c : ℝ) (hc : 0 ≤ c) : ∀ n : ℕ, 1 ≤ n →
    alt (geomList c n) = ((2 : ℝ) ^ n + (-1 : ℝ) ^ (n - 1)) / 3 * c := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with hn0 | hn'
    · subst hn0
      have h1 : geomList c 1 = [c] := by
        unfold geomList; simp
      rw [h1]
      simp [alt, altSum]
      ring
    · rw [geomList_succ, alt_cons_max _ _ (geomList_le_head c hc n), ih hn']
      have harith : (2:ℝ)^n * c - ((2:ℝ)^n + (-1:ℝ)^(n-1)) / 3 * c
          = ((2:ℝ)^(n+1) + (-1:ℝ)^n) / 3 * c := by
        obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        subst hk
        have e1 : k + 1 - 1 = k := by omega
        rw [e1]
        have h2 : (2:ℝ)^(k+1) = (2:ℝ)^k * 2 := pow_succ (2:ℝ) k
        have h3 : (2:ℝ)^(k+1+1) = (2:ℝ)^(k+1) * 2 := pow_succ (2:ℝ) (k+1)
        have h1 : (-1:ℝ)^(k+1) = -(-1:ℝ)^k := by rw [pow_succ]; ring
        rw [h2, h3, h1]
        try ring
      exact harith

/-- `firstPlayerShare` depends only on the multiset. -/
theorem firstPlayerShare_perm {l l' : List ℝ} (h : l.Perm l') :
    firstPlayerShare l = firstPlayerShare l' := by
  haveI : Std.Antisymm (fun a b : ℝ => a ≥ b) := ⟨fun a b hab hba => le_antisymm hba hab⟩
  have h3 : firstPlayerShare l = evenSum (l.mergeSort (· ≥ ·)) := rfl
  have h4 : firstPlayerShare l' = evenSum (l'.mergeSort (· ≥ ·)) := rfl
  have h1 : (l.mergeSort (· ≥ ·)).Pairwise (fun a b : ℝ => a ≥ b) :=
    List.pairwise_mergeSort' (fun a b : ℝ => a ≥ b) l
  have h2 : (l'.mergeSort (· ≥ ·)).Pairwise (fun a b : ℝ => a ≥ b) :=
    List.pairwise_mergeSort' (fun a b : ℝ => a ≥ b) l'
  have hp : (l.mergeSort (· ≥ ·)).Perm (l'.mergeSort (· ≥ ·)) :=
    (List.mergeSort_perm l _).trans (h.trans (List.mergeSort_perm l' _).symm)
  rw [h3, h4, List.Perm.eq_of_pairwise' h1 h2 hp]

end Submission.Obl.extremal_staircase

/-- The first-player share of a permutation of the geometric staircase. -/
theorem Submission.extremal_staircase (n : ℕ) (D : ℝ) (hn : 1 ≤ n) (hD : 0 < D)
    (L : List ℝ) (hL : List.Perm L (List.map (fun i => (2 : ℝ) ^ i / D) (List.range n))) :
    LiuBangXiangYu.firstPlayerShare L
      = (((2 : ℝ) ^ n - 1) + ((2 : ℝ) ^ n + (-1 : ℝ) ^ (n - 1)) / 3) / (2 * D) := by
  have hperm : L.Perm (Submission.Obl.extremal_staircase.geomList (1/D) n) := by
    refine hL.trans ?_
    have h1 : (List.map (fun i => (2 : ℝ) ^ i / D) (List.range n))
        = (List.range n).map (fun i => (2 : ℝ) ^ i * (1/D)) := by
      apply List.map_congr_left
      intro i _
      field_simp
    rw [h1]
    unfold Submission.Obl.extremal_staircase.geomList
    rw [List.map_reverse]
    exact (List.reverse_perm _).symm
  rw [Submission.Obl.extremal_staircase.firstPlayerShare_perm hperm]
  have hsum : (Submission.Obl.extremal_staircase.geomList (1/D) n).sum = ((2:ℝ)^n - 1) * (1/D) :=
    Submission.Obl.extremal_staircase.geomList_sum (1/D) n
  have halt : Submission.Obl.extremal_staircase.alt (Submission.Obl.extremal_staircase.geomList (1/D) n)
      = ((2:ℝ)^n + (-1:ℝ)^(n-1)) / 3 * (1/D) :=
    Submission.Obl.extremal_staircase.geomList_alt (1/D) (by positivity) n hn
  have h2 := Submission.Obl.extremal_staircase.two_mul_firstPlayerShare
    (Submission.Obl.extremal_staircase.geomList (1/D) n)
  rw [hsum, halt] at h2
  have hD' : D ≠ 0 := ne_of_gt hD
  field_simp at h2 ⊢
  linarith
