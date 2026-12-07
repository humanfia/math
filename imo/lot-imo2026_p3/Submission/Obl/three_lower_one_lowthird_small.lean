import Mathlib
import ChallengeDeps
import Submission.Obl.toponly_low_many

open Submission.Obl.push_step_two

set_option linter.unusedVariables false

/-!
# `Submission.three_lower_one_lowthird_small`

The target for `n ≤ 3`: `n ≤ 2` is vacuous (the length hypotheses contradict `hlen`), and
`n = 3` is the finite sharp case.

## The `n = 3` case

With `c = 1/15` the hypotheses force the shape

* `G 0 = [c]`, `G 1 = [2c]`, `G 2 = [u, v]` with `u + v = 4c`,
* `G 3 = [t1, t2, t3]` with `t1 + t2 + t3 = 8c`, `t3 ≤ 2c` and `med(t) < 4c`,

so `flatten G` is a seven-element list of total `15c`.  Writing
`Y = sortD (flatten G) = y0 :: … :: y6` (decreasing), the alternating sum is

`alt = y0 - y1 + y2 - y3 + y4 - y5 + y6 = 15c - 2 * (y1 + y3 + y5)`,

so it suffices to bound the second, fourth and sixth largest entries by `X1 + X3 + X5 ≤ 7c`.
The rank bounds are obtained from counting: if at most `k` entries of a decreasing list exceed
`X`, then its `k`-th entry is at most `X` (`getElem_le_of_countP_le`), and the counts over the
explicit seven-element list are evaluated from

* `y3 ≤ 2c` (the entries `c`, `2c`, `min u v`, `min t` are `≤ 2c`),
* in the case `med ≤ max u v`: `y1 ≤ max u v` (only the largest of the `t`'s can exceed it)
  and `y5 ≤ max c (min u v)` (the entries `c` and `min u v` are below it),
* in the case `max u v < med`: `y1 ≤ med` and `y5 ≤ 5c - med` (from
  `max t + min t + med = t1 + t2 + t3 = 8c`).

Then `alt ≥ 15c - 2 * 7c = c`, and `2 * firstPlayerShare = sum + alt` with `sum = 1` gives the
claim.
-/

namespace Submission.Obl.three_lower_one_lowthird_small

lemma exists_eq_seven {L : List ℝ} (h : L.length = 7) :
    ∃ a b c d e f g : ℝ, L = [a, b, c, d, e, f, g] := by
  rcases L with _ | ⟨a, L⟩
  · simp at h
  rcases L with _ | ⟨b, L⟩
  · simp at h
  rcases L with _ | ⟨c, L⟩
  · simp at h
  rcases L with _ | ⟨d, L⟩
  · simp at h
  rcases L with _ | ⟨e, L⟩
  · simp at h
  rcases L with _ | ⟨f, L⟩
  · simp at h
  rcases L with _ | ⟨g, L⟩
  · simp at h
  rcases L with _ | ⟨x, L⟩
  · exact ⟨a, b, c, d, e, f, g, rfl⟩
  · simp at h

lemma getElem_le_of_countP_le {Y : List ℝ} (hY : Y.SortedGE) {X : ℝ} {k : ℕ}
    (hk : k < Y.length) (h : Y.countP (fun y => decide (X < y)) ≤ k) : Y[k] ≤ X := by
  rw [List.countP_eq_length_filter] at h
  by_contra hcon
  rw [not_le] at hcon
  have htake : (Y.take (k + 1)).filter (fun y => decide (X < y)) = Y.take (k + 1) := by
    rw [List.filter_eq_self]
    intro a ha
    rw [List.mem_take_iff_getElem] at ha
    obtain ⟨i, hi, hget⟩ := ha
    rw [decide_eq_true_eq]
    have hmono : Y[k]'hk ≤ Y[i] :=
      hY.getElem_ge_getElem_of_le (i := k) (j := i) (hi := hk) (hj := by omega) (by omega)
    rw [hget] at hmono
    linarith
  have hlen_take : (Y.take (k + 1)).length = k + 1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hge : k + 1 ≤ (Y.filter (fun y => decide (X < y))).length := by
    have hsplit : (Y.take (k + 1) ++ Y.drop (k + 1)).filter (fun y => decide (X < y))
        = Y.filter (fun y => decide (X < y)) := by rw [List.take_append_drop]
    rw [← hsplit, List.filter_append, List.length_append, htake, hlen_take]
    omega
  omega

lemma countP_singleton (X a : ℝ) :
    ([a].countP (fun y => decide (X < y))) = if X < a then 1 else 0 := by
  by_cases h : X < a <;> simp [List.countP_cons, h]

lemma countP_pair (X u v : ℝ) :
    ([u, v].countP (fun y => decide (X < y)))
      = (if X < u then 1 else 0) + (if X < v then 1 else 0) := by
  by_cases h1 : X < u <;> by_cases h2 : X < v <;> simp [List.countP_cons, h1, h2] <;> omega

lemma countP_triple (X t1 t2 t3 : ℝ) :
    ([t1, t2, t3].countP (fun y => decide (X < y)))
      = (if X < t1 then 1 else 0) + (if X < t2 then 1 else 0) + (if X < t3 then 1 else 0) := by
  by_cases h1 : X < t1 <;> by_cases h2 : X < t2 <;> by_cases h3 : X < t3 <;>
    simp [List.countP_cons, h1, h2, h3] <;> omega

lemma countP_seven (X c u v t1 t2 t3 : ℝ) :
    ([c, 2*c, u, v, t1, t2, t3].countP (fun y => decide (X < y)))
      = (if X < c then 1 else 0) + (if X < 2*c then 1 else 0)
        + (if X < u then 1 else 0) + (if X < v then 1 else 0)
        + (if X < t1 then 1 else 0) + (if X < t2 then 1 else 0) + (if X < t3 then 1 else 0) := by
  by_cases h1 : X < c <;> by_cases h2 : X < 2*c <;> by_cases h3 : X < u <;>
    by_cases h4 : X < v <;> by_cases h5 : X < t1 <;> by_cases h6 : X < t2 <;>
    by_cases h7 : X < t3 <;> simp [List.countP_cons, h1, h2, h3, h4, h5, h6, h7] <;> omega

lemma pair_countP_le_one (u v X : ℝ) (h : min u v ≤ X) :
    ([u, v].countP (fun y => decide (X < y))) ≤ 1 := by
  rw [countP_pair]
  by_cases hu : X < u
  · by_cases hv : X < v
    · exfalso
      rcases le_total u v with h' | h'
      · rw [min_eq_left h'] at h; linarith
      · rw [min_eq_right h'] at h; linarith
    · simp [hu, hv]
  · by_cases hv : X < v <;> simp [hu, hv]

lemma pair_countP_le_two (u v X : ℝ) :
    ([u, v].countP (fun y => decide (X < y))) ≤ 2 := by
  rw [countP_pair]
  by_cases hu : X < u <;> by_cases hv : X < v <;> simp [hu, hv]

lemma min_add_max' (a b : ℝ) : min a b + max a b = a + b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    ring

lemma med_pair12 (t1 t2 t3 : ℝ) :
    ¬ (max (min t1 t2) (min (max t1 t2) t3) < t1 ∧
        max (min t1 t2) (min (max t1 t2) t3) < t2) := by
  rintro ⟨h1, h2⟩
  have h3 : max (min t1 t2) (min (max t1 t2) t3) < min t1 t2 := lt_min h1 h2
  have h4 : min t1 t2 ≤ max (min t1 t2) (min (max t1 t2) t3) := le_max_left _ _
  linarith

lemma med_pair13 (t1 t2 t3 : ℝ) :
    ¬ (max (min t1 t2) (min (max t1 t2) t3) < t1 ∧
        max (min t1 t2) (min (max t1 t2) t3) < t3) := by
  rintro ⟨h1, h3⟩
  have h4 : max (min t1 t2) (min (max t1 t2) t3) < min (max t1 t2) t3 :=
    lt_min (lt_of_lt_of_le h1 (le_max_left t1 t2)) h3
  have h5 : min (max t1 t2) t3 ≤ max (min t1 t2) (min (max t1 t2) t3) := le_max_right _ _
  linarith

lemma med_pair23 (t1 t2 t3 : ℝ) :
    ¬ (max (min t1 t2) (min (max t1 t2) t3) < t2 ∧
        max (min t1 t2) (min (max t1 t2) t3) < t3) := by
  rintro ⟨h2, h3⟩
  have h4 : max (min t1 t2) (min (max t1 t2) t3) < min (max t1 t2) t3 :=
    lt_min (lt_of_lt_of_le h2 (le_max_right t1 t2)) h3
  have h5 : min (max t1 t2) t3 ≤ max (min t1 t2) (min (max t1 t2) t3) := le_max_right _ _
  linarith

lemma triple_countP_le_one (t1 t2 t3 X : ℝ)
    (hX : max (min t1 t2) (min (max t1 t2) t3) ≤ X) :
    ([t1, t2, t3].countP (fun y => decide (X < y))) ≤ 1 := by
  rw [countP_triple]
  by_cases h1 : X < t1
  · by_cases h2 : X < t2
    · exfalso
      exact med_pair12 t1 t2 t3 ⟨lt_of_le_of_lt hX h1, lt_of_le_of_lt hX h2⟩
    · by_cases h3 : X < t3
      · exfalso
        exact med_pair13 t1 t2 t3 ⟨lt_of_le_of_lt hX h1, lt_of_le_of_lt hX h3⟩
      · simp [h1, h2, h3]
  · by_cases h2 : X < t2
    · by_cases h3 : X < t3
      · exfalso
        exact med_pair23 t1 t2 t3 ⟨lt_of_le_of_lt hX h2, lt_of_le_of_lt hX h3⟩
      · simp [h1, h2, h3]
    · by_cases h3 : X < t3 <;> simp [h1, h2, h3]

lemma triple_countP_le_two (t1 t2 t3 X : ℝ)
    (hX : min t1 (min t2 t3) ≤ X) :
    ([t1, t2, t3].countP (fun y => decide (X < y))) ≤ 2 := by
  rw [countP_triple]
  by_cases h1 : X < t1 <;> by_cases h2 : X < t2 <;> by_cases h3 : X < t3
  · exfalso
    have hlt : X < min t1 (min t2 t3) := lt_min h1 (lt_min h2 h3)
    linarith
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]

lemma triple_countP_le_three (t1 t2 t3 X : ℝ) :
    ([t1, t2, t3].countP (fun y => decide (X < y))) ≤ 3 := by
  rw [countP_triple]
  by_cases h1 : X < t1 <;> by_cases h2 : X < t2 <;> by_cases h3 : X < t3 <;>
    simp [h1, h2, h3]

lemma med_le_max (t1 t2 t3 : ℝ) :
    max (min t1 t2) (min (max t1 t2) t3) ≤ max t1 (max t2 t3) := by
  apply max_le
  · exact le_trans (min_le_left _ _) (le_max_left _ _)
  · exact le_trans (min_le_right _ _) (le_trans (le_max_right t2 t3) (le_max_right t1 (max t2 t3)))

lemma triple_decomp (t1 t2 t3 : ℝ) :
    max t1 (max t2 t3) + min t1 (min t2 t3) + max (min t1 t2) (min (max t1 t2) t3)
      = t1 + t2 + t3 := by
  have hmm : min (min t1 t2) (min (max t1 t2) t3) = min t1 (min t2 t3) := by
    rw [← min_assoc (min t1 t2) (max t1 t2) t3]
    have h : min (min t1 t2) (max t1 t2) = min t1 t2 :=
      min_eq_left (le_trans (min_le_left _ _) (le_max_left _ _))
    rw [h, min_assoc]
  have h1 := min_add_max' (min t1 t2) (min (max t1 t2) t3)
  rw [hmm] at h1
  have h2 := min_add_max' (max t1 t2) t3
  rw [max_assoc] at h2
  have h3 := min_add_max' t1 t2
  linarith

lemma min_triple_le (c t1 t2 t3 : ℝ) (hc : 0 < c) (hts : t1 + t2 + t3 = 8 * c)
    (ht3 : t3 ≤ 2 * c) (hmid : 2 * max (min t1 t2) (min (max t1 t2) t3) < 8 * c) :
    min t1 (min t2 t3) ≤ 5 * c - max (min t1 t2) (min (max t1 t2) t3) := by
  have hdec := triple_decomp t1 t2 t3
  have hmed4 : max (min t1 t2) (min (max t1 t2) t3) < 4 * c := by linarith
  have hm3 : min t1 (min t2 t3) ≤ t3 := le_trans (min_le_right _ _) (min_le_right _ _)
  have h2c : min t1 (min t2 t3) ≤ 2 * c := le_trans hm3 ht3
  have hMmed : max (min t1 t2) (min (max t1 t2) t3) ≤ max t1 (max t2 t3) := med_le_max t1 t2 t3
  rcases le_or_gt (max (min t1 t2) (min (max t1 t2) t3)) (3 * c) with h3 | h3
  · linarith
  · linarith

/-! ## The seven-element bound -/

theorem alt_seven (c : ℝ) (hc : 0 < c) (u v t1 t2 t3 : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 4 * c) (hts : t1 + t2 + t3 = 8 * c)
    (ht3 : t3 ≤ 2 * c)
    (hmid : 2 * max (min t1 t2) (min (max t1 t2) t3) < 8 * c) :
    c ≤ alt [c, 2 * c, u, v, t1, t2, t3] := by
  have hminle0 : min t1 (min t2 t3) ≤ 5 * c - max (min t1 t2) (min (max t1 t2) t3) :=
    min_triple_le c t1 t2 t3 hc hts ht3 hmid
  set med := max (min t1 t2) (min (max t1 t2) t3) with hmed
  have hmed4 : med < 4 * c := by linarith
  have hminle : min t1 (min t2 t3) ≤ 5 * c - med := by
    rw [hmed]
    exact hminle0
  set L : List ℝ := [c, 2 * c, u, v, t1, t2, t3] with hL
  have hL7 : L.length = 7 := by rw [hL]; simp
  have hYlen : (sortD L).length = 7 := by rw [List.Perm.length_eq (sortD_perm L), hL7]
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, hY⟩ := exists_eq_seven hYlen
  have hYsort : ([y0, y1, y2, y3, y4, y5, y6] : List ℝ).SortedGE := by
    rw [← hY]; exact sortD_sorted L
  have hYperm : ([y0, y1, y2, y3, y4, y5, y6] : List ℝ).Perm L := by
    rw [← hY]; exact sortD_perm L
  have hsumY : y0 + y1 + y2 + y3 + y4 + y5 + y6 = 15 * c := by
    have h1 : ([y0, y1, y2, y3, y4, y5, y6] : List ℝ).sum = L.sum := hYperm.sum_eq
    simp only [List.sum_cons, List.sum_nil] at h1
    have h2 : L.sum = 15 * c := by
      rw [hL]; simp only [List.sum_cons, List.sum_nil]; linarith
    linarith
  have halt : alt L = y0 - y1 + y2 - y3 + y4 - y5 + y6 := by
    show altSum (sortD L) = _
    rw [hY]
    simp only [altSum_cons, altSum_nil]
    ring
  have hrankL : ∀ (X : ℝ) (k : ℕ) (hk : k < 7), L.countP (fun y => decide (X < y)) ≤ k →
      ([y0, y1, y2, y3, y4, y5, y6] : List ℝ)[k]'(by simpa using hk) ≤ X := by
    intro X k hk h
    refine getElem_le_of_countP_le hYsort (by simpa using hk) ?_
    rw [hYperm.countP_eq (fun y => decide (X < y))]
    exact h
  have hq2 : 2 * c ≤ max u v := by
    have h1 : u ≤ max u v := le_max_left _ _
    have h2 : v ≤ max u v := le_max_right _ _
    linarith
  have hminuv2 : min u v ≤ 2 * c := by
    have h1 : min u v ≤ u := min_le_left _ _
    have h2 : min u v ≤ v := min_le_right _ _
    linarith
  have hminuv_max : min u v ≤ max u v := le_trans (min_le_left _ _) (le_max_left _ _)
  have hcount3 : L.countP (fun y => decide (2 * c < y)) ≤ 3 := by
    rw [hL, countP_seven]
    have e1 : (if 2 * c < c then (1:ℕ) else 0) = 0 := by
      have h : ¬ (2 * c < c) := by linarith
      simp [h]
    have e2 : (if 2 * c < 2 * c then (1:ℕ) else 0) = 0 := by
      have h : ¬ (2 * c < 2 * c) := lt_irrefl _
      simp [h]
    have ep : (if 2 * c < u then (1:ℕ) else 0) + (if 2 * c < v then (1:ℕ) else 0) ≤ 1 := by
      rw [← countP_pair]
      exact pair_countP_le_one u v (2*c) hminuv2
    have et : (if 2 * c < t1 then (1:ℕ) else 0) + (if 2 * c < t2 then (1:ℕ) else 0)
        + (if 2 * c < t3 then (1:ℕ) else 0) ≤ 2 := by
      rw [← countP_triple]
      exact triple_countP_le_two t1 t2 t3 (2*c)
        (le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) ht3)
    rw [e1, e2]
    omega
  rcases le_or_gt med (max u v) with hcase | hcase
  · -- Case A: med ≤ max u v
    have hcount1 : L.countP (fun y => decide (max u v < y)) ≤ 1 := by
      rw [hL, countP_seven]
      have e1 : (if max u v < c then (1:ℕ) else 0) = 0 := by
        have h : ¬ (max u v < c) := by linarith
        simp [h]
      have e2 : (if max u v < 2 * c then (1:ℕ) else 0) = 0 := by
        have h : ¬ (max u v < 2 * c) := by linarith
        simp [h]
      have e3 : (if max u v < u then (1:ℕ) else 0) = 0 := by
        have h : ¬ (max u v < u) := not_lt.mpr (le_max_left _ _)
        simp [h]
      have e4 : (if max u v < v then (1:ℕ) else 0) = 0 := by
        have h : ¬ (max u v < v) := not_lt.mpr (le_max_right _ _)
        simp [h]
      have et : (if max u v < t1 then (1:ℕ) else 0) + (if max u v < t2 then (1:ℕ) else 0)
          + (if max u v < t3 then (1:ℕ) else 0) ≤ 1 := by
        rw [← countP_triple]
        exact triple_countP_le_one t1 t2 t3 (max u v) hcase
      rw [e1, e2, e3, e4]
      omega
    have hcount5 : L.countP (fun y => decide (max c (min u v) < y)) ≤ 5 := by
      rw [hL, countP_seven]
      have e1 : (if max c (min u v) < c then (1:ℕ) else 0) = 0 := by
        have h : ¬ (max c (min u v) < c) := not_lt.mpr (le_max_left _ _)
        simp [h]
      have e2 : (if max c (min u v) < 2 * c then (1:ℕ) else 0) ≤ 1 := by
        by_cases h : max c (min u v) < 2 * c <;> simp [h]
      have ep : (if max c (min u v) < u then (1:ℕ) else 0)
          + (if max c (min u v) < v then (1:ℕ) else 0) ≤ 1 := by
        rw [← countP_pair]
        exact pair_countP_le_one u v (max c (min u v)) (le_max_right _ _)
      have et : (if max c (min u v) < t1 then (1:ℕ) else 0)
          + (if max c (min u v) < t2 then (1:ℕ) else 0)
          + (if max c (min u v) < t3 then (1:ℕ) else 0) ≤ 3 := by
        rw [← countP_triple]
        exact triple_countP_le_three t1 t2 t3 (max c (min u v))
      rw [e1]
      omega
    have hy1 : y1 ≤ max u v := by
      have h1 := hrankL (max u v) 1 (by norm_num) hcount1
      simpa using h1
    have hy3 : y3 ≤ 2 * c := by
      have h1 := hrankL (2 * c) 3 (by norm_num) hcount3
      simpa using h1
    have hy5 : y5 ≤ max c (min u v) := by
      have h1 := hrankL (max c (min u v)) 5 (by norm_num) hcount5
      simpa using h1
    have hmin0 : 0 ≤ min u v := le_min hu hv
    have hX : max u v + 2 * c + max c (min u v) ≤ 7 * c := by
      have hmax : max c (min u v) ≤ c + min u v := by
        apply max_le
        · linarith
        · linarith
      have hmp : min u v + max u v = 4 * c := by
        rw [min_add_max']
        exact huv
      linarith
    rw [halt]
    linarith
  · -- Case B: max u v < med
    have hcount1 : L.countP (fun y => decide (med < y)) ≤ 1 := by
      rw [hL, countP_seven]
      have e1 : (if med < c then (1:ℕ) else 0) = 0 := by
        have h : ¬ (med < c) := by linarith
        simp [h]
      have e2 : (if med < 2 * c then (1:ℕ) else 0) = 0 := by
        have h : ¬ (med < 2 * c) := by linarith
        simp [h]
      have e3 : (if med < u then (1:ℕ) else 0) = 0 := by
        have h : ¬ (med < u) := by linarith [le_max_left u v]
        simp [h]
      have e4 : (if med < v then (1:ℕ) else 0) = 0 := by
        have h : ¬ (med < v) := by linarith [le_max_right u v]
        simp [h]
      have et : (if med < t1 then (1:ℕ) else 0) + (if med < t2 then (1:ℕ) else 0)
          + (if med < t3 then (1:ℕ) else 0) ≤ 1 := by
        rw [← countP_triple]
        exact triple_countP_le_one t1 t2 t3 med le_rfl
      rw [e1, e2, e3, e4]
      omega
    have hcount5 : L.countP (fun y => decide (5 * c - med < y)) ≤ 5 := by
      rw [hL, countP_seven]
      have e1 : (if 5 * c - med < c then (1:ℕ) else 0) = 0 := by
        have h : ¬ (5 * c - med < c) := by linarith
        simp [h]
      have e2 : (if 5 * c - med < 2 * c then (1:ℕ) else 0) ≤ 1 := by
        by_cases h : 5 * c - med < 2 * c <;> simp [h]
      have ep : (if 5 * c - med < u then (1:ℕ) else 0)
          + (if 5 * c - med < v then (1:ℕ) else 0) ≤ 2 := by
        rw [← countP_pair]
        exact pair_countP_le_two u v (5 * c - med)
      have et : (if 5 * c - med < t1 then (1:ℕ) else 0)
          + (if 5 * c - med < t2 then (1:ℕ) else 0)
          + (if 5 * c - med < t3 then (1:ℕ) else 0) ≤ 2 := by
        rw [← countP_triple]
        exact triple_countP_le_two t1 t2 t3 (5 * c - med) hminle
      rw [e1]
      omega
    have hy1 : y1 ≤ med := by
      have h1 := hrankL med 1 (by norm_num) hcount1
      simpa using h1
    have hy3 : y3 ≤ 2 * c := by
      have h1 := hrankL (2 * c) 3 (by norm_num) hcount3
      simpa using h1
    have hy5 : y5 ≤ 5 * c - med := by
      have h1 := hrankL (5 * c - med) 5 (by norm_num) hcount5
      simpa using h1
    rw [halt]
    linarith

end Submission.Obl.three_lower_one_lowthird_small

open Submission.Obl.three_lower_one_lowthird_small
open Submission.Obl.push_step_two

theorem Submission.three_lower_one_lowthird_small : ∀ (n : ℕ), 0 < n + 1 → ∀ (G : Fin (n + 1) → List ℝ) (t1 t2 t3 : ℝ), (∀ (j : Fin (n + 1)), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1)) → (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * (n + 1) - 1 → (∀ (j : Fin (n + 1)), (j : ℕ) = n → 3 ≤ (G j).length) → (∃ (j : Fin (n + 1)), (j : ℕ) < n ∧ 2 ≤ (G j).length) → (∀ (j : Fin (n + 1)), (j : ℕ) = n → (G j).length = 3) → (∀ (j : Fin (n + 1)), (j : ℕ) < n - 1 → (G j).length = 1) → (∀ (j : Fin (n + 1)), (j : ℕ) = n - 1 → (G j).length = 2) → (∀ (m' : ℕ), 0 < m' → m' < n + 1 → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → G (Fin.last n) = [t1, t2, t3] → 2 * max (min t1 t2) (min (max t1 t2) t3) < (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) - ((2 : ℝ) ^ (n - 2) + 2 * (-1 : ℝ) ^ (n - 2)) / (3 * ((2 : ℝ) ^ (n + 1) - 1)) → t3 ≤ (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) → (n ≤ 3) → (1 + ((2 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ (n + 1) - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro n hn G t1 t2 t3 hsum hpos hlen htop3 hsplit htop3eq hsingle htwo hIH hlast hmid ht3 hnle
  have hn3 : n = 3 := by
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · have hlenval : (List.ofFn G).flatten.length = ∑ j : Fin (n + 1), (G j).length := by
        rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
        simp only [Function.comp_apply]
      interval_cases n
      · exfalso
        have h3 : (G (0 : Fin 1)).length = 3 := htop3eq _ rfl
        have h2 : (G (0 : Fin 1)).length = 2 := htwo _ rfl
        omega
      · exfalso
        have h3 : (G (1 : Fin 2)).length = 3 := htop3eq _ (by simp)
        have h2 : (G (0 : Fin 2)).length = 2 := htwo _ (by simp)
        rw [hlenval, Fin.sum_univ_two, h2, h3] at hlen
        omega
      · exfalso
        have h0 : (G (0 : Fin 3)).length = 1 := hsingle _ (by simp)
        have h1 : (G (1 : Fin 3)).length = 2 := htwo _ (by simp)
        have h2 : (G (2 : Fin 3)).length = 3 := htop3eq _ (by simp)
        rw [hlenval, Fin.sum_univ_three, h0, h1, h2] at hlen
        omega
    · omega
  subst hn3
  obtain ⟨x0, hx0⟩ := List.length_eq_one_iff.mp (hsingle (0 : Fin 4) (by simp))
  obtain ⟨x1, hx1⟩ := List.length_eq_one_iff.mp (hsingle (1 : Fin 4) (by simp))
  obtain ⟨u, v, huv_eq⟩ := List.length_eq_two.mp (htwo (2 : Fin 4) (by simp))
  have hG3 : G (3 : Fin 4) = [t1, t2, t3] := by simpa using hlast
  have hx0v : x0 = 1 / 15 := by
    have h := hsum (0 : Fin 4)
    rw [hx0] at h
    simp only [List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero, pow_zero] at h
    norm_num at h ⊢
    exact h
  have hx1v : x1 = 2 * (1 / 15) := by
    have h := hsum (1 : Fin 4)
    rw [hx1] at h
    simp only [List.sum_cons, List.sum_nil, add_zero] at h
    norm_num at h ⊢
    exact h
  have huv15 : u + v = 4 * (1 / 15) := by
    have h := hsum (2 : Fin 4)
    rw [huv_eq] at h
    simp only [List.sum_cons, List.sum_nil, add_zero] at h
    norm_num at h ⊢
    exact h
  have hts15 : t1 + t2 + t3 = 8 * (1 / 15) := by
    have h := hsum (3 : Fin 4)
    rw [hG3] at h
    simp only [List.sum_cons, List.sum_nil, add_zero] at h
    norm_num at h ⊢
    linarith
  have ht3' : t3 ≤ 2 * (1 / 15) := by
    have h := ht3
    norm_num at h ⊢
    exact h
  have hmid' : 2 * max (min t1 t2) (min (max t1 t2) t3) < 8 * (1 / 15) := by
    have h := hmid
    have h1 : (2 : ℝ) ^ 3 / ((2 : ℝ) ^ (3 + 1) - 1)
        - ((2 : ℝ) ^ (3 - 2) + 2 * (-1 : ℝ) ^ (3 - 2)) / (3 * ((2 : ℝ) ^ (3 + 1) - 1)) = 8 * (1 / 15) := by
      norm_num
    linarith
  have hu : 0 ≤ u := by
    have h := hpos (2 : Fin 4) u (by rw [huv_eq]; simp)
    linarith
  have hv : 0 ≤ v := by
    have h := hpos (2 : Fin 4) v (by rw [huv_eq]; simp)
    linarith
  have hN : (List.ofFn G).flatten.length = 7 := by
    have hlenval : (List.ofFn G).flatten.length = ∑ j : Fin 4, (G j).length := by
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp_apply]
    have h0 : (G (0 : Fin 4)).length = 1 := hsingle _ (by simp)
    have h1 : (G (1 : Fin 4)).length = 1 := hsingle _ (by simp)
    have h2 : (G (2 : Fin 4)).length = 2 := htwo _ (by simp)
    have h3 : (G (3 : Fin 4)).length = 3 := htop3eq _ (by simp)
    rw [hlenval, Fin.sum_univ_four, h0, h1, h2, h3]
  have hLg : (List.ofFn G).flatten = [x0, x1, u, v, t1, t2, t3] := by
    have hof : (List.ofFn G : List (List ℝ)) = [G 0, G 1, G 2, G 3] := by
      simp [List.ofFn_succ]
    rw [hof, hx0, hx1, huv_eq, hG3]
    simp
  have hsumflat : ((List.ofFn G).flatten).sum = 1 := by
    have hsumval : (List.ofFn G).flatten.sum = ∑ j : Fin 4, (G j).sum := by
      rw [List.sum_flatten, List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp_apply]
    rw [hsumval]
    have h1 : ∀ j : Fin 4, (G j).sum = (2 : ℝ) ^ (j : ℕ) / 15 := by
      intro j
      rw [hsum j]
      norm_num
    simp only [h1]
    rw [Fin.sum_univ_four]
    norm_num
  have halt : (1 / 15 : ℝ) ≤ alt ((List.ofFn G).flatten) := by
    have h := alt_seven (1 / 15) (by norm_num) u v t1 t2 t3 hu hv huv15 hts15 ht3' hmid'
    rw [hLg, hx0v, hx1v]
    exact h
  have hmain := Submission.Obl.toponly_low_many.firstPlayerShare_ge_of_alt halt hsumflat
  rw [hN]
  have hgoal : (1 + ((2 : ℝ) ^ (2 * (3 + 1) - 7) + (-1 : ℝ) ^ (2 * (3 + 1) - 7 - 1))
      / (3 * ((2 : ℝ) ^ (3 + 1) - 1))) / 2 = 8 / 15 := by norm_num
  rw [hgoal]
  have hmain' : (1 + 1 / 15 : ℝ) / 2 = 8 / 15 := by norm_num
  linarith [hmain, hmain']
