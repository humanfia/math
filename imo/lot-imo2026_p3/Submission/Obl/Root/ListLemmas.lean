import ChallengeDeps
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Submission.Obl.Root

open LiuBangXiangYu

/-- Sum of the entries at even positions (0-indexed) of a list. -/
def evenSum : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: _ :: t => x + evenSum t

@[simp] lemma evenSum_nil : evenSum [] = 0 := rfl
@[simp] lemma evenSum_singleton (x : ℝ) : evenSum [x] = x := rfl
lemma evenSum_cons_cons (x y : ℝ) (t : List ℝ) : evenSum (x :: y :: t) = x + evenSum t := rfl

/-- Sum of the entries of `l` at positions congruent to `k` modulo 2 (the
`zipIdx`-filter-sum shape used by `firstPlayerShare`). -/
def parSum (l : List ℝ) (k : ℕ) : ℝ :=
  (((l.zipIdx k).filter (fun p => p.2 % 2 = 0)).map (fun p => p.1)).sum

@[simp] lemma parSum_nil (k : ℕ) : parSum [] k = 0 := by simp [parSum]

lemma parSum_singleton (x : ℝ) (k : ℕ) :
    parSum [x] k = if k % 2 = 0 then x else 0 := by
  by_cases hk : k % 2 = 0 <;> simp [parSum, List.zipIdx_cons, hk]

lemma parSum_cons_cons (x y : ℝ) (t : List ℝ) (k : ℕ) :
    parSum (x :: y :: t) k = (if k % 2 = 0 then x else y) + parSum t (k + 2) := by
  have h1 : ((k + 1) % 2 = 0) ↔ ¬ (k % 2 = 0) := by omega
  unfold parSum
  rw [List.zipIdx_cons, List.zipIdx_cons]
  by_cases hk : k % 2 = 0
  · have h1' : ¬ ((k + 1) % 2 = 0) := by omega
    simp [hk, h1']
  · have h1' : (k + 1) % 2 = 0 := by omega
    simp [hk, h1']

lemma parSum_shift : ∀ (l : List ℝ) (k : ℕ), parSum l (k + 2) = parSum l k
  | [], k => by simp
  | [x], k => by
      rw [parSum_singleton, parSum_singleton]
      have h : (k + 2) % 2 = k % 2 := by omega
      rw [h]
  | x :: y :: t, k => by
      rw [parSum_cons_cons, parSum_cons_cons]
      have h2 : (k + 2) % 2 = k % 2 := by omega
      rw [h2, parSum_shift t (k + 2)]

lemma parSum_zero_eq_evenSum : ∀ (l : List ℝ), parSum l 0 = evenSum l
  | [] => by simp
  | [x] => by simp [parSum_singleton]
  | x :: y :: t => by
      rw [parSum_cons_cons]
      simp only [Nat.zero_mod, ite_true, parSum_shift t 0, parSum_zero_eq_evenSum t,
        evenSum_cons_cons]

lemma firstPlayerShare_eq_evenSum (l : List ℝ) :
    firstPlayerShare l = evenSum (l.mergeSort (· ≥ ·)) := by
  unfold firstPlayerShare
  exact parSum_zero_eq_evenSum _

lemma evenSum_pairs : ∀ (l : List ℝ),
    evenSum (l.flatMap (fun x => [x, x])) = (l.flatMap (fun x => [x, x])).sum / 2
  | [] => by simp
  | x :: t => by
      rw [List.flatMap_cons]
      change evenSum (x :: x :: (t.flatMap (fun x => [x, x]))) =
        (x :: x :: (t.flatMap (fun x => [x, x]))).sum / 2
      rw [evenSum_cons_cons, evenSum_pairs t]
      simp only [List.sum_cons]
      ring

lemma evenSum_pairs_cons : ∀ (l : List ℝ) (r : ℝ),
    evenSum (l.flatMap (fun x => [x, x]) ++ [r]) =
      (l.flatMap (fun x => [x, x]) ++ [r]).sum / 2 + r / 2
  | [], r => by simp [evenSum]
  | x :: t, r => by
      rw [List.flatMap_cons]
      change evenSum (x :: x :: (t.flatMap (fun x => [x, x]) ++ [r])) =
        (x :: x :: (t.flatMap (fun x => [x, x]) ++ [r])).sum / 2 + r / 2
      rw [evenSum_cons_cons, evenSum_pairs_cons t r]
      simp only [List.sum_cons]
      ring

lemma evenSum_nonneg : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → 0 ≤ evenSum l
  | [], _ => by simp
  | [x], h => by simpa using h x (by simp)
  | x :: y :: t, h => by
      rw [evenSum_cons_cons]
      have hx : 0 ≤ x := h x (by simp)
      have ht : ∀ z ∈ t, 0 ≤ z := fun z hz => h z (by simp [hz])
      have := evenSum_nonneg t ht
      linarith

lemma evenSum_le_sum : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → evenSum l ≤ l.sum
  | [], _ => by simp
  | [x], h => by simp
  | x :: y :: t, h => by
      rw [evenSum_cons_cons]
      have hx : 0 ≤ x := h x (by simp)
      have hy : 0 ≤ y := h y (by simp)
      have ht : ∀ z ∈ t, 0 ≤ z := fun z hz => h z (by simp [hz])
      have ih := evenSum_le_sum t ht
      simp only [List.sum_cons]
      linarith

/-! ### `pieceLengths` -/

lemma pieceLengths_eq (S : Finset ℝ) :
    pieceLengths S = List.zipWith (fun a b => b - a)
      ((0 : ℝ) :: (S.sort (· ≤ ·) ++ [1])) (S.sort (· ≤ ·) ++ [1]) := rfl

lemma pieceLengths_sum_aux (x : ℝ) (t : List ℝ) :
    (List.zipWith (fun a b => b - a) (x :: (t ++ [1])) (t ++ [1])).sum = 1 - x := by
  induction t generalizing x with
  | nil => simp
  | cons a t ih =>
      simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons]
      rw [ih a]
      ring

lemma pieceLengths_sum_aux' (S : Finset ℝ) :
    (pieceLengths S).sum = 1 := by
  rw [pieceLengths_eq, pieceLengths_sum_aux 0]
  ring

lemma pieceLengths_length_eq (S : Finset ℝ) :
    (pieceLengths S).length = S.card + 1 := by
  rw [pieceLengths_eq, List.length_zipWith, List.length_cons, List.length_append,
    Finset.length_sort]
  simp only [List.length_cons, List.length_nil, Nat.add_zero]
  omega

lemma zipWith_sub_nonneg : ∀ (l : List ℝ), l.Pairwise (· ≤ ·) →
    ∀ x ∈ l.zipWith (fun a b => b - a) l.tail, 0 ≤ x
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, h => by
      intro x hx
      simp only [List.tail_cons, List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hab : a ≤ b := (List.pairwise_cons.mp h).1 b (by simp)
        linarith
      · exact zipWith_sub_nonneg (b :: t) (List.pairwise_cons.mp h).2 x hx

lemma pieceLengths_nonneg (S : Finset ℝ) (hS : ↑S ⊆ Set.Ioo (0 : ℝ) 1) :
    ∀ x ∈ pieceLengths S, 0 ≤ x := by
  rw [pieceLengths_eq]
  have hs_le : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort S.val (· ≤ ·)
  have hs_pos : ∀ y ∈ S.sort (· ≤ ·), (0 : ℝ) < y := by
    intro y hy
    exact (hS ((Finset.mem_sort (· ≤ ·)).mp hy)).1
  have hs_lt : ∀ y ∈ S.sort (· ≤ ·), y < 1 := by
    intro y hy
    exact (hS ((Finset.mem_sort (· ≤ ·)).mp hy)).2
  have hl : ((0 : ℝ) :: (S.sort (· ≤ ·) ++ [1])).Pairwise (· ≤ ·) := by
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun y hy => ?_, hs_le, ?_, fun a ha b hb => ?_⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact le_of_lt (hs_pos y hy)
      · simp only [List.mem_singleton] at hy
        subst hy; norm_num
    · exact List.pairwise_singleton _ _
    · simp only [List.mem_singleton] at hb
      subst hb
      linarith [hs_lt a ha]
  exact zipWith_sub_nonneg _ hl

end Submission.Obl.Root

namespace Submission.Obl.Root

open LiuBangXiangYu

lemma evenSum_flatMap_append (l1 : List ℝ) (X : List ℝ) :
    evenSum (l1.flatMap (fun x => [x, x]) ++ X) =
      (l1.flatMap (fun x => [x, x])).sum / 2 + evenSum X := by
  induction l1 with
  | nil => simp
  | cons x t ih =>
      rw [List.flatMap_cons]
      change evenSum (x :: x :: (t.flatMap (fun x => [x, x]) ++ X)) = _
      rw [evenSum_cons_cons, ih]
      simp only [List.sum_append, List.sum_cons, List.sum_nil]
      ring

lemma evenSum_cons_flatMap : ∀ (l2 : List ℝ) (r : ℝ),
    evenSum (r :: l2.flatMap (fun x => [x, x])) =
      r + (l2.flatMap (fun x => [x, x])).sum / 2
  | [], r => by simp
  | x :: t, r => by
      rw [List.flatMap_cons]
      change evenSum (r :: x :: x :: (t.flatMap (fun x => [x, x]))) = _
      rw [evenSum_cons_cons, evenSum_cons_flatMap t x]
      simp only [List.sum_append, List.sum_cons, List.sum_nil]
      ring

end Submission.Obl.Root
