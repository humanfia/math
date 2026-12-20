import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.sorted_pair_form`

Sorted pair form: a list that is a permutation of equal pairs `x, x` plus possibly one
element `r ≥ 0` has a descending sort of the form `pairs ++ [r] ++ pairs`.

Main idea: sort `p` (descending) to `q`; split `q` at the threshold `r` into the part `> r`
and the part `≤ r`; doubling each part gives a descending sorted list in the required shape,
and it is a permutation of `L` by `mergeSort`'s permutation and uniqueness of the sorted
permutation.
-/

namespace Submission.Obl.sorted_pair_form

lemma mem_flatMap_pairs {l : List ℝ} {a : ℝ}
    (h : a ∈ l.flatMap (fun x => [x, x])) : a ∈ l := by
  rw [List.mem_flatMap] at h
  obtain ⟨b, hb, ha⟩ := h
  have hab : a = b := by simpa using ha
  simpa [hab] using hb

lemma pairwise_flatMap_pairs (l : List ℝ) (h : l.Pairwise (· ≥ ·)) :
    (l.flatMap (fun x => [x, x])).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp
  | cons y t ih =>
    rw [List.flatMap_cons]
    simp only [List.cons_append, List.nil_append]
    have hyt : ∀ a ∈ t, y ≥ a := (List.pairwise_cons.mp h).1
    have ht : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp h).2
    have ih' := ih ht
    have hyT : ∀ a ∈ t.flatMap (fun x => [x, x]), y ≥ a :=
      fun a ha => hyt a (mem_flatMap_pairs ha)
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact le_rfl
      · exact hyT a ha'
    · rw [List.pairwise_cons]
      exact ⟨hyT, ih'⟩

lemma dropWhile_le_of_pairwise (r : ℝ) (q : List ℝ) (h : q.Pairwise (· ≥ ·)) :
    ∀ z ∈ q.dropWhile (fun w => decide (r < w)), z ≤ r := by
  induction q with
  | nil => intro z hz; simp at hz
  | cons a t ih =>
    intro z hz
    by_cases ha : r < a
    · rw [List.dropWhile_cons_of_pos (p := fun w => decide (r < w)) (by simpa using ha)] at hz
      exact ih (List.pairwise_cons.mp h).2 z hz
    · rw [List.dropWhile_cons_of_neg (p := fun w => decide (r < w)) (by simpa using ha)] at hz
      have ha' : a ≤ r := not_lt.mp ha
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ha'
      · exact le_trans ((List.pairwise_cons.mp h).1 z hz') ha'

lemma pairwise_append_mid {X Y M : List ℝ} {r : ℝ}
    (hX : X.Pairwise (· ≥ ·)) (hY : Y.Pairwise (· ≥ ·))
    (h1 : ∀ z ∈ X, r ≤ z) (h2 : ∀ z ∈ Y, z ≤ r)
    (hM : M = [] ∨ M = [r]) :
    (X ++ M ++ Y).Pairwise (· ≥ ·) := by
  rcases hM with rfl | rfl
  · rw [List.append_nil, List.pairwise_append]
    exact ⟨hX, hY, fun a ha b hb => le_trans (h2 b hb) (h1 a ha)⟩
  · rw [List.append_assoc, List.pairwise_append]
    refine ⟨hX, ?_, ?_⟩
    · rw [List.pairwise_append]
      exact ⟨List.pairwise_singleton _ _, hY, fun a ha b hb => by
        rw [List.mem_singleton] at ha
        subst ha
        exact h2 b hb⟩
    · intro a ha b hb
      rcases List.mem_append.mp hb with hb | hb
      · rw [List.mem_singleton] at hb
        subst hb
        exact h1 a ha
      · exact le_trans (h2 b hb) (h1 a ha)

end Submission.Obl.sorted_pair_form

theorem Submission.sorted_pair_form : ∀ (L : List ℝ) (p : List ℝ) (r : ℝ), 0 ≤ r → List.Perm L (p.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r])) → ∃ (l1 l2 : List ℝ), L.mergeSort (· ≥ ·) = l1.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r]) ++ l2.flatMap (fun x => [x, x]) := by
  intro L p r hr hperm
  let q : List ℝ := p.mergeSort (· ≥ ·)
  let A : List ℝ := q.takeWhile (fun z => decide (r < z))
  let B : List ℝ := q.dropWhile (fun z => decide (r < z))
  have hq_sorted : q.Pairwise (· ≥ ·) := List.pairwise_mergeSort' _ _
  have hq_perm : q.Perm p := List.mergeSort_perm p _
  have hAB : A ++ B = q := List.takeWhile_append_dropWhile
  have hA_sorted : A.Pairwise (· ≥ ·) := by
    rw [← hAB] at hq_sorted
    exact (List.pairwise_append.mp hq_sorted).1
  have hB_sorted : B.Pairwise (· ≥ ·) := by
    rw [← hAB] at hq_sorted
    exact (List.pairwise_append.mp hq_sorted).2.1
  refine ⟨A, B, ?_⟩
  have hA_gt : ∀ z ∈ A.flatMap (fun x => [x, x]), r < z := by
    intro z hz
    have hzA : z ∈ A := Submission.Obl.sorted_pair_form.mem_flatMap_pairs hz
    have hz' := List.mem_takeWhile_imp hzA
    simpa using hz'
  have hB_le : ∀ z ∈ B.flatMap (fun x => [x, x]), z ≤ r := by
    intro z hz
    have hzB : z ∈ B := Submission.Obl.sorted_pair_form.mem_flatMap_pairs hz
    exact Submission.Obl.sorted_pair_form.dropWhile_le_of_pairwise r q hq_sorted z hzB
  have hS_sorted :
      (A.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r]) ++ B.flatMap (fun x => [x, x])).Pairwise (· ≥ ·) :=
    Submission.Obl.sorted_pair_form.pairwise_append_mid
      (Submission.Obl.sorted_pair_form.pairwise_flatMap_pairs A hA_sorted)
      (Submission.Obl.sorted_pair_form.pairwise_flatMap_pairs B hB_sorted)
      (fun z hz => le_of_lt (hA_gt z hz)) hB_le
      (by by_cases hr0 : r = 0
          · left; simp [hr0]
          · right; simp [hr0])
  have hflat : q.flatMap (fun x => [x, x]) =
      A.flatMap (fun x => [x, x]) ++ B.flatMap (fun x => [x, x]) := by
    rw [← hAB]
    exact List.flatMap_append
  have hS_perm :
      (A.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r]) ++ B.flatMap (fun x => [x, x])).Perm
        (p.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r])) := by
    have step1 :
        (A.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r]) ++ B.flatMap (fun x => [x, x])).Perm
          (A.flatMap (fun x => [x, x]) ++ (B.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r]))) := by
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    have step2 :
        (A.flatMap (fun x => [x, x]) ++ (B.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r]))).Perm
          (q.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r])) := by
      rw [← List.append_assoc, ← hflat]
    have step3 :
        (q.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r])).Perm
          (p.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r])) :=
      List.Perm.append_right _ (List.Perm.flatMap hq_perm (fun a _ => List.Perm.refl _))
    exact step1.trans (step2.trans step3)
  have hperm' :
      (L.mergeSort (· ≥ ·)).Perm
        (A.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r]) ++ B.flatMap (fun x => [x, x])) :=
    (List.mergeSort_perm L (· ≥ ·)).trans (hperm.trans hS_perm.symm)
  exact List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' _ L) hS_sorted hperm'
