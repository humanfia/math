import Mathlib
import ChallengeDeps
import Submission.Obl.geom_core_top
import Submission.Obl.toponly_all_ge
set_option linter.unusedVariables false

/-!
# A generalized alternating-sum lower bound

For `c > 0`, bins `B 0, …, B (m-1)` of positive reals with `(B j).sum ≤ 2^j c`,
`N = |flatten B| ≤ 2m`, the alternating sum of the decreasing sort of
`flatten B` is at least `F(2m-N) c - delta`, where
`delta = (2^m - 1) c - Σ_j (B j).sum` and `F(t) = (2^t - (-1)^t)/3`.

This is the generalized bound of the tree's o032 thread (x0075's 20:56Z post,
x0071's core lemma), proved here by strong induction on `m` with an inner
strong induction on `N`.
-/

namespace Submission.Obl.many_cut_three_near_one

open Submission.Obl.geom_core_top
open Submission.Obl.toponly_all_ge (sum_flatten_ofFn geom_sum_two_fin)

noncomputable section

/-! ## The extremal sequence -/

/-- `Fp t = (2^t - (-1)^t)/3`.  Thus `Fp 0 = 0`, `Fp 1 = 1`, `Fp 2 = 1`, `Fp 3 = 3`, … -/
def Fp (t : ℕ) : ℝ := ((2 : ℝ) ^ t - (-1 : ℝ) ^ t) / 3

@[simp] lemma Fp_zero : Fp 0 = 0 := by unfold Fp; norm_num

lemma Fp_succ (t : ℕ) : Fp (t + 1) = 2 * Fp t + (-1 : ℝ) ^ t := by
  have h2 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by rw [pow_succ]; ring
  have h1 : (-1 : ℝ) ^ (t + 1) = -((-1 : ℝ) ^ t) := by rw [pow_succ]; ring
  simp only [Fp, h2, h1]
  ring

lemma Fp_diff (t : ℕ) :
    Fp (t + 1) - Fp t = ((2 : ℝ) ^ t + 2 * (-1 : ℝ) ^ t) / 3 := by
  have h2 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by rw [pow_succ]; ring
  have h1 : (-1 : ℝ) ^ (t + 1) = -((-1 : ℝ) ^ t) := by rw [pow_succ]; ring
  simp only [Fp, h2, h1]
  ring

lemma Fp_one : Fp 1 = 1 := by unfold Fp; norm_num

lemma Fp_two : Fp 2 = 1 := by unfold Fp; norm_num

/-- `2 Fp t = Fp (t+1) + (-1)^(t+1)`. -/
lemma two_mul_Fp (t : ℕ) : 2 * Fp t = Fp (t + 1) + (-1 : ℝ) ^ (t + 1) := by
  have h := Fp_succ t
  have h1 : (-1 : ℝ) ^ (t + 1) = -((-1 : ℝ) ^ t) := by rw [pow_succ]; ring
  rw [h1]; linarith

lemma Fp_nonneg (t : ℕ) : 0 ≤ Fp t := by
  unfold Fp
  have h1 : (-1 : ℝ) ^ t ≤ 1 := by
    rcases Nat.even_or_odd t with he | ho
    · simp [Even.neg_one_pow he]
    · simp [Odd.neg_one_pow ho]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  linarith

/-- `Fp` is nondecreasing. -/
lemma Fp_mono (t : ℕ) : Fp t ≤ Fp (t + 1) := by
  have h := Fp_diff t
  have h3 : 0 ≤ ((2 : ℝ) ^ t + 2 * (-1 : ℝ) ^ t) / 3 := by
    rcases Nat.even_or_odd t with he | ho
    · rw [Even.neg_one_pow he]
      positivity
    · rw [Odd.neg_one_pow ho]
      have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at ho)
      have h2 : (2 : ℝ) ^ t ≥ 2 := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
      linarith
  linarith

lemma Fp_le_succ_of_le {s t : ℕ} (h : s ≤ t) : Fp s ≤ Fp t := by
  induction t with
  | zero =>
      have h0 : s = 0 := by omega
      subst h0; exact le_rfl
  | succ t ih =>
      rcases Nat.lt_or_ge s (t + 1) with hlt | hge
      · exact le_trans (ih (by omega)) (Fp_mono t)
      · have hst : s = t + 1 := by omega
        subst hst; exact le_rfl

lemma Fp_one_le (t : ℕ) (ht : 1 ≤ t) : 1 ≤ Fp t := by
  have h1 : Fp 1 ≤ Fp t := Fp_le_succ_of_le ht
  rw [Fp_one] at h1
  exact h1

/-- For even `t ≥ 2`, the gap `Fp (t+1) - Fp t` is at least `2`. -/
lemma Fp_gap_ge_two (t : ℕ) (ht : 2 ≤ t) (he : t % 2 = 0) :
    2 ≤ Fp (t + 1) - Fp t := by
  rw [Fp_diff]
  have h1 : (-1 : ℝ) ^ t = 1 := Even.neg_one_pow (Nat.even_iff.mpr he)
  rw [h1]
  have h2 : (2 : ℝ) ^ t ≥ 4 := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
  linarith

/-- For odd `t ≥ 1`, the gap `Fp (t+1) - Fp t` is nonnegative. -/
lemma Fp_gap_nonneg (t : ℕ) (ho : t % 2 = 1) :
    0 ≤ Fp (t + 1) - Fp t := by
  rw [Fp_diff]
  have h1 : (-1 : ℝ) ^ t = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr ho)
  rw [h1]
  have ht : 1 ≤ t := by omega
  have h2 : (2 : ℝ) ^ t ≥ 2 := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
  linarith

/-! ## List lemmas -/

lemma sum_pos_of_pos {L : List ℝ} (hne : L ≠ []) (h : ∀ x ∈ L, 0 < x) : 0 < L.sum := by
  match L with
  | [] => exact absurd rfl hne
  | x :: t =>
    rw [List.sum_cons]
    have hx : 0 < x := h x (by simp)
    have ht : 0 ≤ t.sum := sum_nonneg_of_pos t (fun y hy => h y (by simp [hy]))
    linarith

lemma sum_map_mul (r : ℝ) (L : List ℝ) :
    (L.map (fun x => x * r)).sum = L.sum * r := by
  induction L with
  | nil => simp
  | cons a t ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih]; ring

lemma altAux_eq_alternatingSum : ∀ l : List ℝ, altAux l = l.alternatingSum
  | [] => rfl
  | [x] => rfl
  | x :: y :: t => by
      rw [altAux_cons_cons]
      show x - y + altAux t = x + -y + t.alternatingSum
      rw [altAux_eq_alternatingSum t]
      ring

lemma altSort_eq_alternatingSum (L : List ℝ) :
    altSort L = (L.mergeSort (· ≥ ·)).alternatingSum := by
  unfold altSort
  exact altAux_eq_alternatingSum _

/-- `altAux` of a list appended with a single entry. -/
lemma altAux_append_singleton (L : List ℝ) (x : ℝ) :
    altAux (L ++ [x]) = altAux L + (-1 : ℝ) ^ L.length * x := by
  induction L with
  | nil => simp [altAux]
  | cons a t ih =>
      rw [List.cons_append, altAux_cons, ih, List.length_cons, pow_succ, altAux_cons]
      ring

/-- `altAux` scales. -/
lemma altAux_map_mul (r : ℝ) : ∀ L : List ℝ,
    altAux (L.map (fun x => x * r)) = altAux L * r
  | [] => by simp [altAux]
  | [x] => by simp [altAux]
  | x :: y :: t => by
      rw [List.map_cons, List.map_cons, altAux_cons_cons, altAux_cons_cons,
        altAux_map_mul r t]
      ring

lemma sortedGE_map_mul {r : ℝ} (hr : 0 ≤ r) {L : List ℝ} (hL : L.SortedGE) :
    (L.map (fun x => x * r)).SortedGE := by
  rw [List.sortedGE_iff_pairwise] at *
  exact List.Pairwise.map (fun x => x * r) (fun a b hab => by
    show a * r ≥ b * r
    exact mul_le_mul_of_nonneg_right hab hr) hL

lemma altSort_map_mul {r : ℝ} (hr : 0 ≤ r) (L : List ℝ) :
    altSort (L.map (fun x => x * r)) = altSort L * r := by
  unfold altSort
  have hsort : (L.map (fun x => x * r)).mergeSort (· ≥ ·)
      = (L.mergeSort (· ≥ ·)).map (fun x => x * r) := by
    refine List.Perm.eq_of_sortedGE (List.sortedGE_mergeSort) ?_ ?_
    · exact sortedGE_map_mul hr (List.sortedGE_mergeSort)
    · exact (List.mergeSort_perm _ _).trans
        ((List.mergeSort_perm L _).map (fun x => x * r)).symm
  rw [hsort, altAux_map_mul]

/-- Sorting `L ++ [x]` when `x` is a global minimum. -/
lemma mergeSort_append_singleton_min {L : List ℝ} {x : ℝ} (h : ∀ z ∈ L, x ≤ z) :
    (L ++ [x]).mergeSort (· ≥ ·) = L.mergeSort (· ≥ ·) ++ [x] := by
  refine List.Perm.eq_of_sortedGE (List.sortedGE_mergeSort) ?_ ?_
  · rw [List.sortedGE_append]
    refine ⟨List.sortedGE_mergeSort, ?_, ?_⟩
    · rw [List.sortedGE_iff_pairwise]; simp
    · intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact h a ((List.mergeSort_perm L _).mem_iff.mp ha)
  · exact (List.mergeSort_perm _ _).trans
      (List.Perm.append_right [x] (List.mergeSort_perm L _).symm)

/-- The append-min rule for the alternating sum of the decreasing sort. -/
lemma altSort_append_singleton_min {L : List ℝ} {x : ℝ} (h : ∀ z ∈ L, x ≤ z) :
    altSort (L ++ [x]) = altSort L + (-1 : ℝ) ^ L.length * x := by
  unfold altSort
  rw [mergeSort_append_singleton_min h, altAux_append_singleton,
    List.Perm.length_eq (List.mergeSort_perm L _)]

/-- Inserting a nonnegative entry at the end changes `altSort` by at most that entry. -/
lemma altSort_append_singleton_lipschitz {L : List ℝ} (hL : ∀ z ∈ L, 0 ≤ z)
    {b : ℝ} (hb : 0 ≤ b) :
    altSort L - b ≤ altSort (L ++ [b]) := by
  have h0 : altSort (L ++ [(0 : ℝ)]) = altSort L := by
    have h := altSort_append_singleton_min (L := L) (x := 0) (fun z hz => hL z hz)
    simpa using h
  have hlip := altSort_append_lipschitz L hL 0 b le_rfl hb
  rw [h0] at hlip
  rw [abs_le] at hlip
  linarith [hlip.1]

/-- Appending a nonnegative list changes `altSort` by at most its sum (lower bound). -/
lemma altSort_append_ge {L M : List ℝ} (hL : ∀ z ∈ L, 0 ≤ z)
    (hM : ∀ z ∈ M, 0 ≤ z) :
    altSort L - M.sum ≤ altSort (L ++ M) := by
  induction M generalizing L with
  | nil => simp
  | cons b M ih =>
      have hb : 0 ≤ b := hM b (by simp)
      have hL' : ∀ z ∈ L ++ [b], 0 ≤ z := by
        intro z hz
        rcases List.mem_append.mp hz with h | h
        · exact hL z h
        · rw [List.mem_singleton] at h; subst h; exact hb
      have hM' : ∀ z ∈ M, 0 ≤ z := fun z hz => hM z (by simp [hz])
      have ih' := ih hL' hM'
      have hstep := altSort_append_singleton_lipschitz hL hb
      have hassoc : L ++ (b :: M) = (L ++ [b]) ++ M := by simp
      rw [hassoc, List.sum_cons]
      linarith

end

end Submission.Obl.many_cut_three_near_one

namespace Submission.Obl.many_cut_three_near_one

open Submission.Obl.geom_core_top

noncomputable section

/-! ## Flattening and block permutations -/

lemma flatten_map_map (f : ℝ → ℝ) : ∀ l : List (List ℝ),
    (l.map (List.map f)).flatten = l.flatten.map f
  | [] => rfl
  | a :: t => by
      rw [List.map_cons, List.flatten_cons, List.flatten_cons, flatten_map_map f t,
        List.map_append]

/-- `(ofFn B).set i X = ofFn (Function.update B i X)`. -/
lemma ofFn_set {m : ℕ} (B : Fin m → List ℝ) (i : Fin m) (X : List ℝ) :
    (List.ofFn B).set i.val X = List.ofFn (Function.update B i X) := by
  apply List.ext_getElem
  · simp [List.length_set]
  · intro k h1 h2
    have h1' : k < m := by simpa [List.length_set] using h1
    rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
    by_cases hik : k = i.val
    · subst hik
      simp
    · have hne : (⟨k, h1'⟩ : Fin m) ≠ i := by
        intro h; exact hik (congrArg Fin.val h)
      rw [if_neg (by omega : ¬ (i.val = k))]
      exact (Function.update_of_ne hne X B).symm

/-- Replacing block `i` by `a ++ b` when it was `a ++ q :: b` and appending `q`
gives a permutation of the flattening. -/
lemma perm_flatten_set_append :
    ∀ (L : List (List ℝ)) (i : ℕ) (a b : List ℝ) (q : ℝ),
      L[i]? = some (a ++ q :: b) →
      List.Perm ((L.set i (a ++ b)).flatten ++ [q]) L.flatten
  | [], i, a, b, q, h => by simp at h
  | x :: t, 0, a, b, q, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [List.set_cons_zero, List.flatten_cons, List.flatten_cons]
      have e : (a ++ b) ++ t.flatten ++ [q] = a ++ ((b ++ t.flatten) ++ [q]) := by
        simp [List.append_assoc]
      have e2 : (a ++ q :: b) ++ t.flatten = a ++ (q :: (b ++ t.flatten)) := by
        simp [List.append_assoc]
      rw [e, e2]
      exact List.Perm.append_left a (List.perm_append_singleton q (b ++ t.flatten))
  | x :: t, i + 1, a, b, q, h => by
      rw [List.getElem?_cons_succ] at h
      rw [List.set_cons_succ, List.flatten_cons, List.flatten_cons]
      rw [show x ++ (t.set i (a ++ b)).flatten ++ [q]
            = x ++ ((t.set i (a ++ b)).flatten ++ [q]) by simp [List.append_assoc]]
      exact List.Perm.append_left x (perm_flatten_set_append t i a b q h)

/-- Removing one occurrence of `q` from block `i` of `ofFn B`: the flattening of
the modified configuration plus `q` is a permutation of the old flattening. -/
lemma perm_flatten_update {m : ℕ} (B : Fin m → List ℝ) (i : Fin m) (a b : List ℝ) (q : ℝ)
    (h : B i = a ++ q :: b) :
    List.Perm ((List.ofFn (Function.update B i (a ++ b))).flatten ++ [q])
      (List.ofFn B).flatten := by
  rw [← ofFn_set B i (a ++ b)]
  apply perm_flatten_set_append
  rw [List.getElem?_ofFn, dif_pos i.isLt]
  congr 2

/-- Swapping two blocks of `ofFn B` leaves the flattening a permutation. -/
lemma perm_flatten_swap {m : ℕ} (B : Fin m → List ℝ) (i j : Fin m) :
    List.Perm ((List.ofFn (fun k => B (Equiv.swap i j k))).flatten) (List.ofFn B).flatten :=
  (Equiv.Perm.ofFn_comp_perm (Equiv.swap i j) B).flatten

/-! ## Parity of `(-1)^n` -/

lemma neg_one_pow_sq (b : ℕ) : ((-1 : ℝ) ^ b) ^ 2 = 1 := by
  rcases Nat.even_or_odd b with hb | hb
  · rw [Even.neg_one_pow hb]; norm_num
  · rw [Odd.neg_one_pow hb]; norm_num

lemma neg_one_pow_eq_of_add_eq_even {a b n : ℕ} (h : a + b = 2 * n) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have h2 : (-1 : ℝ) ^ (a + b) = 1 := by rw [h, pow_mul]; norm_num
  have h3 : (-1 : ℝ) ^ (a + b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := pow_add ..
  have h4 := neg_one_pow_sq b
  calc (-1 : ℝ) ^ a = (-1 : ℝ) ^ a * 1 := by ring
    _ = (-1 : ℝ) ^ a * ((-1 : ℝ) ^ b) ^ 2 := by rw [h4]
    _ = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ b := by ring
    _ = 1 * (-1 : ℝ) ^ b := by rw [← h3, h2]
    _ = (-1 : ℝ) ^ b := by ring

lemma neg_one_pow_eq_neg_of_add_eq_odd {a b n : ℕ} (h : a + b = 2 * n + 1) :
    (-1 : ℝ) ^ a = -(-1 : ℝ) ^ b := by
  have h2 : (-1 : ℝ) ^ (a + b) = -1 := by
    rw [h, pow_succ, pow_mul]; norm_num
  have h3 : (-1 : ℝ) ^ (a + b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := pow_add ..
  have h4 := neg_one_pow_sq b
  calc (-1 : ℝ) ^ a = (-1 : ℝ) ^ a * 1 := by ring
    _ = (-1 : ℝ) ^ a * ((-1 : ℝ) ^ b) ^ 2 := by rw [h4]
    _ = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ b := by ring
    _ = (-1) * (-1 : ℝ) ^ b := by rw [← h3, h2]
    _ = -(-1 : ℝ) ^ b := by ring

end

end Submission.Obl.many_cut_three_near_one

