import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.geom_core_top
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open LiuBangXiangYu Submission.Obl.push_step_two

/-!
# `Submission.three_lower_one_bigmid`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.three_lower_one_bigmid`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/three_lower_one_bigmid/`
belong to this obligation.
-/

namespace Submission.Obl.three_lower_one_bigmid

noncomputable section

open LiuBangXiangYu
open Submission.Obl.push_step_two

/-! ## Toolkit: sorting and alternating sums -/

/-- Equal up to permutation means equal after sorting. -/
lemma sortD_congr {A B : List ℝ} (h : A.Perm B) : sortD A = sortD B :=
  List.Perm.eq_of_sortedGE (sortD_sorted A) (sortD_sorted B)
    ((sortD_perm A).trans (h.trans (sortD_perm B).symm))

/-- A list whose head dominates it is its own descending sort. -/
lemma sortD_cons_of_forall_le {a : ℝ} {L : List ℝ} (h : ∀ x ∈ L, x ≤ a) :
    sortD (a :: L) = a :: sortD L := by
  have hs : (a :: sortD L).SortedGE :=
    sortedGE_cons (sortD_sorted L)
      (fun x hx => h x ((sortD_perm L).mem_iff.mp hx))
  have hp : List.Perm (sortD (a :: L)) (a :: sortD L) :=
    (sortD_perm (a :: L)).trans (List.Perm.cons a (sortD_perm L)).symm
  exact List.Perm.eq_of_sortedGE (sortD_sorted (a :: L)) hs hp

/-- Appending two elements `x ≤ y` that dominate the list. -/
lemma sortD_append_two_of_le {L : List ℝ} {x y : ℝ}
    (hx : ∀ z ∈ L, z ≤ x) (hxy : x ≤ y) :
    sortD (L ++ [x, y]) = y :: x :: sortD L := by
  have h1 : L ++ [x, y] = (L ++ [x]) ++ [y] := by simp
  rw [h1, sortD_append_singleton_of_forall_le (L := L ++ [x]) (A := y) ?_]
  · rw [sortD_append_singleton_of_forall_le (L := L) (A := x) hx]
  · intro z hz
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · exact le_trans (hx z hz) hxy
    · rw [List.mem_singleton] at hz
      subst hz
      exact hxy

/-- `geom_core_top`'s alternating sum agrees with ours. -/
lemma altAux_eq_altSum : ∀ l : List ℝ, geom_core_top.altAux l = altSum l
  | [] => rfl
  | [x] => by simp [geom_core_top.altAux, altSum]
  | x :: y :: t => by
      rw [geom_core_top.altAux_cons_cons, altSum_cons, altSum_cons, altAux_eq_altSum t]
      ring

lemma altSort_eq_alt (L : List ℝ) : geom_core_top.altSort L = alt L := by
  have h : geom_core_top.altSort L = altSum (sortD L) := by
    unfold geom_core_top.altSort sortD
    rw [altAux_eq_altSum]
  rw [h]
  rfl

/-- Appending the minimum `0` to a nonnegative list leaves the alternating sum. -/
lemma sortD_append_zero {L : List ℝ} (h0 : ∀ x ∈ L, 0 ≤ x) :
    sortD (L ++ [0]) = sortD L ++ [0] := by
  have hs : (sortD L ++ [0]).SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    rw [List.pairwise_append]
    refine ⟨List.sortedGE_iff_pairwise.mp (sortD_sorted L), by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact h0 a ((sortD_perm L).mem_iff.mp ha)
  have hp : List.Perm (sortD (L ++ [0])) (sortD L ++ [0]) :=
    (sortD_perm (L ++ [0])).trans
      (List.Perm.append_right [0] (sortD_perm L)).symm
  exact List.Perm.eq_of_sortedGE (sortD_sorted (L ++ [0])) hs hp

/-- Inserting one element into a nonnegative decreasing list changes the
alternating sum by at most that element. -/
lemma alt_bounds_append_singleton {L : List ℝ} (hL : L.SortedGE)
    (h0 : ∀ x ∈ L, 0 ≤ x) {x : ℝ} (hx : 0 ≤ x) :
    altSum L - x ≤ alt (L ++ [x]) ∧ alt (L ++ [x]) ≤ altSum L + x := by
  have hlip := geom_core_top.altSort_append_lipschitz L h0 0 x le_rfl hx
  simp only [sub_zero] at hlip
  have e0 : geom_core_top.altSort (L ++ [0]) = altSum L := by
    rw [altSort_eq_alt]
    unfold alt
    rw [sortD_append_zero h0, altSum_append]
    have hsd : sortD L = L :=
      List.Perm.eq_of_sortedGE (sortD_sorted L) hL (sortD_perm L)
    rw [hsd]
    simp
  have e1 : geom_core_top.altSort (L ++ [x]) = alt (L ++ [x]) := altSort_eq_alt _
  rw [e0, e1] at hlip
  have h := abs_le.mp hlip
  constructor <;> linarith [h.1, h.2]

/-- Inserting three pieces `p ≥ q ≥ r` into a decreasing list `a :: Q'` (with
`Q'` below both `a` and `q`) lowers the alternating sum by at most
`p + q + r - 2 q`: the three leading elements contribute `2 q - (p + q + r)`
net, and the last piece `r` is inserted below everything else. -/
lemma alt_append_three_le (a p q r : ℝ) (Q' : List ℝ)
    (hQ' : Q'.SortedGE) (ha : ∀ x ∈ Q', x ≤ a) (hQ'q : ∀ x ∈ Q', x ≤ q)
    (ha0 : 0 ≤ a) (hQ'0 : ∀ x ∈ Q', 0 ≤ x)
    (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 ≤ r) :
    altSum (a :: Q') + (2 * q - (p + q + r)) ≤ alt ((a :: Q') ++ [p, q, r]) := by
  have hMq : ∀ z ∈ Q' ++ [r], z ≤ q := by
    intro z hz
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · exact hQ'q z hz
    · rw [List.mem_singleton] at hz
      subst hz
      exact hqr
  have hpermB : List.Perm ((Q' ++ [r]) ++ [q, p]) (Q' ++ [p, q, r]) := by
    rw [List.append_assoc Q' [r] [q, p]]
    exact List.Perm.append_left _ (List.reverse_perm [p, q, r])
  have h2 : sortD (Q' ++ [p, q, r]) = p :: q :: sortD (Q' ++ [r]) := by
    rw [← sortD_congr hpermB, sortD_append_two_of_le hMq hpq]
  by_cases hA : q ≥ a
  · -- case A: `q` dominates the whole lower list
    have hMq' : ∀ z ∈ (a :: Q') ++ [r], z ≤ q := by
      intro z hz
      rw [List.mem_append] at hz
      rcases hz with hz | hz
      · rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hA
        · exact hQ'q z hz
      · rw [List.mem_singleton] at hz
        subst hz
        exact hqr
    have hperm : List.Perm (((a :: Q') ++ [r]) ++ [q, p]) ((a :: Q') ++ [p, q, r]) := by
      rw [List.append_assoc (a :: Q') [r] [q, p]]
      exact List.Perm.append_left _ (List.reverse_perm [p, q, r])
    have hsort : sortD ((a :: Q') ++ [p, q, r]) = p :: q :: sortD ((a :: Q') ++ [r]) := by
      rw [← sortD_congr hperm, sortD_append_two_of_le hMq' hpq]
    have halt : alt ((a :: Q') ++ [p, q, r]) = p - q + alt ((a :: Q') ++ [r]) := by
      unfold alt
      rw [hsort]
      simp only [altSum_cons]
      ring
    have hnn : ∀ z ∈ a :: Q', 0 ≤ z := by
      intro z hz
      rw [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha0
      · exact hQ'0 z hz
    have hlip := (alt_bounds_append_singleton (L := a :: Q')
      (sortedGE_cons hQ' ha) hnn hr).1
    linarith
  · have haq : a > q := lt_of_not_ge hA
    by_cases hB : a ≥ p
    · -- case B: `a` is still the largest element
      have hall : ∀ z ∈ Q' ++ [p, q, r], z ≤ a := by
        intro z hz
        rw [List.mem_append] at hz
        rcases hz with hz | hz
        · exact ha z hz
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact hB
          · exact le_trans hpq hB
          · exact le_trans (le_trans hqr hpq) hB
      have h1 : sortD ((a :: Q') ++ [p, q, r]) = a :: sortD (Q' ++ [p, q, r]) := by
        rw [List.cons_append]
        exact sortD_cons_of_forall_le hall
      have hsort : sortD ((a :: Q') ++ [p, q, r]) = a :: p :: q :: sortD (Q' ++ [r]) := by
        rw [h1, h2]
      have halt : alt ((a :: Q') ++ [p, q, r]) = a - p + q - alt (Q' ++ [r]) := by
        unfold alt
        rw [hsort]
        simp only [altSum_cons]
        ring
      have hlip := (alt_bounds_append_singleton (L := Q') hQ' hQ'0 hr).2
      have hcons : altSum (a :: Q') = a - altSum Q' := by rw [altSum_cons]
      linarith
    · -- case C: `q < a < p`
      have hap : a < p := lt_of_not_ge hB
      have hpermC : List.Perm ((a :: Q') ++ [p, q, r]) (p :: a :: (Q' ++ [q, r])) := by
        rw [List.cons_append]
        refine (List.Perm.cons a ?_).trans (List.Perm.swap p a (Q' ++ [q, r]))
        simpa using List.perm_middle (l₁ := Q') (a := p) (l₂ := [q, r])
      have hpall : ∀ z ∈ a :: (Q' ++ [q, r]), z ≤ p := by
        intro z hz
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact le_of_lt hap
        · rw [List.mem_append] at hz
          rcases hz with hz | hz
          · exact le_trans (le_trans (hQ'q z hz) (le_of_lt haq)) (le_of_lt hap)
          · rw [List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact le_trans (le_of_lt haq) (le_of_lt hap)
            · rw [List.mem_singleton] at hz
              subst hz
              exact le_trans (le_trans hqr (le_of_lt haq)) (le_of_lt hap)
      have h1 : sortD ((a :: Q') ++ [p, q, r]) = p :: sortD (a :: (Q' ++ [q, r])) := by
        rw [sortD_congr hpermC]
        exact sortD_cons_of_forall_le hpall
      have haall : ∀ z ∈ Q' ++ [q, r], z ≤ a := by
        intro z hz
        rw [List.mem_append] at hz
        rcases hz with hz | hz
        · exact le_trans (hQ'q z hz) (le_of_lt haq)
        · rw [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact le_of_lt haq
          · rw [List.mem_singleton] at hz
            subst hz
            exact le_trans hqr (le_of_lt haq)
      have h2' : sortD (a :: (Q' ++ [q, r])) = a :: sortD (Q' ++ [q, r]) :=
        sortD_cons_of_forall_le haall
      have hpermC2 : List.Perm ((Q' ++ [r]) ++ [q]) (Q' ++ [q, r]) := by
        rw [List.append_assoc Q' [r] [q]]
        exact List.Perm.append_left _ (List.reverse_perm [q, r])
      have h3 : sortD (Q' ++ [q, r]) = q :: sortD (Q' ++ [r]) := by
        rw [← sortD_congr hpermC2, sortD_append_singleton_of_forall_le hMq]
      have hsort : sortD ((a :: Q') ++ [p, q, r]) = p :: a :: q :: sortD (Q' ++ [r]) := by
        rw [h1, h2', h3]
      have halt : alt ((a :: Q') ++ [p, q, r]) = p - a + q - alt (Q' ++ [r]) := by
        unfold alt
        rw [hsort]
        simp only [altSum_cons]
        ring
      have hlip := (alt_bounds_append_singleton (L := Q') hQ' hQ'0 hr).2
      have hcons : altSum (a :: Q') = a - altSum Q' := by rw [altSum_cons]
      linarith

end

end Submission.Obl.three_lower_one_bigmid

namespace Submission.Obl.three_lower_one_bigmid

/-- The three entries of a list, sorted decreasingly, are its maximum, its
median and its minimum. -/
lemma perm_three_max_med_min (a b c : ℝ) :
    List.Perm [a, b, c]
      [max (max a b) c, max (min a b) (min (max a b) c), min (min a b) c] := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · -- a ≤ b ≤ c
      have hac : a ≤ c := le_trans hab hbc
      have h1 : max (max a b) c = c := by simp [hab, hbc]
      have h2 : max (min a b) (min (max a b) c) = b := by simp [hab, hbc]
      have h3 : min (min a b) c = a := by simp [hab, hbc, hac]
      rw [h1, h2, h3]
      exact (List.reverse_perm [a, b, c]).symm
    · rcases le_total a c with hac | hca
      · -- a ≤ c ≤ b
        have h1 : max (max a b) c = b := by simp [hab, hcb]
        have h2 : max (min a b) (min (max a b) c) = c := by simp [hab, hcb, hac]
        have h3 : min (min a b) c = a := by simp [hab, hcb, hac]
        rw [h1, h2, h3]
        exact (List.Perm.swap a b [c]).symm |>.trans
          (List.Perm.cons b (List.Perm.swap a c []).symm)
      · -- c ≤ a ≤ b
        have h1 : max (max a b) c = b := by simp [hab, hcb]
        have h2 : max (min a b) (min (max a b) c) = a := by simp [hab, hcb, hca]
        have h3 : min (min a b) c = c := by simp [hab, hcb, hca]
        rw [h1, h2, h3]
        exact (List.Perm.swap a b [c]).symm
  · rcases le_total a c with hac | hca
    · -- b ≤ a ≤ c
      have hbc : b ≤ c := le_trans hba hac
      have h1 : max (max a b) c = c := by simp [hba, hac]
      have h2 : max (min a b) (min (max a b) c) = a := by simp [hba, hac]
      have h3 : min (min a b) c = b := by simp [hba, hac, hbc]
      rw [h1, h2, h3]
      exact ((List.Perm.swap c a [b]).symm.trans
        (List.Perm.cons a (List.Perm.swap c b []).symm)).symm
    · rcases le_total b c with hbc | hcb
      · -- b ≤ c ≤ a
        have h1 : max (max a b) c = a := by simp [hba, hca, hbc]
        have h2 : max (min a b) (min (max a b) c) = c := by simp [hba, hca, hbc]
        have h3 : min (min a b) c = b := by simp [hba, hca, hbc]
        rw [h1, h2, h3]
        exact List.Perm.cons a (List.Perm.swap b c []).symm
      · -- c ≤ b ≤ a
        have h1 : max (max a b) c = a := by simp [hba, hca, hcb]
        have h2 : max (min a b) (min (max a b) c) = b := by simp [hba, hca, hcb]
        have h3 : min (min a b) c = c := by simp [hba, hca, hcb]
        rw [h1, h2, h3]

/-- `2^k = 2 * 2^(k-1)` for `k ≥ 1`. -/
lemma two_pow_eq_two_mul {k : ℕ} (hk : 1 ≤ k) : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
  have hk' : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  calc (2 : ℝ) ^ k = (2 : ℝ) ^ ((k - 1) + 1) := by rw [hk']
    _ = (2 : ℝ) ^ (k - 1) * 2 := pow_succ _ _
    _ = 2 * (2 : ℝ) ^ (k - 1) := by ring

/-- `2^m - 1` is positive for `m ≥ 1`. -/
lemma two_pow_sub_one_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
  have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  norm_num at h1
  linarith

end Submission.Obl.three_lower_one_bigmid

open Submission.Obl.three_lower_one_bigmid

theorem Submission.three_lower_one_bigmid : ∀ (n : ℕ), 0 < n + 1 → ∀ (G : Fin (n + 1) → List ℝ) (t1 t2 t3 : ℝ), (∀ (j : Fin (n + 1)), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1)) → (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * (n + 1) - 1 → (∀ (j : Fin (n + 1)), (j : ℕ) = n → 3 ≤ (G j).length) → (∃ (j : Fin (n + 1)), (j : ℕ) < n ∧ 2 ≤ (G j).length) → (∀ (j : Fin (n + 1)), (j : ℕ) = n → (G j).length = 3) → (∀ (j : Fin (n + 1)), (j : ℕ) < n - 1 → (G j).length = 1) → (∀ (j : Fin (n + 1)), (j : ℕ) = n - 1 → (G j).length = 2) → (∀ (m' : ℕ), 0 < m' → m' < n + 1 → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → G (Fin.last n) = [t1, t2, t3] → 2 * max (min t1 t2) (min (max t1 t2) t3) ≥ (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) - ((2 : ℝ) ^ (n - 2) + 2 * (-1 : ℝ) ^ (n - 2)) / (3 * ((2 : ℝ) ^ (n + 1) - 1)) → (1 + ((2 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ (n + 1) - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro n hn G t1 t2 t3 hsum hpos hlen h3len hex htop3 hsingle htwo hIH hlast hbig
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h2 : (G 0).length = 2 := htwo 0 (by simp)
    have h3 : (G 0).length = 3 := htop3 0 (by simp)
    omega
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  subst hk
  set D : ℝ := (2 : ℝ) ^ (k + 2) - 1 with hDdef
  have hDpos : 0 < D := by
    rw [hDdef]
    exact two_pow_sub_one_pos (by omega)
  set Gtop : List ℝ := G (Fin.last (k + 1)) with hGtopdef
  set G2 : List ℝ := G (Fin.castSucc (Fin.last k)) with hG2def
  set Bf : List (List ℝ) := List.ofFn (fun i : Fin k => G (Fin.castSucc (Fin.castSucc i))) with hBfdef
  set B : List ℝ := Bf.flatten with hBdef
  set G' : Fin (k + 1) → List ℝ := fun i => G (Fin.castSucc i) with hG'def
  set L : List ℝ := (List.ofFn G').flatten with hLdef
  have hsplit1 : List.ofFn G = List.ofFn G' ++ [Gtop] := by
    rw [hG'def, hGtopdef]
    exact List.ofFn_succ_last (f := G)
  have hsplit2 : List.ofFn G' = Bf ++ [G2] := by
    rw [hG'def, hBfdef, hG2def]
    exact List.ofFn_succ_last (f := fun i : Fin (k + 1) => G (Fin.castSucc i))
  have hflat : (List.ofFn G).flatten = L ++ Gtop := by
    rw [hsplit1, List.flatten_append, List.flatten_singleton, hLdef]
  have hLsplit : L = B ++ G2 := by
    rw [hLdef, hsplit2, List.flatten_append, List.flatten_singleton, hBdef]
  have hGtop3 : Gtop = [t1, t2, t3] := by
    rw [hGtopdef]
    exact hlast
  have hGtoplen : Gtop.length = 3 := by rw [hGtop3]; simp
  have hG2len : G2.length = 2 := by
    rw [hG2def]
    apply htwo
    simp
  have hBflen : B.length = k := by
    rw [hBdef, hBfdef, List.length_flatten]
    rw [show List.map List.length (List.ofFn (fun i : Fin k => G (Fin.castSucc (Fin.castSucc i))))
        = List.ofFn (fun i : Fin k => (G (Fin.castSucc (Fin.castSucc i))).length) from by
      rw [List.map_ofFn]; rfl]
    rw [List.sum_ofFn]
    have h1 : ∀ i : Fin k, (G (Fin.castSucc (Fin.castSucc i))).length = 1 := by
      intro i
      apply hsingle
      simp only [Fin.val_castSucc]
      omega
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => h1 i)]
    simp
  have hN : (List.ofFn G).flatten.length = k + 5 := by
    rw [hflat, List.length_append, hLsplit, List.length_append, hBflen, hG2len, hGtoplen]
  have hk2 : 2 ≤ k := by omega

  obtain ⟨u1, u2, hG2eq⟩ : ∃ u1 u2, G2 = [u1, u2] := List.length_eq_two.mp hG2len
  have hu1pos : 0 < u1 := by
    apply hpos (Fin.castSucc (Fin.last k))
    rw [← hG2def, hG2eq]
    simp
  have hu2pos : 0 < u2 := by
    apply hpos (Fin.castSucc (Fin.last k))
    rw [← hG2def, hG2eq]
    simp
  have husum : u1 + u2 = (2 : ℝ) ^ k / D := by
    have h1 : G2.sum = (2 : ℝ) ^ k / D := by
      have h2 := hsum (Fin.castSucc (Fin.last k))
      rw [← hG2def] at h2
      rw [hDdef]
      simpa using h2
    rw [hG2eq] at h1
    simpa using h1
  have hBmem : ∀ x ∈ B, ∃ i : Fin k, x = (2 : ℝ) ^ (i : ℕ) / D := by
    intro x hx
    rw [hBdef, hBfdef, List.mem_flatten] at hx
    obtain ⟨bs, hbs, hxb⟩ := hx
    rw [List.mem_ofFn] at hbs
    obtain ⟨i, rfl⟩ := hbs
    have hlen1 : (G (Fin.castSucc (Fin.castSucc i))).length = 1 := by
      apply hsingle
      simp only [Fin.val_castSucc]
      omega
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hlen1
    have hxy : x = y := by rw [hy] at hxb; simpa using hxb
    have hsum' : (G (Fin.castSucc (Fin.castSucc i))).sum = (2 : ℝ) ^ (i : ℕ) / D := by
      have h2 := hsum (Fin.castSucc (Fin.castSucc i))
      rw [hDdef]
      simpa using h2
    refine ⟨i, ?_⟩
    rw [hxy, ← hsum', hy]
    simp
  have hBpos : ∀ x ∈ B, 0 < x := by
    intro x hx
    obtain ⟨i, rfl⟩ := hBmem x hx
    exact div_pos (pow_pos (by norm_num) _) hDpos
  have hBle : ∀ x ∈ B, x ≤ (2 : ℝ) ^ (k - 1) / D := by
    intro x hx
    obtain ⟨i, rfl⟩ := hBmem x hx
    exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (le_of_lt hDpos)
  have hBsum : B.sum = ((2 : ℝ) ^ k - 1) / D := by
    rw [hBdef, hBfdef, List.sum_flatten]
    rw [show List.map List.sum (List.ofFn (fun i : Fin k => G (Fin.castSucc (Fin.castSucc i))))
        = List.ofFn (fun i : Fin k => (G (Fin.castSucc (Fin.castSucc i))).sum) from by
      rw [List.map_ofFn]; rfl]
    rw [List.sum_ofFn]
    have hterm : ∀ i : Fin k, (G (Fin.castSucc (Fin.castSucc i))).sum = (2 : ℝ) ^ (i : ℕ) / D := by
      intro i
      have h2 := hsum (Fin.castSucc (Fin.castSucc i))
      rw [hDdef]
      simpa using h2
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm i)]
    have hgeo : (∑ i : Fin k, (2 : ℝ) ^ (i : ℕ)) = (2 : ℝ) ^ k - 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      have hg := geom_sum_eq (x := (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1) k
      norm_num at hg ⊢
      exact hg
    rw [← Finset.sum_div, hgeo]
  have hLpos : ∀ x ∈ L, 0 < x := by
    intro x hx
    rw [hLsplit, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hBpos x hx
    · rw [hG2eq, List.mem_cons, List.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu1pos
      · exact hu2pos
  have hLsum : L.sum = ((2 : ℝ) ^ (k + 1) - 1) / D := by
    rw [hLsplit, List.sum_append, hG2eq]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    rw [hBsum, husum]
    field_simp
    ring

  have hD'pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) - 1 := two_pow_sub_one_pos (by omega)
  set C : ℝ := ((2 : ℝ) ^ (k + 2) - 1) / ((2 : ℝ) ^ (k + 1) - 1) with hCdef
  have hCpos : 0 < C := by
    rw [hCdef]
    exact div_pos hDpos hD'pos
  set Gs : Fin (k + 1) → List ℝ := fun i => (G' i).map (fun x => x * C) with hGsdef
  have hGssum : ∀ i : Fin (k + 1), (Gs i).sum = (2 : ℝ) ^ (i : ℕ) / ((2 : ℝ) ^ (k + 1) - 1) := by
    intro i
    have h1 : (Gs i).sum = (G' i).sum * C := by
      rw [hGsdef]
      exact sum_map_mul _ _
    have h2 : (G' i).sum = (2 : ℝ) ^ (i : ℕ) / D := by
      have h3 := hsum (Fin.castSucc i)
      rw [hG'def, hDdef]
      simpa using h3
    rw [h1, h2, hCdef, hDdef]
    have hne : ((2 : ℝ) ^ (k + 2) - 1) ≠ 0 := by
      rw [← hDdef]; exact ne_of_gt hDpos
    field_simp
  have hGspos : ∀ i : Fin (k + 1), ∀ x ∈ Gs i, 0 < x := by
    intro i x hx
    rw [hGsdef] at hx
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hy' : y ∈ G (Fin.castSucc i) := by rwa [hG'def] at hy
    rw [← hyx]
    exact mul_pos (hpos (Fin.castSucc i) y hy') hCpos
  have hGsflat : (List.ofFn Gs).flatten = L.map (fun x => x * C) := by
    rw [hGsdef, hLdef, hG'def]
    exact flatten_ofFn_map (fun i : Fin (k + 1) => G (Fin.castSucc i)) (fun x => x * C)
  have hLlen : L.length = k + 2 := by
    rw [hLsplit, List.length_append, hBflen, hG2len]
  have hGslen : (List.ofFn Gs).flatten.length ≤ 2 * (k + 1) - 1 := by
    rw [hGsflat, List.length_map, hLlen]
    omega
  have hIH' := hIH (k + 1) (by omega) (by omega) Gs hGssum hGspos hGslen
  have hexp1 : 2 * (k + 1) - (List.ofFn Gs).flatten.length = k := by
    rw [hGsflat, List.length_map, hLlen]
    omega
  have hexp2 : 2 * (k + 1) - (List.ofFn Gs).flatten.length - 1 = k - 1 := by
    rw [hexp1]
  have hfpsC : firstPlayerShare (List.ofFn Gs).flatten = C * firstPlayerShare L := by
    rw [hGsflat]
    exact firstPlayerShare_map_mul hCpos L
  have hIH'' : (1 + ((2 : ℝ) ^ k + (-1 : ℝ) ^ (k - 1)) / (3 * ((2 : ℝ) ^ (k + 1) - 1))) / 2
      ≤ C * firstPlayerShare L := by
    rw [hexp2, hexp1, hfpsC] at hIH'
    exact hIH'
  have haltL : ((2 : ℝ) ^ k + (-1 : ℝ) ^ (k - 1)) / (3 * D) ≤ alt L := by
    have h2fps := two_mul_firstPlayerShare L
    have hCL : C * L.sum = 1 := by
      rw [hLsum, hCdef, hDdef]
      have hne : ((2 : ℝ) ^ (k + 2) - 1) ≠ 0 := by
        rw [← hDdef]; exact ne_of_gt hDpos
      field_simp
    have hCalt : 2 * (C * firstPlayerShare L) = 1 + C * alt L := by
      have h2' : 2 * (C * firstPlayerShare L) = C * (2 * firstPlayerShare L) := by ring
      rw [h2', h2fps]
      ring_nf
      rw [hCL]
    have h1 : 1 + ((2 : ℝ) ^ k + (-1 : ℝ) ^ (k - 1)) / (3 * ((2 : ℝ) ^ (k + 1) - 1))
        ≤ 2 * (C * firstPlayerShare L) := by linarith
    have h4 : ((2 : ℝ) ^ k + (-1 : ℝ) ^ (k - 1)) / (3 * ((2 : ℝ) ^ (k + 1) - 1))
        ≤ C * alt L := by
      rw [hCalt] at h1
      linarith
    have hdiv : ((2 : ℝ) ^ k + (-1 : ℝ) ^ (k - 1)) / (3 * ((2 : ℝ) ^ (k + 1) - 1)) / C
        = ((2 : ℝ) ^ k + (-1 : ℝ) ^ (k - 1)) / (3 * D) := by
      rw [hCdef, hDdef]
      have hne1 : ((2 : ℝ) ^ (k + 2) - 1) ≠ 0 := by
        rw [← hDdef]; exact ne_of_gt hDpos
      have hne2 : ((2 : ℝ) ^ (k + 1) - 1) ≠ 0 := ne_of_gt hD'pos
      field_simp
    have h5 : ((2 : ℝ) ^ k + (-1 : ℝ) ^ (k - 1)) / (3 * ((2 : ℝ) ^ (k + 1) - 1)) / C ≤ alt L := by
      rw [div_le_iff₀ hCpos]
      linarith
    rwa [hdiv] at h5

  have ht1 : 0 < t1 := hpos (Fin.last (k + 1)) t1 (by rw [← hGtopdef, hlast]; simp)
  have ht2 : 0 < t2 := hpos (Fin.last (k + 1)) t2 (by rw [← hGtopdef, hlast]; simp)
  have ht3 : 0 < t3 := hpos (Fin.last (k + 1)) t3 (by rw [← hGtopdef, hlast]; simp)
  have htsum : t1 + t2 + t3 = (2 : ℝ) ^ (k + 1) / D := by
    have h1 : Gtop.sum = (2 : ℝ) ^ (k + 1) / D := by
      have h2 := hsum (Fin.last (k + 1))
      rw [← hGtopdef] at h2
      simpa using h2
    rw [hGtop3] at h1
    simp only [List.sum_cons, List.sum_nil, add_zero] at h1
    linarith
  set p : ℝ := max (max t1 t2) t3 with hpdef
  set q : ℝ := max (min t1 t2) (min (max t1 t2) t3) with hqdef
  set r : ℝ := min (min t1 t2) t3 with hrdef
  have hperm3 : List.Perm [t1, t2, t3] [p, q, r] := by
    rw [hpdef, hqdef, hrdef]
    exact perm_three_max_med_min t1 t2 t3
  have hpq : q ≤ p := by
    rw [hqdef, hpdef]
    apply max_le
    · exact le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (min_le_right _ _) (le_max_right _ _)
  have hqr : r ≤ q := by
    rw [hrdef, hqdef]
    exact le_trans (min_le_left _ _) (le_max_left _ _)
  have hrpos : 0 < r := by
    rw [hrdef]
    exact lt_min (lt_min ht1 ht2) ht3
  have hps : p + q + r = t1 + t2 + t3 := by
    have h := hperm3.sum_eq
    simp only [List.sum_cons, List.sum_nil, add_zero] at h
    linarith
  set Delta : ℝ := ((2 : ℝ) ^ (k - 1) + 2 * (-1 : ℝ) ^ (k - 1)) / (3 * D) with hDeltadef
  have hbig' : 2 * q ≥ (2 : ℝ) ^ (k + 1) / D - Delta := by
    have hk : k + 1 - 2 = k - 1 := by omega
    have h := hbig
    rw [hk] at h
    simpa [hqdef, hDeltadef] using h
  have hDelta_le : Delta ≤ (2 : ℝ) ^ k / D := by
    have hnum : (2 : ℝ) ^ (k - 1) + 2 * (-1 : ℝ) ^ (k - 1) ≤ 3 * (2 : ℝ) ^ k := by
      have h1 : (-1 : ℝ) ^ (k - 1) ≤ 1 := by
        rcases Nat.even_or_odd (k - 1) with he | ho
        · rw [he.neg_one_pow]
        · rw [ho.neg_one_pow]; norm_num
      have h2 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := two_pow_eq_two_mul (by omega)
      have h3 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
      have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
        have h5 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k - 1) :=
          pow_le_pow_right₀ (by norm_num) (show 1 ≤ k - 1 by omega)
        norm_num at h5
        linarith
      nlinarith
    have h3D : (0 : ℝ) ≤ 3 * D := by positivity
    calc Delta = ((2 : ℝ) ^ (k - 1) + 2 * (-1 : ℝ) ^ (k - 1)) / (3 * D) := rfl
      _ ≤ (3 * (2 : ℝ) ^ k) / (3 * D) := div_le_div_of_nonneg_right hnum h3D
      _ = (2 : ℝ) ^ k / D := by field_simp
  have hq_ge : (2 : ℝ) ^ (k - 1) / D ≤ q := by
    have h2k1 : (2 : ℝ) ^ (k + 1) / D = 2 * ((2 : ℝ) ^ k / D) := by
      rw [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by rw [pow_succ]; ring]
      ring
    have hrel : (2 : ℝ) ^ k / D = 2 * ((2 : ℝ) ^ (k - 1) / D) := by
      rw [two_pow_eq_two_mul (by omega)]
      ring
    have hD2 : Delta / 2 ≤ (2 : ℝ) ^ (k - 1) / D := by linarith [hDelta_le, hrel]
    linarith [hbig', h2k1, hrel, hD2]
  -- the lower sorted list
  set Q : List ℝ := sortD L with hQdef
  have hQsorted : Q.SortedGE := by rw [hQdef]; exact sortD_sorted L
  have hQperm : List.Perm Q L := by rw [hQdef]; exact sortD_perm L
  have hLlen' : 0 < L.length := by rw [hLlen]; omega
  have hQne : Q ≠ [] := by
    intro h
    have h1 : Q.length = 0 := by rw [h]; rfl
    have h2 := hQperm.length_eq
    omega
  obtain ⟨a, Q', hQeq⟩ := List.exists_cons_of_ne_nil hQne
  have hQ'a : ∀ x ∈ Q', x ≤ a := by
    have h1 : (a :: Q').SortedGE := by rw [← hQeq]; exact hQsorted
    rw [List.sortedGE_iff_pairwise] at h1
    exact (List.pairwise_cons.mp h1).1
  have hQ'sorted : Q'.SortedGE := by
    have h1 : (a :: Q').SortedGE := by rw [← hQeq]; exact hQsorted
    rw [List.sortedGE_iff_pairwise] at h1
    exact List.sortedGE_iff_pairwise.mpr (List.pairwise_cons.mp h1).2
  -- the two pieces of bin k and their max/min
  set u : ℝ := max u1 u2 with hudef
  set w : ℝ := min u1 u2 with hwdef
  have huw : List.Perm [u1, u2] [w, u] := by
    rw [hudef, hwdef]
    rcases le_total u1 u2 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact List.Perm.swap u2 u1 []
  have hLperm : List.Perm L (B ++ [w, u]) := by
    rw [hLsplit, hG2eq]
    exact List.Perm.append_left B huw
  have huw_le : (u1 + u2) / 2 ≤ u := by
    rw [hudef]
    have h2 : min u1 u2 + max u1 u2 = u1 + u2 := min_add_max u1 u2
    have h3 : min u1 u2 ≤ max u1 u2 := min_le_max
    linarith
  have hu_ge : (2 : ℝ) ^ (k - 1) / D ≤ u := by
    have h3 : (u1 + u2) / 2 = (2 : ℝ) ^ (k - 1) / D := by
      rw [husum, two_pow_eq_two_mul (show 1 ≤ k by omega)]
      field_simp
    linarith
  have hw_le : w ≤ (2 : ℝ) ^ (k - 1) / D := by
    rw [hwdef]
    have h4 : min u1 u2 ≤ (u1 + u2) / 2 := by
      have h2 : min u1 u2 + max u1 u2 = u1 + u2 := min_add_max u1 u2
      have h3 : min u1 u2 ≤ max u1 u2 := min_le_max
      linarith
    have h5 : (u1 + u2) / 2 = (2 : ℝ) ^ (k - 1) / D := by
      rw [husum, two_pow_eq_two_mul (show 1 ≤ k by omega)]
      field_simp
    linarith
  have hu_pos : 0 ≤ u := by
    have h1 : 0 < u1 := hu1pos
    have h2 : u1 ≤ u := by rw [hudef]; exact le_max_left _ _
    linarith
  have hQeq' : Q = u :: sortD (B ++ [w]) := by
    rw [hQdef, sortD_congr hLperm]
    rw [show B ++ [w, u] = (B ++ [w]) ++ [u] by simp]
    apply sortD_append_singleton_of_forall_le
    intro z hz
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · exact le_trans (hBle z hz) hu_ge
    · rw [List.mem_singleton] at hz
      subst hz
      exact le_trans hw_le hu_ge
  set Q'' : List ℝ := sortD (B ++ [w]) with hQ''def
  have hQ''mem : ∀ x ∈ Q'', x ∈ B ++ [w] := by
    intro x hx
    rw [hQ''def] at hx
    exact (sortD_perm (B ++ [w])).mem_iff.mp hx
  have hQ''q : ∀ x ∈ Q'', x ≤ q := by
    intro x hx
    have hx' := hQ''mem x hx
    rw [List.mem_append] at hx'
    rcases hx' with hx' | hx'
    · exact le_trans (hBle x hx') hq_ge
    · rw [List.mem_singleton] at hx'
      subst hx'
      exact le_trans hw_le hq_ge
  have hQ''a : ∀ x ∈ Q'', x ≤ u := by
    intro x hx
    have hx' := hQ''mem x hx
    rw [List.mem_append] at hx'
    rcases hx' with hx' | hx'
    · exact le_trans (hBle x hx') hu_ge
    · rw [List.mem_singleton] at hx'
      subst hx'
      exact le_trans hw_le hu_ge
  have hQ''nonneg : ∀ x ∈ Q'', 0 ≤ x := by
    intro x hx
    have hx' := hQ''mem x hx
    rw [List.mem_append] at hx'
    rcases hx' with hx' | hx'
    · exact le_of_lt (hBpos x hx')
    · rw [List.mem_singleton] at hx'
      subst hx'
      rw [hwdef]
      exact le_of_lt (lt_min hu1pos hu2pos)
  have hQ''sorted : Q''.SortedGE := by rw [hQ''def]; exact sortD_sorted _
  have hinsert := alt_append_three_le u p q r Q'' hQ''sorted hQ''a hQ''q hu_pos hQ''nonneg
    hpq hqr (le_of_lt hrpos)
  have haltG_eq : alt (List.ofFn G).flatten = alt ((u :: Q'') ++ [p, q, r]) := by
    rw [hflat, hGtop3]
    have hp1 : List.Perm (L ++ [t1, t2, t3]) ((u :: Q'') ++ [p, q, r]) := by
      have h1 : List.Perm L (u :: Q'') := by
        have h2 : Q = u :: Q'' := by rw [hQeq', hQ''def]
        rw [← h2]
        exact hQperm.symm
      exact List.Perm.append h1 hperm3
    exact alt_perm hp1
  have hQalt : altSum Q = alt L := by
    rw [hQdef]
    rfl
  have haltG : altSum Q + (2 * q - (p + q + r)) ≤ alt (List.ofFn G).flatten := by
    rw [haltG_eq, hQeq', hQ''def]
    exact hinsert
  have hF : Delta + ((2 : ℝ) ^ (k - 1) + (-1 : ℝ) ^ (k - 2)) / (3 * D)
      = ((2 : ℝ) ^ k + (-1 : ℝ) ^ (k - 1)) / (3 * D) := by
    have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := two_pow_eq_two_mul (by omega)
    have hneg : (-1 : ℝ) ^ (k - 2) = -(-1 : ℝ) ^ (k - 1) := by
      have hk2 : (k - 2) + 2 = k := by omega
      have hk1 : (k - 1) + 1 = k := by omega
      have h1 : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - 2) * (-1 : ℝ) ^ 2 := by
        calc (-1 : ℝ) ^ k = (-1 : ℝ) ^ ((k - 2) + 2) := by rw [hk2]
          _ = (-1 : ℝ) ^ (k - 2) * (-1 : ℝ) ^ 2 := pow_add _ _ _
      have h2 : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) := by
        calc (-1 : ℝ) ^ k = (-1 : ℝ) ^ ((k - 1) + 1) := by rw [hk1]
          _ = (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) := pow_succ _ _
      rw [h2] at h1
      norm_num at h1 ⊢
      linarith
    rw [hDeltadef]
    rw [h2k, hneg]
    field_simp
    ring
  have haltG2 : ((2 : ℝ) ^ (k - 1) + (-1 : ℝ) ^ (k - 2)) / (3 * D)
      ≤ alt (List.ofFn G).flatten := by
    have h2 : 2 * q - (p + q + r) ≥ -Delta := by
      have h3 : p + q + r = (2 : ℝ) ^ (k + 1) / D := by rw [hps, htsum]
      linarith [hbig', h3]
    have h4 : altSum Q ≥ ((2 : ℝ) ^ k + (-1 : ℝ) ^ (k - 1)) / (3 * D) := by
      rw [hQalt]
      rw [← hF]
      linarith [haltL]
    linarith [haltG, h2, h4]
  -- the total sum of the flattening is one
  have hsumG : (List.ofFn G).flatten.sum = 1 := by
    have h1 : (List.ofFn G).flatten.sum = L.sum + (t1 + t2 + t3) := by
      rw [hflat, List.sum_append, hGtop3]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      ring
    rw [h1, hLsum, htsum, ← add_div, hDdef]
    have hp : (2 : ℝ) ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ _ _
    have hne : (2 : ℝ) ^ (k + 1) * 2 - 1 ≠ 0 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) - 1 := by rw [← hDdef]; exact hDpos
      rw [hp] at hpos
      exact ne_of_gt hpos
    rw [show (2 : ℝ) ^ (k + 1) - 1 + 2 ^ (k + 1) = 2 ^ (k + 1) * 2 - 1 by ring]
    exact div_self hne
  have hgoal : (1 + ((2 : ℝ) ^ (k - 1) + (-1 : ℝ) ^ (k - 2)) / (3 * D)) / 2
      ≤ firstPlayerShare (List.ofFn G).flatten := by
    have h2fps := two_mul_firstPlayerShare (List.ofFn G).flatten
    linarith [h2fps, hsumG, haltG2]
  have hexpG1 : 2 * (k + 1 + 1) - (List.ofFn G).flatten.length = k - 1 := by
    rw [hN]
    omega
  have hexpG2 : 2 * (k + 1 + 1) - (List.ofFn G).flatten.length - 1 = k - 2 := by
    rw [hexpG1]
    omega
  rw [hexpG2, hexpG1]
  exact hgoal
