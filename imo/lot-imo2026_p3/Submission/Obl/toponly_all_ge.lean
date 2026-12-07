import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.core_sorted_many
set_option linter.unusedVariables false

/-!
# `Submission.toponly_all_ge`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.toponly_all_ge`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/toponly_all_ge/`
belong to this obligation.

Strategy: induction step of the lower bound in the case where every piece is at
least `c = 1/(2^m-1)`.  Let `k` be the number of pieces of the largest bin.

* If `k = m` the total number of pieces is `2m-1` (odd), all of them are at
  least `c`, and the alternating sum of the sorted list is at least its last
  entry, hence at least `c`.
* If `k ≤ m-1`, remove the smallest piece `c`, halve every remaining piece and
  rescale by `s = (2^m-1)/(2^(m-1)-1)`; this is a configuration `G'` on `m-1`
  bins to which the induction hypothesis applies.  Since `c` is the global
  minimum, removing it appends it at the end of the sorted list, and the
  first-player share changes by `c` exactly when the list length is odd.  The
  arithmetic closes because `f(n+1) = 2 f(n) - (-1)^(n+1)`.
-/

namespace Submission.Obl.toponly_all_ge

open LiuBangXiangYu
open Submission.Obl.push_step_two

open scoped BigOperators

noncomputable section

/-! ## Small toolkit -/

/-- `firstPlayerShare` only depends on the multiset of entries. -/
lemma fps_perm {A B : List ℝ} (h : List.Perm A B) :
    firstPlayerShare A = firstPlayerShare B := by
  rw [firstPlayerShare_eq_eoSum, firstPlayerShare_eq_eoSum]
  have hsort : sortD A = sortD B :=
    List.Perm.eq_of_sortedGE (sortD_sorted A) (sortD_sorted B)
      ((sortD_perm A).trans (h.trans (sortD_perm B).symm))
  rw [hsort]

lemma flatten_map_singleton : ∀ l : List ℝ, (l.map (fun x => [x])).flatten = l
  | [] => rfl
  | a :: t => by
      simp only [List.map_cons, List.flatten_cons, List.singleton_append]
      rw [flatten_map_singleton t]

lemma flatten_ofFn_singletons {n : ℕ} (f : Fin n → ℝ) :
    (List.ofFn (fun i : Fin n => [f i])).flatten = List.ofFn f := by
  have h1 : List.ofFn (fun i : Fin n => [f i]) = (List.ofFn f).map (fun x => [x]) := by
    rw [List.map_ofFn]
    rfl
  rw [h1, flatten_map_singleton]

/-- Splitting the first entry off a `List.ofFn` of dyadic values. -/
lemma ofFn_pow_succ (p : ℕ) (c : ℝ) :
    List.ofFn (fun i : Fin (p + 1) => (2 : ℝ) ^ (i : ℕ) * c)
      = c :: List.ofFn (fun i : Fin p => (2 : ℝ) ^ ((i : ℕ) + 1) * c) := by
  rw [List.ofFn_succ]
  congr 1
  simp

/-- Appending an entry that is at most all entries of the list. -/
lemma sortD_append_singleton_of_forall_ge {L : List ℝ} {A : ℝ} (h : ∀ x ∈ L, A ≤ x) :
    sortD (L ++ [A]) = sortD L ++ [A] := by
  have hS : (sortD L).SortedGE := sortD_sorted L
  have hmem : ∀ x ∈ sortD L, A ≤ x := fun x hx => h x ((sortD_perm L).mem_iff.mp hx)
  have hsorted : (sortD L ++ [A]).SortedGE :=
    sortedGE_append hS (by rw [List.sortedGE_iff_pairwise]; simp) (by
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact hmem a ha)
  have hperm : List.Perm (sortD (L ++ [A])) (sortD L ++ [A]) :=
    (sortD_perm (L ++ [A])).trans (List.Perm.append_right [A] (sortD_perm L)).symm
  exact List.Perm.eq_of_sortedGE (sortD_sorted _) hsorted hperm

lemma alt_append_singleton_of_forall_ge {L : List ℝ} {A : ℝ} (h : ∀ x ∈ L, A ≤ x) :
    alt (L ++ [A]) = alt L + (-1 : ℝ) ^ L.length * A := by
  show altSum (sortD (L ++ [A])) = altSum (sortD L) + (-1 : ℝ) ^ L.length * A
  rw [sortD_append_singleton_of_forall_ge h]
  rw [altSum_append]
  have hlen : (sortD L).length = L.length := (sortD_perm L).length_eq
  rw [hlen]
  simp

/-- Appending a global minimum changes the first-player share by `A` exactly
when the list length is odd. -/
lemma firstPlayerShare_append_singleton_of_forall_ge {L : List ℝ} {A : ℝ}
    (h : ∀ x ∈ L, A ≤ x) :
    firstPlayerShare (L ++ [A]) =
      firstPlayerShare L + (if L.length % 2 = 0 then A else 0) := by
  have h1 := two_mul_firstPlayerShare (L ++ [A])
  have h2 := two_mul_firstPlayerShare L
  have ha := alt_append_singleton_of_forall_ge h
  have hs : (L ++ [A]).sum = L.sum + A := by simp
  have hpar : (-1 : ℝ) ^ L.length = if L.length % 2 = 0 then 1 else -1 := by
    by_cases hp : L.length % 2 = 0
    · rw [if_pos hp]
      exact Even.neg_one_pow (Nat.even_iff.mpr hp)
    · rw [if_neg hp]
      exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
  rw [hpar] at ha
  rw [ha, hs] at h1
  by_cases hp : L.length % 2 = 0
  · rw [if_pos hp] at h1 ⊢
    linarith
  · rw [if_neg hp] at h1 ⊢
    linarith

/-- The equality of the two alternating sums of Mathlib and of this workspace. -/
lemma altSum_eq_alternatingSum : ∀ l : List ℝ, altSum l = l.alternatingSum
  | [] => rfl
  | [a] => by rw [altSum_cons, altSum_nil, sub_zero, List.alternatingSum_singleton]
  | a :: b :: t => by
      rw [altSum_cons, altSum_cons, altSum_eq_alternatingSum t, List.alternatingSum_cons_cons]
      ring

lemma geom_sum_two : ∀ N : ℕ, Finset.sum (Finset.range N) (fun i => (2 : ℝ) ^ i) = (2 : ℝ) ^ N - 1
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ, geom_sum_two N, pow_succ]
      ring

lemma geom_sum_two_fin (N : ℕ) : Finset.univ.sum (fun j : Fin N => (2 : ℝ) ^ (j : ℕ)) = (2 : ℝ) ^ N - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i) N]
  exact geom_sum_two N

/-- Summing over the bins of a flattened `List.ofFn`. -/
lemma sum_flatten_ofFn : ∀ {n : ℕ} (F : Fin n → List ℝ),
    (List.ofFn F).flatten.sum = Finset.univ.sum (fun j : Fin n => (F j).sum)
  | 0, F => by simp
  | n + 1, F => by
      rw [List.ofFn_succ, List.flatten_cons, List.sum_append,
        sum_flatten_ofFn (fun i : Fin n => F i.succ), Fin.sum_univ_succ]

end

end Submission.Obl.toponly_all_ge

open LiuBangXiangYu Submission.Obl.push_step_two
open Submission.Obl.core_sorted_many (last_le_alt)
open Submission.Obl.toponly_all_ge

theorem Submission.toponly_all_ge : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) < m - 1 → (G j).length = 1) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 1 / ((2 : ℝ) ^ m - 1) ≤ x) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen htop hsingle hge IH
  rcases m with _ | _ | p
  · omega
  · -- m = 1 : the length bounds contradict the largest bin having ≥ 3 pieces
    exfalso
    have hdec : List.ofFn G = [G (Fin.last 0)] := by
      rw [List.ofFn_succ_last]
      simp
    have hflat : (List.ofFn G).flatten = G (Fin.last 0) := by
      rw [hdec]
      simp
    have h3 : 3 ≤ (G (Fin.last 0)).length := htop (Fin.last 0) (by simp)
    rw [hflat] at hlen
    omega
  · -- m = p + 2
    set c : ℝ := 1 / ((2 : ℝ) ^ (p + 2) - 1) with hcdef
    have hD2pos : (0 : ℝ) < (2 : ℝ) ^ (p + 2) - 1 := by
      have h2 : (2 : ℝ) ^ (p + 2) = (2 : ℝ) ^ (p + 1) * 2 := by rw [pow_succ]
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (p + 1) := one_le_pow₀ (by norm_num)
      rw [h2]; nlinarith
    have hcpos : 0 < c := by rw [hcdef]; positivity
    set D1 : ℝ := (2 : ℝ) ^ (p + 1) - 1 with hD1def
    have hD1pos : 0 < D1 := by
      have h2 : (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ p * 2 := by rw [pow_succ]
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
      rw [hD1def, h2]; nlinarith
    have hD1ne : D1 ≠ 0 := ne_of_gt hD1pos
    set c' : ℝ := 1 / D1 with hc'def
    have hc'pos : 0 < c' := by rw [hc'def]; positivity
    set s : ℝ := ((2 : ℝ) ^ (p + 2) - 1) / D1 with hsdef
    have hspos : 0 < s := by rw [hsdef]; exact div_pos hD2pos hD1pos
    have hsc : s * c = c' := by
      rw [hsdef, hcdef, hc'def, hD1def]
      field_simp
    -- the largest bin
    set T : List ℝ := G (Fin.last (p + 1)) with hTdef
    set k : ℕ := T.length with hkdef
    have hk3 : 3 ≤ k := by
      rw [hkdef, hTdef]
      exact htop (Fin.last (p + 1)) (by simp)
    -- the lower bins are singletons with the dyadic values
    have hGi : ∀ i : Fin (p + 1), G (Fin.castSucc i) = [(2 : ℝ) ^ (i : ℕ) * c] := by
      intro i
      have hlen1 : (G (Fin.castSucc i)).length = 1 := by
        apply hsingle
        have hi := i.isLt
        simp only [Fin.val_castSucc]
        omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
      have hsumi : a = (2 : ℝ) ^ (i : ℕ) / ((2 : ℝ) ^ (p + 2) - 1) := by
        have h := hsum (Fin.castSucc i)
        rw [ha] at h
        simpa using h
      have hae : a = (2 : ℝ) ^ (i : ℕ) * c := by
        rw [hsumi, hcdef, div_eq_mul_inv, one_div]
      rw [ha, hae]
    set L1 : List ℝ := List.ofFn (fun i : Fin p => (2 : ℝ) ^ ((i : ℕ) + 1) * c) ++ T with hL1def
    have hflatG : (List.ofFn G).flatten = c :: L1 := by
      have hdec : List.ofFn G =
          (List.ofFn (fun i : Fin (p + 1) => G (Fin.castSucc i))) ++ [T] := by
        rw [hTdef]
        exact List.ofFn_succ_last
      have hfun : (fun i : Fin (p + 1) => G (Fin.castSucc i))
          = (fun i : Fin (p + 1) => [(2 : ℝ) ^ (i : ℕ) * c]) := funext hGi
      rw [hdec, List.flatten_append, List.flatten_singleton, hfun, flatten_ofFn_singletons,
        ofFn_pow_succ]
      simp [hL1def, List.cons_append]
    have hL1len : L1.length = p + k := by
      rw [hL1def, List.length_append, hkdef, List.length_ofFn]
    have hN : (List.ofFn G).flatten.length = (p + 1) + k := by
      rw [hflatG, List.length_cons, hL1len]
      omega
    have hkn : k ≤ p + 2 := by
      have h := hlen
      rw [hN] at h
      omega
    have hge' : ∀ x ∈ (List.ofFn G).flatten, c ≤ x := by
      intro x hx
      rw [List.mem_flatten] at hx
      obtain ⟨bs, hbs, hxb⟩ := hx
      rw [List.mem_ofFn] at hbs
      obtain ⟨j, rfl⟩ := hbs
      exact hge j x hxb
    have hpos' : ∀ x ∈ (List.ofFn G).flatten, 0 < x := by
      intro x hx
      rw [List.mem_flatten] at hx
      obtain ⟨bs, hbs, hxb⟩ := hx
      rw [List.mem_ofFn] at hbs
      obtain ⟨j, rfl⟩ := hbs
      exact hpos j x hxb
    rcases lt_or_eq_of_le hkn with hklt | hkeq
    · -- Case k ≤ p+1: the induction step
      set a : ℕ := p + 2 - k with hadef
      have ha1 : 1 ≤ a := by rw [hadef]; omega
      set G' : Fin (p + 1) → List ℝ :=
        (fun i => if h : (i : ℕ) = p then T.map (fun t => t * (s / 2))
          else [(2 : ℝ) ^ (i : ℕ) * c']) with hG'def
      have hG'sum : ∀ i : Fin (p + 1), (G' i).sum = (2 : ℝ) ^ (i : ℕ) / ((2 : ℝ) ^ (p + 1) - 1) := by
        intro i
        by_cases hi : (i : ℕ) = p
        · have hG'i : G' i = T.map (fun t => t * (s / 2)) := by
            simp only [hG'def]
            rw [dif_pos hi]
          rw [hG'i, sum_map_mul]
          have hTsum : T.sum = (2 : ℝ) ^ (p + 1) / ((2 : ℝ) ^ (p + 2) - 1) := by
            rw [hTdef]
            simpa using hsum (Fin.last (p + 1))
          have h2p1 : (2 : ℝ) ^ (p + 1) = D1 + 1 := by rw [hD1def]; ring
          have h2p2 : (2 : ℝ) ^ (p + 2) - 1 = 2 * D1 + 1 := by
            rw [show p + 2 = (p + 1) + 1 from rfl, pow_succ, h2p1]; ring
          have h2p : (2 : ℝ) ^ p = (D1 + 1) / 2 := by
            rw [hD1def, pow_succ]; ring
          rw [hTsum, hi, hsdef, h2p2, h2p1, h2p]
          field_simp
          ring
          exact (mul_inv_cancel₀ hD1ne).symm
        · have hG'i : G' i = [(2 : ℝ) ^ (i : ℕ) * c'] := by
            simp only [hG'def]
            rw [dif_neg hi]
          rw [hG'i, List.sum_singleton, hc'def, hD1def]
          simp only [div_eq_mul_inv, one_div]
          ring
      have hG'pos : ∀ i : Fin (p + 1), ∀ x ∈ G' i, 0 < x := by
        intro i x hx
        by_cases hi : (i : ℕ) = p
        · have hG'i : G' i = T.map (fun t => t * (s / 2)) := by
            simp only [hG'def]
            rw [dif_pos hi]
          rw [hG'i] at hx
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          have htT : t ∈ T := ht
          rw [hTdef] at htT
          exact mul_pos (hpos (Fin.last (p + 1)) t htT) (half_pos hspos)
        · have hG'i : G' i = [(2 : ℝ) ^ (i : ℕ) * c'] := by
            simp only [hG'def]
            rw [dif_neg hi]
          rw [hG'i] at hx
          rw [List.mem_singleton] at hx
          subst hx
          positivity
      have hG'i : ∀ i : Fin p, G' (Fin.castSucc i) = [(2 : ℝ) ^ (i : ℕ) * c'] := by
        intro i
        simp only [hG'def]
        have hne : ((Fin.castSucc i : Fin (p + 1)) : ℕ) ≠ p := by
          simp only [Fin.val_castSucc]
          omega
        rw [dif_neg hne]
        simp only [Fin.val_castSucc]
      have hlast : G' (Fin.last p) = T.map (fun t => t * (s / 2)) := by
        simp only [hG'def]
        rw [dif_pos (by simp)]
      have hmap1 : (List.ofFn (fun i : Fin p => (2 : ℝ) ^ ((i : ℕ) + 1) * c)).map
            (fun x => x * (s / 2))
          = List.ofFn (fun i : Fin p => (2 : ℝ) ^ (i : ℕ) * c') := by
        rw [List.map_ofFn]
        congr 1
        funext i
        simp only [Function.comp_apply]
        calc ((2 : ℝ) ^ ((i : ℕ) + 1) * c) * (s / 2)
            = ((2 : ℝ) ^ ((i : ℕ) + 1) * (s / 2)) * c := by ring
          _ = ((2 : ℝ) ^ (i : ℕ) * s) * c := by rw [pow_succ]; ring
          _ = (2 : ℝ) ^ (i : ℕ) * c' := by rw [← hsc]; ring
      have hG'flat : (List.ofFn G').flatten = L1.map (fun x => x * (s / 2)) := by
        have hdec : List.ofFn G' =
            (List.ofFn (fun i : Fin p => G' (Fin.castSucc i))) ++ [G' (Fin.last p)] :=
          List.ofFn_succ_last
        rw [hdec, List.flatten_append, List.flatten_singleton]
        have htail : (List.ofFn (fun i : Fin p => G' (Fin.castSucc i))).flatten
            = List.ofFn (fun i : Fin p => (2 : ℝ) ^ (i : ℕ) * c') := by
          have hfun : (fun i : Fin p => G' (Fin.castSucc i))
              = (fun i : Fin p => [(2 : ℝ) ^ (i : ℕ) * c']) := funext hG'i
          rw [hfun, flatten_ofFn_singletons]
        rw [htail, hlast, hL1def, List.map_append, hmap1]
      have hG'len : (List.ofFn G').flatten.length ≤ 2 * (p + 1) - 1 := by
        rw [hG'flat, List.length_map, hL1len]
        omega
      have hN' : (List.ofFn G').flatten.length = p + k := by
        rw [hG'flat, List.length_map, hL1len]
      have hIH := IH (p + 1) (by omega) (by omega) G' hG'sum hG'pos hG'len
      have hExp1 : 2 * (p + 1) - (List.ofFn G').flatten.length = a := by
        rw [hN', hadef]
        omega
      have hExp2 : 2 * (p + 1) - (List.ofFn G').flatten.length - 1 = a - 1 := by
        rw [hN', hadef]
        omega
      rw [hExp1] at hIH
      -- relation between the two first-player shares
      have hL1ge : ∀ x ∈ L1, c ≤ x := by
        intro x hx
        rw [hL1def, List.mem_append] at hx
        rcases hx with hx | hx
        · rw [List.mem_ofFn] at hx
          obtain ⟨i, rfl⟩ := hx
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((i : ℕ) + 1) := one_le_pow₀ (by norm_num)
          nlinarith
        · rw [hTdef] at hx
          exact hge (Fin.last (p + 1)) x hx
      have hfps_rel : firstPlayerShare (List.ofFn G).flatten
          = (2 / s) * firstPlayerShare (List.ofFn G').flatten
            + (if L1.length % 2 = 0 then c else 0) := by
        have hperm : List.Perm ((List.ofFn G).flatten) (L1 ++ [c]) := by
          rw [hflatG]
          exact (List.perm_append_singleton c L1).symm
        rw [fps_perm hperm, firstPlayerShare_append_singleton_of_forall_ge hL1ge]
        have hscaled : firstPlayerShare (List.ofFn G').flatten
            = (s / 2) * firstPlayerShare L1 := by
          rw [hG'flat]
          exact firstPlayerShare_map_mul (half_pos hspos) L1
        rw [hscaled]
        have hsne : s ≠ 0 := ne_of_gt hspos
        field_simp
      have hbound : firstPlayerShare (List.ofFn G).flatten
          ≥ (2 / s) * ((1 + ((2 : ℝ) ^ a + (-1 : ℝ) ^ (a - 1)) / (3 * D1)) / 2)
            + (if L1.length % 2 = 0 then c else 0) := by
        rw [hfps_rel]
        have hcoef : (0 : ℝ) ≤ 2 / s := by positivity
        have h2 := mul_le_mul_of_nonneg_left hIH hcoef
        linarith
      -- parity of the length equals parity of a
      have hpar : (if L1.length % 2 = 0 then c else 0) = (if a % 2 = 0 then c else 0) := by
        have hmod : L1.length % 2 = a % 2 := by
          rw [hL1len, hadef]
          omega
        rw [hmod]
      have hD2eq : (2 : ℝ) ^ (p + 2) - 1 = 2 * D1 + 1 := by
        rw [hD1def]
        rw [show p + 2 = (p + 1) + 1 from rfl, pow_succ]
        ring
      have hmain : (2 / s) * ((1 + ((2 : ℝ) ^ a + (-1 : ℝ) ^ (a - 1)) / (3 * D1)) / 2)
          + (if a % 2 = 0 then c else 0)
          = (1 + ((2 : ℝ) ^ (a + 1) + (-1 : ℝ) ^ a) / (3 * ((2 : ℝ) ^ (p + 2) - 1))) / 2 := by
        have hs_eq : s = (2 * D1 + 1) / D1 := by
          rw [hsdef, hD2eq]
        have hc_eq : c = 1 / (2 * D1 + 1) := by
          rw [hcdef, hD2eq]
        rw [hs_eq, hc_eq, hD2eq, pow_succ]
        by_cases hp : a % 2 = 0
        · have ho : Odd (a - 1) := Nat.odd_iff.mpr (by omega)
          rw [if_pos hp, Even.neg_one_pow (Nat.even_iff.mpr hp), Odd.neg_one_pow ho]
          have hD1ne' : D1 ≠ 0 := ne_of_gt hD1pos
          have hD2ne' : 2 * D1 + 1 ≠ 0 := by positivity
          field_simp
          ring
        · have ho : Odd a := Nat.odd_iff.mpr (by omega)
          have he : Even (a - 1) := Nat.even_iff.mpr (by omega)
          rw [if_neg hp, Odd.neg_one_pow ho, Even.neg_one_pow he]
          have hD1ne' : D1 ≠ 0 := ne_of_gt hD1pos
          have hD2ne' : 2 * D1 + 1 ≠ 0 := by positivity
          field_simp
          ring
      have hfinal : (1 + ((2 : ℝ) ^ (2 * (p + 2) - (List.ofFn G).flatten.length)
            + (-1 : ℝ) ^ (2 * (p + 2) - (List.ofFn G).flatten.length - 1))
            / (3 * ((2 : ℝ) ^ (p + 2) - 1))) / 2
          ≤ firstPlayerShare (List.ofFn G).flatten := by
        have e1 : 2 * (p + 2) - (List.ofFn G).flatten.length = a + 1 := by
          rw [hN, hadef]
          omega
        have e2 : 2 * (p + 2) - (List.ofFn G).flatten.length - 1 = a := by
          rw [hN, hadef]
          omega
        rw [e2, e1]
        calc (1 + ((2 : ℝ) ^ (a + 1) + (-1 : ℝ) ^ a) / (3 * ((2 : ℝ) ^ (p + 2) - 1))) / 2
            = (2 / s) * ((1 + ((2 : ℝ) ^ a + (-1 : ℝ) ^ (a - 1)) / (3 * D1)) / 2)
              + (if a % 2 = 0 then c else 0) := hmain.symm
          _ = (2 / s) * ((1 + ((2 : ℝ) ^ a + (-1 : ℝ) ^ (a - 1)) / (3 * D1)) / 2)
              + (if L1.length % 2 = 0 then c else 0) := by rw [hpar]
          _ ≤ firstPlayerShare (List.ofFn G).flatten := hbound
      exact hfinal
    · -- Case k = p+2: the total length is 2m-1 and every piece is at least c
      have hNodd : (List.ofFn G).flatten.length % 2 = 1 := by
        rw [hN, hkeq]
        omega
      have hsum1 : (List.ofFn G).flatten.sum = 1 := by
        rw [sum_flatten_ofFn]
        have hb : ∀ j : Fin (p + 2), (G j).sum = (2 : ℝ) ^ (j : ℕ) * c := by
          intro j
          rw [hsum j, hcdef]
          simp only [div_eq_mul_inv, one_div]
          ring
        simp only [hb]
        rw [← Finset.sum_mul, geom_sum_two_fin, hcdef, div_eq_mul_inv, one_mul]
        exact mul_inv_cancel₀ (ne_of_gt hD2pos)
      have halt : c ≤ alt (List.ofFn G).flatten := by
        have hls : (sortD (List.ofFn G).flatten).SortedGE := sortD_sorted _
        have hodd : (sortD (List.ofFn G).flatten).length % 2 = 1 := by
          rw [List.Perm.length_eq (sortD_perm _)]
          exact hNodd
        have hne : sortD (List.ofFn G).flatten ≠ [] := by
          intro h
          rw [h] at hodd
          simp at hodd
        have hlast : (sortD (List.ofFn G).flatten).getLast?
            = some ((sortD (List.ofFn G).flatten).getLast hne) :=
          List.getLast?_eq_getLast_of_ne_nil hne
        have hmem : (sortD (List.ofFn G).flatten).getLast hne
            ∈ sortD (List.ofFn G).flatten := List.getLast_mem hne
        have hcx : c ≤ (sortD (List.ofFn G).flatten).getLast hne :=
          hge' _ ((sortD_perm _).mem_iff.mp hmem)
        have hle := last_le_alt _ hls hodd _ hlast
        show c ≤ altSum (sortD (List.ofFn G).flatten)
        rw [altSum_eq_alternatingSum]
        exact le_trans hcx hle
      have h1 := two_mul_firstPlayerShare (List.ofFn G).flatten
      have htarget : (1 + ((2 : ℝ) ^ (2 * (p + 2) - (List.ofFn G).flatten.length)
            + (-1 : ℝ) ^ (2 * (p + 2) - (List.ofFn G).flatten.length - 1))
            / (3 * ((2 : ℝ) ^ (p + 2) - 1))) / 2
          = (1 + c) / 2 := by
        have e1 : 2 * (p + 2) - (List.ofFn G).flatten.length = 1 := by
          rw [hN, hkeq]
          omega
        have e2 : 2 * (p + 2) - (List.ofFn G).flatten.length - 1 = 0 := by
          rw [hN, hkeq]
          omega
        rw [e2, e1, hcdef]
        norm_num
        field_simp
      rw [htarget]
      have hfps : (1 + c) / 2 ≤ firstPlayerShare (List.ofFn G).flatten := by
        nlinarith
      linarith
