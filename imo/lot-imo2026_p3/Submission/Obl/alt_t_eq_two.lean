import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.toponly_all_ge
set_option linter.unusedVariables false

/-!
# `Submission.alt_t_eq_two`

The boundary case `N = 2m-2` (`t = 2`) of the lower bound.

Strategy.  In the boundary case the piece count forces the structure of the bins:
bin `0` is the singleton `c = 1/(2^m-1)`, and after removing it the remaining
`m-1` bins have `2(m-1)-1` pieces.  Halving those pieces and rescaling by
`s = (2^m-1)/(2^(m-1)-1)` turns them into a configuration on `m-1` bins with
unit `c' = 1/(2^(m-1)-1)` and `t' = 1`, so the induction hypothesis bounds its
first-player share by `(1+c')/2`.  Undoing the scaling gives
`alt Q' ≥ 2c` for the remaining pieces `Q'`, and reinserting the piece `c`
lowers the alternating sum by at most `c`; hence `alt Q ≥ c`, which is exactly
the claimed bound at `t = 2`.
-/

namespace Submission.Obl.alt_t_eq_two

open LiuBangXiangYu
open Submission.Obl.push_step_two

noncomputable section

/-- Inserting a nonnegative element into a list of nonnegative reals lowers the
alternating sum of the descending sort by at most that element. -/
lemma alt_append_singleton_ge_sub {L : List ℝ} (h0 : ∀ x ∈ L, 0 ≤ x) {u : ℝ} (hu : 0 ≤ u) :
    alt L - u ≤ alt (L ++ [u]) := by
  set S := sortD L with hSdef
  set U := S.filter (fun x => decide (u ≤ x)) with hUdef
  set V := S.filter (fun x => !decide (u ≤ x)) with hVdef
  have hS : S.SortedGE := sortD_sorted L
  have hSL : List.Perm S L := sortD_perm L
  have h0S : ∀ x ∈ S, 0 ≤ x := fun x hx => h0 x (hSL.mem_iff.mp hx)
  have hUp : U.Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hUnonneg : ∀ x ∈ U, 0 ≤ x := fun x hx => h0S x (List.mem_filter.mp hx).1
  have hVp : V.Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hVnonneg : ∀ x ∈ V, 0 ≤ x := fun x hx => h0S x (List.mem_filter.mp hx).1
  have hUle : ∀ x ∈ U, u ≤ x := by
    intro x hx
    have h1 := (List.mem_filter.mp hx).2
    simpa using h1
  have hVlt : ∀ x ∈ V, x < u := by
    intro x hx
    have h1 := (List.mem_filter.mp hx).2
    have h2 : decide (u ≤ x) = false := by simpa using h1
    have h3 : ¬ (u ≤ x) := by simpa using h2
    linarith
  have hsplit : S = U ++ V := by
    have hsorted : (U ++ V).SortedGE := by
      rw [List.sortedGE_iff_pairwise]
      exact List.pairwise_append.mpr ⟨hUp, hVp, fun a ha b hb =>
        le_of_lt (lt_of_lt_of_le (hVlt b hb) (hUle a ha))⟩
    have hpermUV : List.Perm (U ++ V) S := List.filter_append_perm (fun x => decide (u ≤ x)) S
    exact (List.Perm.eq_of_sortedGE hsorted hS hpermUV).symm
  have hLalt : alt L = altSum U + (-1 : ℝ) ^ U.length * altSum V := by
    rw [alt, ← hSdef, hsplit, altSum_append]
  have hGalt : alt (L ++ [u]) = altSum U + (-1 : ℝ) ^ U.length * (u - altSum V) := by
    rw [alt, sortD_append_singleton_eq L u, altSum_append_insert]
  have hVge : 0 ≤ altSum V := (altSum_facts V hVp.sortedGE hVnonneg).1
  have hVle : altSum V ≤ u :=
    altSum_le_of_forall_le V hVp.sortedGE hVnonneg (fun x hx => le_of_lt (hVlt x hx)) hu
  rw [hGalt, hLalt]
  by_cases hE : Even U.length
  · have hsign : (-1 : ℝ) ^ U.length = 1 := hE.neg_one_pow
    rw [hsign]; linarith
  · have hsign : (-1 : ℝ) ^ U.length = -1 := by
      rw [neg_one_pow_eq_ite]
      simp [hE]
    rw [hsign]; linarith

end

end Submission.Obl.alt_t_eq_two

open LiuBangXiangYu Submission.Obl.push_step_two

theorem Submission.alt_t_eq_two : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) = m - 1 → (G j).length = 3) → (∀ (j : Fin m), (j : ℕ) < m - 2 → (G j).length = 1) → (∀ (j : Fin m), (j : ℕ) = m - 2 → 3 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (List.ofFn G).flatten.length ≤ 2 * m - 2 → (List.ofFn G).flatten.length = 2 * m - 2 → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen hlast3 hhex hlast hlow hsecond IH hNle hNeq
  -- the hypotheses force `m ≥ 3`
  have hm3 : 3 ≤ m := by
    by_contra h
    push Not at h
    interval_cases m
    · obtain ⟨j, hj, -⟩ := hhex
      simp at hj
    · have h0 : 3 ≤ (G 0).length := hsecond 0 (by simp)
      have h1 : (G 1).length = 3 := hlast 1 (by simp)
      have hdec : List.ofFn G = [G 0, G 1] := by
        rw [List.ofFn_succ, List.ofFn_succ]
        simp
      have hN : (List.ofFn G).flatten.length = (G 0).length + (G 1).length := by
        rw [hdec]
        simp
      omega
  -- write `m = n + 1`
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn2 : 2 ≤ n := by omega
  -- the units
  set c : ℝ := 1 / ((2 : ℝ) ^ (n + 1) - 1) with hcdef
  have hApos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) - 1 := by
    have h2 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := by rw [pow_succ]
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [h2]; nlinarith
  have hc : 0 < c := by rw [hcdef]; positivity
  set c' : ℝ := 1 / ((2 : ℝ) ^ n - 1) with hc'def
  have hBpos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
    have h3 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn2
    norm_num at h3
    linarith
  have hc' : 0 < c' := by rw [hc'def]; positivity
  set s : ℝ := ((2 : ℝ) ^ (n + 1) - 1) / ((2 : ℝ) ^ n - 1) with hsdef
  have hs : 0 < s := by rw [hsdef]; exact div_pos hApos hBpos
  have hsc : s * c = c' := by
    rw [hsdef, hcdef, hc'def]
    field_simp
  -- bin `0` is the singleton `[c]`
  have hb0len : (G 0).length = 1 := by
    apply hlow (0 : Fin (n + 1))
    show (0 : ℕ) < n + 1 - 2
    omega
  have hb0sum : (G 0).sum = c := by
    have h := hsum (0 : Fin (n + 1))
    rw [hcdef]
    simpa using h
  obtain ⟨x0, hx0⟩ := List.length_eq_one_iff.mp hb0len
  have hx0c : x0 = c := by
    rw [hx0] at hb0sum
    simpa using hb0sum
  have hG0 : G 0 = [c] := by rw [hx0, hx0c]
  -- split off bin `0`
  set Q' : List ℝ := (List.ofFn (fun i : Fin n => G i.succ)).flatten with hQ'def
  have hQdec : (List.ofFn G).flatten = [c] ++ Q' := by
    rw [List.ofFn_succ, List.flatten_cons, hG0]
  have hN' : Q'.length = 2 * n - 1 := by
    have h := hNeq
    rw [hQdec, List.length_append] at h
    simp only [List.length_singleton] at h
    omega
  have hQ'pos : ∀ x ∈ Q', 0 < x := by
    intro x hx
    rw [hQ'def, List.mem_flatten] at hx
    obtain ⟨bs, hbs, hxb⟩ := hx
    rw [List.mem_ofFn] at hbs
    obtain ⟨i, rfl⟩ := hbs
    exact hpos i.succ x hxb
  -- the rescaled configuration on `n` bins
  set G' : Fin n → List ℝ := fun i => (G i.succ).map (fun x => x * (s / 2)) with hG'def
  have hG'sum : ∀ i : Fin n, (G' i).sum = (2 : ℝ) ^ (i : ℕ) / ((2 : ℝ) ^ n - 1) := by
    intro i
    have h1 : (G' i).sum = (G i.succ).sum * (s / 2) := by
      rw [hG'def]
      exact sum_map_mul _ _
    have h2 : (G i.succ).sum = (2 : ℝ) ^ ((i.succ : ℕ)) / ((2 : ℝ) ^ (n + 1) - 1) :=
      hsum i.succ
    have h3 : ((i.succ : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 := Fin.val_succ i
    rw [h1, h2, h3, hsdef]
    have hAne : ((2 : ℝ) ^ (n + 1) - 1) ≠ 0 := ne_of_gt hApos
    have hBne : ((2 : ℝ) ^ n - 1) ≠ 0 := ne_of_gt hBpos
    field_simp
    rw [pow_succ]
    ring
  have hG'pos : ∀ i : Fin n, ∀ x ∈ G' i, 0 < x := by
    intro i x hx
    rw [hG'def] at hx
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact mul_pos (hpos i.succ y hy) (half_pos hs)
  have hG'flat : (List.ofFn G').flatten = Q'.map (fun x => x * (s / 2)) := by
    rw [hG'def, hQ'def]
    exact flatten_ofFn_map (fun i : Fin n => G i.succ) (fun x => x * (s / 2))
  have hG'len : (List.ofFn G').flatten.length ≤ 2 * n - 1 := by
    rw [hG'flat, List.length_map, hN']
  -- the induction hypothesis at `m' = n`
  have hIH := IH n (by omega) (by omega) G' hG'sum hG'pos hG'len
  have hIH' : (1 + c') / 2 ≤ firstPlayerShare (List.ofFn G').flatten := by
    have e1 : 2 * n - (List.ofFn G').flatten.length = 1 := by
      rw [hG'flat, List.length_map, hN']; omega
    have e2 : 2 * n - (List.ofFn G').flatten.length - 1 = 0 := by
      rw [hG'flat, List.length_map, hN']; omega
    rw [e1] at hIH
    norm_num at hIH
    have hval : (1 + 3 / (3 * ((2 : ℝ) ^ n - 1))) / 2 = (1 + c') / 2 := by
      rw [hc'def]
      have hBne : ((2 : ℝ) ^ n - 1) ≠ 0 := ne_of_gt hBpos
      field_simp
    rwa [hval] at hIH
  -- scaling the given configuration
  have hfps_scaled : firstPlayerShare (List.ofFn G').flatten =
      (s / 2) * firstPlayerShare Q' := by
    rw [hG'flat]
    exact firstPlayerShare_map_mul (half_pos hs) Q'
  have hfpsQ' : (1 + c') / s ≤ firstPlayerShare Q' := by
    have h2 : (1 + c') / 2 ≤ (s / 2) * firstPlayerShare Q' := by
      rw [← hfps_scaled]
      exact hIH'
    have h3 : (2 / s) * ((s / 2) * firstPlayerShare Q') = firstPlayerShare Q' := by
      field_simp
    have h4 : (2 / s) * ((1 + c') / 2) = (1 + c') / s := by
      field_simp
    have h5 : (2 / s) * ((1 + c') / 2) ≤ (2 / s) * ((s / 2) * firstPlayerShare Q') := by
      apply mul_le_mul_of_nonneg_left h2
      positivity
    linarith
  -- the total mass is one
  have hQsum : (List.ofFn G).flatten.sum = 1 := by
    rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
    have hb : ∀ j : Fin (n + 1), (G j).sum = (2 : ℝ) ^ (j : ℕ) * c := by
      intro j
      rw [hsum j, hcdef]
      simp only [div_eq_mul_inv]
      ring
    simp only [hb]
    rw [← Finset.sum_mul, Submission.Obl.toponly_all_ge.geom_sum_two_fin, hcdef]
    have hAne : ((2 : ℝ) ^ (n + 1) - 1) ≠ 0 := ne_of_gt hApos
    field_simp
  have hQ'sum : Q'.sum = 1 - c := by
    have h := hQsum
    rw [hQdec, List.sum_append, List.sum_singleton] at h
    linarith
  -- the remaining pieces have alternating sum at least `2c`
  have haltQ' : 2 * c ≤ alt Q' := by
    have h1 := two_mul_firstPlayerShare Q'
    have h2 : 2 * ((1 + c') / s) ≤ 2 * firstPlayerShare Q' := by linarith
    have h3 : 2 * ((1 + c') / s) - (1 - c) = 2 * c := by
      rw [hsdef, hcdef, hc'def]
      have hAne : ((2 : ℝ) ^ (n + 1) - 1) ≠ 0 := ne_of_gt hApos
      have hBne : ((2 : ℝ) ^ n - 1) ≠ 0 := ne_of_gt hBpos
      field_simp
      ring
    linarith
  -- reinserting the piece `c` costs at most `c`
  have haltQ : c ≤ alt (List.ofFn G).flatten := by
    have hperm : List.Perm (List.ofFn G).flatten (Q' ++ [c]) := by
      rw [hQdec]
      exact List.perm_append_comm
    have h1 : alt (List.ofFn G).flatten = alt (Q' ++ [c]) := alt_perm hperm
    have h2 : alt Q' - c ≤ alt (Q' ++ [c]) :=
      Submission.Obl.alt_t_eq_two.alt_append_singleton_ge_sub
        (fun x hx => le_of_lt (hQ'pos x hx)) (le_of_lt hc)
    rw [h1]
    linarith
  -- conclude
  have hfps : firstPlayerShare (List.ofFn G).flatten =
      (1 + alt (List.ofFn G).flatten) / 2 := by
    have h := two_mul_firstPlayerShare (List.ofFn G).flatten
    rw [hQsum] at h
    linarith
  have e1 : 2 * (n + 1) - (List.ofFn G).flatten.length = 2 := by
    rw [hNeq]; omega
  have e2 : 2 * (n + 1) - (List.ofFn G).flatten.length - 1 = 1 := by
    rw [hNeq]; omega
  rw [e2, e1]
  have hgoal_eq : (1 + ((2 : ℝ) ^ 2 + (-1 : ℝ) ^ 1) / (3 * ((2 : ℝ) ^ (n + 1) - 1))) / 2
      = (1 + c) / 2 := by
    rw [hcdef]
    norm_num
    field_simp
  rw [hgoal_eq, hfps]
  linarith
