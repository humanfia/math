import Mathlib
import ChallengeDeps
import Submission.Obl.alt_append_ge
import Submission.Obl.alt_three_lower
import Submission.Obl.fps_alt
import Submission.Obl.push_step_uncut
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-!
# `Submission.alt_t_ge_three`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.alt_t_ge_three`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/alt_t_ge_three/`
belong to this obligation.

The proof is described in `.hmz/lot/outbox/PROOF.md`.  In short: with
`Q = flattened pieces`, `N = |Q|`, `t = 2m - N` and `c = 1/(2^m-1)`, the target is
`alt Q >= f(t)*c`; letting `r = 1` if `t` is even and `r = 2` if `t` is odd, the
induction hypothesis at `m - r` applied to the rescaled bins `r, ..., m-1` gives
`alt (Q.drop r) >= 2^r f(t-r) c`, and the two or three omitted dyadic pieces are
reinserted with `alt_append_ge`.
-/

namespace Submission.Obl.alt_t_ge_three

open LiuBangXiangYu

/-- The alternating sum of the non-increasing sort is invariant under permutation. -/
lemma alt_perm' {A B : List ℝ} (h : A.Perm B) :
    List.alternatingSum (A.mergeSort (· ≥ ·)) = List.alternatingSum (B.mergeSort (· ≥ ·)) := by
  have h1 : List.Perm (A.mergeSort (· ≥ ·)) (B.mergeSort (· ≥ ·)) :=
    (List.mergeSort_perm A _).trans (h.trans (List.mergeSort_perm B _).symm)
  rw [List.Perm.eq_of_sortedGE (List.sortedGE_mergeSort (l := A))
    (List.sortedGE_mergeSort (l := B)) h1]

/-- The alternating sum of a one-element list. -/
lemma alt_singleton (c : ℝ) :
    List.alternatingSum ([c].mergeSort (· ≥ ·)) = c := by simp

/-- `alt [c, 2c] = c` for `c >= 0`. -/
lemma alt_pair (c : ℝ) (hc : 0 ≤ c) :
    List.alternatingSum ([c, 2 * c].mergeSort (· ≥ ·)) = c := by
  have hp : ([c, 2 * c] : List ℝ).Perm [2 * c, c] := by
    simp [List.Perm.swap]
  have hs : ([2 * c, c] : List ℝ).SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    simp
    linarith
  have he : ([c, 2 * c] : List ℝ).mergeSort (· ≥ ·) = [2 * c, c] :=
    List.Perm.eq_of_sortedGE (List.sortedGE_mergeSort (l := [c, 2 * c])) hs
      ((List.mergeSort_perm _ _).trans hp)
  rw [he]
  simp
  ring

/-- The `f` identity used in the even case: for even `t >= 1`,
`F t = 2 F (t-1) - 3` where `F n = 2^n + (-1)^(n-1)`. -/
lemma f_even (t : ℕ) (ht : t % 2 = 0) (ht1 : 1 ≤ t) :
    (2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1)
      = 2 * ((2 : ℝ) ^ (t - 1) + (-1 : ℝ) ^ (t - 1 - 1)) - 3 := by
  have hpow : (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hs1 : (-1 : ℝ) ^ (t - 1) = -1 :=
    Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
  have hs2 : (-1 : ℝ) ^ (t - 1 - 1) = 1 :=
    Even.neg_one_pow (Nat.even_iff.mpr (by omega))
  rw [hpow, hs1, hs2]
  ring

/-- The `f` identity used in the odd case: for odd `t >= 3`,
`F t = 4 F (t-2) - 3` where `F n = 2^n + (-1)^(n-1)`. -/
lemma f_odd2 (t : ℕ) (ht : t % 2 = 1) (ht2 : 2 ≤ t) :
    (2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1)
      = 4 * ((2 : ℝ) ^ (t - 2) + (-1 : ℝ) ^ (t - 2 - 1)) - 3 := by
  have hpow : (2 : ℝ) ^ t = 4 * (2 : ℝ) ^ (t - 2) := by
    conv_lhs => rw [show t = (t - 2) + 2 by omega]
    rw [pow_add]
    norm_num
    ring
  have hs1 : (-1 : ℝ) ^ (t - 1) = 1 :=
    Even.neg_one_pow (Nat.even_iff.mpr (by omega))
  have hs2 : (-1 : ℝ) ^ (t - 2 - 1) = 1 :=
    Even.neg_one_pow (Nat.even_iff.mpr (by omega))
  rw [hpow, hs1, hs2]
  ring

end Submission.Obl.alt_t_ge_three

open LiuBangXiangYu

theorem Submission.alt_t_ge_three : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) = m - 1 → (G j).length = 3) → (∀ (j : Fin m), (j : ℕ) < m - 2 → (G j).length = 1) → (∀ (j : Fin m), (j : ℕ) = m - 2 → 3 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (List.ofFn G).flatten.length ≤ 2 * m - 2 → (List.ofFn G).flatten.length ≤ 2 * m - 3 → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen0 hlast3le hsecond hlast3eq hlow hsecond3 hIH hlen2 hlen3
  -- ## Step 1: the second-largest bin has at least three pieces.
  have hsec_exists := hsecond
  obtain ⟨j₀, hj₀lt, hj₀ge2⟩ := hsec_exists
  have hj₀val : (j₀ : ℕ) = m - 2 := by
    have h1 : ¬ (j₀ : ℕ) < m - 2 := by
      intro hlt
      have h2 := hlow j₀ hlt
      omega
    omega
  have hj₀sec : 3 ≤ (G j₀).length := hsecond3 j₀ hj₀val
  have hlastlen : (G ⟨m - 1, by omega⟩).length = 3 := hlast3eq ⟨m - 1, by omega⟩ rfl
  -- ## Step 2: `N >= 5`, hence `m >= 4`.
  have hN_eq : (List.ofFn G).flatten.length = ∑ j : Fin m, (G j).length := by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    simp
  have hN5 : 5 ≤ (List.ofFn G).flatten.length := by
    rw [hN_eq]
    have hne : j₀ ≠ (⟨m - 1, by omega⟩ : Fin m) := by
      intro h
      have h1 : (j₀ : ℕ) = ((⟨m - 1, by omega⟩ : Fin m) : ℕ) := congrArg Fin.val h
      simp only [Fin.val_mk] at h1
      omega
    have hsub : ({j₀, (⟨m - 1, by omega⟩ : Fin m)} : Finset (Fin m)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j : Fin m => (G j).length) hsub (fun i _ _ => Nat.zero_le _)
    have hpair : ∑ i ∈ ({j₀, (⟨m - 1, by omega⟩ : Fin m)} : Finset (Fin m)), (G i).length
        = (G j₀).length + (G ⟨m - 1, by omega⟩).length :=
      Finset.sum_pair (f := fun j : Fin m => (G j).length) hne
    rw [hpair] at hle
    omega
  have hm4 : 4 ≤ m := by omega
  clear hj₀val hj₀sec hlastlen hN_eq hN5
  -- ## Step 3: write `m = n + 2` and split off the two singleton bins `0` and `1`.
  obtain ⟨n, hn⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  subst hn
  have hn2 : 2 ≤ n := by omega
  have hnsub : (n + 2) - 2 = n := by omega
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ (n + 2) := by
    calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  set D : ℝ := (2 : ℝ) ^ (n + 2) - 1 with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hQ1 : (List.ofFn G).flatten
      = G 0 ++ G 1 ++ (List.ofFn (fun i : Fin n => G i.succ.succ)).flatten := by
    rw [show (List.ofFn G).flatten
        = G 0 ++ (List.ofFn (fun i : Fin (n + 1) => G i.succ)).flatten from by
      rw [List.ofFn_succ, List.flatten_cons]]
    rw [show (List.ofFn (fun i : Fin (n + 1) => G i.succ)).flatten
        = G 1 ++ (List.ofFn (fun i : Fin n => G i.succ.succ)).flatten from by
      rw [List.ofFn_succ, List.flatten_cons]
      rfl]
    rw [List.append_assoc]
  have hG0val : G 0 = [1 / ((2 : ℝ) ^ (n + 2) - 1)] := by
    have hlen : (G 0).length = 1 := by
      refine hlow 0 ?_
      simp only [Fin.val_zero]
      rw [hnsub]
      omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have hsum0 := hsum (0 : Fin (n + 2))
    rw [ha] at hsum0
    have haval : a = (2 : ℝ) ^ ((0 : Fin (n + 2)) : ℕ) / ((2 : ℝ) ^ (n + 2) - 1) := by
      simpa using hsum0
    rw [ha, haval]
    norm_num
  have hG1val : G 1 = [2 / ((2 : ℝ) ^ (n + 2) - 1)] := by
    have hlen : (G 1).length = 1 := by
      refine hlow 1 ?_
      show (1 : ℕ) < (n + 2) - 2
      rw [hnsub]
      omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have hsum1 := hsum (1 : Fin (n + 2))
    rw [ha] at hsum1
    have haval : a = (2 : ℝ) ^ ((1 : Fin (n + 2)) : ℕ) / ((2 : ℝ) ^ (n + 2) - 1) := by
      simpa using hsum1
    rw [ha, haval]
    norm_num
  have htake1 : (List.ofFn G).flatten.take 1 = [1 / ((2 : ℝ) ^ (n + 2) - 1)] := by
    rw [hQ1, hG0val]; simp
  have hdrop1 : (List.ofFn G).flatten.drop 1
      = G 1 ++ (List.ofFn (fun i : Fin n => G i.succ.succ)).flatten := by
    rw [hQ1, hG0val]; simp
  have htake2 : (List.ofFn G).flatten.take 2
      = [1 / ((2 : ℝ) ^ (n + 2) - 1), 2 / ((2 : ℝ) ^ (n + 2) - 1)] := by
    rw [hQ1, hG0val, hG1val]; simp
  have hdrop2 : (List.ofFn G).flatten.drop 2
      = (List.ofFn (fun i : Fin n => G i.succ.succ)).flatten := by
    rw [hQ1, hG0val, hG1val]; simp
  have hposQ : ∀ x ∈ (List.ofFn G).flatten, 0 ≤ x := by
    intro x hx
    rw [List.mem_flatten] at hx
    obtain ⟨l, hl, hxl⟩ := hx
    rw [List.mem_ofFn] at hl
    obtain ⟨j, rfl⟩ := hl
    exact le_of_lt (hpos j x hxl)
  have hposDrop : ∀ r : ℕ, ∀ x ∈ (List.ofFn G).flatten.drop r, 0 ≤ x := by
    intro r x hx
    exact hposQ x (List.mem_of_mem_drop hx)
  have hposTake : ∀ r : ℕ, ∀ x ∈ (List.ofFn G).flatten.take r, 0 ≤ x := by
    intro r x hx
    exact hposQ x (List.mem_of_mem_take hx)
  -- ## Step 4: `Q.sum = 1`.
  have hQsum : (List.ofFn G).flatten.sum = 1 := by
    rw [Submission.Obl.push_step_uncut.sum_flatten_list, List.map_ofFn, List.sum_ofFn]
    have hterm : ∀ j : Fin (n + 2), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 2) - 1) :=
      fun j => by simpa using hsum j
    have hgeo : ∑ j : Fin (n + 2), (2 : ℝ) ^ (j : ℕ) = (2 : ℝ) ^ (n + 2) - 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      have h := geom_sum_eq (x := (2 : ℝ)) (by norm_num) (n + 2)
      rw [h]
      norm_num
    calc ∑ j : Fin (n + 2), (G j).sum
        = ∑ j : Fin (n + 2), (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 2) - 1) :=
          Finset.sum_congr rfl (fun j _ => hterm j)
      _ = (∑ j : Fin (n + 2), (2 : ℝ) ^ (j : ℕ)) / ((2 : ℝ) ^ (n + 2) - 1) := by
          rw [Finset.sum_div]
      _ = ((2 : ℝ) ^ (n + 2) - 1) / ((2 : ℝ) ^ (n + 2) - 1) := by rw [hgeo]
      _ = 1 := div_self hDne
  -- ## Step 5: the two parity cases.
  set N : ℕ := (List.ofFn G).flatten.length with hND
  set t : ℕ := 2 * (n + 2) - N with htD
  have ht3 : 3 ≤ t := by omega
  have h2final : 2 * firstPlayerShare (List.ofFn G).flatten
      = 1 + List.alternatingSum (((List.ofFn G).flatten).mergeSort (· ≥ ·)) := by
    have h := Submission.fps_alt ((List.ofFn G).flatten)
    rw [hQsum] at h
    simpa using h
  by_cases htpar : t % 2 = 0
  · -- ### `t` even: peel the single dyadic piece `c`, `r = 1`.
    have hr1 : 1 ≤ 2 * (n + 2) - (List.ofFn G).flatten.length - 1 := by omega
    have hB := Submission.alt_three_lower (n + 2) (by omega) G hsum hpos hlen0 hlast3le
      hsecond hlast3eq hlow hsecond3 hIH hlen2 hlen3 1 le_rfl (by norm_num) hr1
    rw [← hND, ← htD, ← hD] at hB
    have hB' : 2 * (((2 : ℝ) ^ (t - 1) + (-1 : ℝ) ^ (t - 1 - 1)) / (3 * D))
        ≤ List.alternatingSum ((((List.ofFn G).flatten).drop 1).mergeSort (· ≥ ·)) := by
      simpa using hB
    have hA := Submission.alt_append_ge ((List.ofFn G).flatten.drop 1)
      ((List.ofFn G).flatten.take 1) (hposDrop 1) (hposTake 1)
    have htakeval : List.alternatingSum ((((List.ofFn G).flatten).take 1).mergeSort (· ≥ ·))
        = 1 / D := by
      rw [htake1, ← hD]
      exact Submission.Obl.alt_t_ge_three.alt_singleton _
    have hperm : ((List.ofFn G).flatten.drop 1 ++ (List.ofFn G).flatten.take 1).Perm
        (List.ofFn G).flatten := by
      have h1 : ((List.ofFn G).flatten.drop 1 ++ (List.ofFn G).flatten.take 1).Perm
          ((List.ofFn G).flatten.take 1 ++ (List.ofFn G).flatten.drop 1) :=
        List.perm_append_comm
      rw [List.take_append_drop] at h1
      exact h1
    have haltQeq : List.alternatingSum
          (((List.ofFn G).flatten.drop 1 ++ (List.ofFn G).flatten.take 1).mergeSort (· ≥ ·))
        = List.alternatingSum (((List.ofFn G).flatten).mergeSort (· ≥ ·)) :=
      Submission.Obl.alt_t_ge_three.alt_perm' hperm
    have hid : ((2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1)) / (3 * D)
        = 2 * (((2 : ℝ) ^ (t - 1) + (-1 : ℝ) ^ (t - 1 - 1)) / (3 * D)) - 1 / D := by
      have h := Submission.Obl.alt_t_ge_three.f_even t htpar (by omega)
      field_simp
      linarith
    have halt : ((2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1)) / (3 * D)
        ≤ List.alternatingSum (((List.ofFn G).flatten).mergeSort (· ≥ ·)) := by
      rw [haltQeq] at hA
      rw [htakeval] at hA
      rw [hid]
      linarith
    have hgoal : (1 + ((2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1)) / (3 * D)) / 2
        ≤ firstPlayerShare (List.ofFn G).flatten := by
      have h2 := h2final
      linarith
    exact hgoal
  · -- ### `t` odd: peel the two dyadic pieces `c, 2c`, `r = 2`.
    have htodd : t % 2 = 1 := by omega
    have hr2 : 1 ≤ 2 * (n + 2) - (List.ofFn G).flatten.length - 2 := by omega
    have hB := Submission.alt_three_lower (n + 2) (by omega) G hsum hpos hlen0 hlast3le
      hsecond hlast3eq hlow hsecond3 hIH hlen2 hlen3 2 (by norm_num) (by norm_num) hr2
    rw [← hND, ← htD, ← hD] at hB
    have hB' : 4 * (((2 : ℝ) ^ (t - 2) + (-1 : ℝ) ^ (t - 2 - 1)) / (3 * D))
        ≤ List.alternatingSum ((((List.ofFn G).flatten).drop 2).mergeSort (· ≥ ·)) := by
      have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h4] at hB
      simpa using hB
    have hA := Submission.alt_append_ge ((List.ofFn G).flatten.drop 2)
      ((List.ofFn G).flatten.take 2) (hposDrop 2) (hposTake 2)
    have h1D : (0 : ℝ) < 1 / D := div_pos one_pos hDpos
    have htakeval : List.alternatingSum ((((List.ofFn G).flatten).take 2).mergeSort (· ≥ ·))
        = 1 / D := by
      rw [htake2, ← hD]
      have h := Submission.Obl.alt_t_ge_three.alt_pair (1 / D) (le_of_lt h1D)
      simpa [div_eq_mul_inv] using h
    have hperm : ((List.ofFn G).flatten.drop 2 ++ (List.ofFn G).flatten.take 2).Perm
        (List.ofFn G).flatten := by
      have h1 : ((List.ofFn G).flatten.drop 2 ++ (List.ofFn G).flatten.take 2).Perm
          ((List.ofFn G).flatten.take 2 ++ (List.ofFn G).flatten.drop 2) :=
        List.perm_append_comm
      rw [List.take_append_drop] at h1
      exact h1
    have haltQeq : List.alternatingSum
          (((List.ofFn G).flatten.drop 2 ++ (List.ofFn G).flatten.take 2).mergeSort (· ≥ ·))
        = List.alternatingSum (((List.ofFn G).flatten).mergeSort (· ≥ ·)) :=
      Submission.Obl.alt_t_ge_three.alt_perm' hperm
    have hid : ((2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1)) / (3 * D)
        = 4 * (((2 : ℝ) ^ (t - 2) + (-1 : ℝ) ^ (t - 2 - 1)) / (3 * D)) - 1 / D := by
      have h := Submission.Obl.alt_t_ge_three.f_odd2 t htodd (by omega)
      field_simp
      linarith
    have halt : ((2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1)) / (3 * D)
        ≤ List.alternatingSum (((List.ofFn G).flatten).mergeSort (· ≥ ·)) := by
      rw [haltQeq] at hA
      rw [htakeval] at hA
      rw [hid]
      linarith
    have hgoal : (1 + ((2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1)) / (3 * D)) / 2
        ≤ firstPlayerShare (List.ofFn G).flatten := by
      have h2 := h2final
      linarith
    exact hgoal
