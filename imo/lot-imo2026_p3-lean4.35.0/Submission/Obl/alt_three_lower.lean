import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.toponly_all_ge
import Submission.Obl.fps_alt
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-!
# `Submission.alt_three_lower`

The induction-hypothesis reduction behind `alt_t_ge_three`.

With `c = 1/(2^m-1)`, `Q = (List.ofFn G).flatten`, `N = |Q|` and `t = 2m - N`, the
thesis is `alt (Q.drop r) >= 2^r f(t-r) c` for `r = 1` or `r = 2`, where
`f(n) = (2^n + (-1)^(n-1))/3`.

The bins `r, ..., m-1`, rescaled by the factor `s = (2^m-1)/((2^(m-r)-1) * 2^r)`,
form a genuine `(m-r)`-bins configuration `G'`: its `j`-th bin has sum
`2^j/(2^(m-r)-1)`, all its entries are positive, and it has `N - r <= 2(m-r) - 1`
pieces.  So the (strong) induction hypothesis used with `m' = m-r` bounds the
first-player share of `(List.ofFn G').flatten` from below.  The multiset of
`(List.ofFn G').flatten` is that of `Q.drop r` scaled by `s`, so
`firstPlayerShare (List.ofFn G').flatten = s * firstPlayerShare (Q.drop r)`.
Combining this with the dictionary lemma `2 * fps L = L.sum + alt L` and the total
mass identity gives the claim, the arithmetic identity being
`2 * (1/s) * (1 + F/(3(2^(m-r)-1))) - (1 - (2^r-1)c) = 2^r F/(3(2^m-1))`
for `F = 2^(t-r) + (-1)^(t-r-1)`.
-/

namespace Submission.Obl.alt_three_lower

open LiuBangXiangYu
open Submission.Obl.push_step_two

noncomputable section

end

end Submission.Obl.alt_three_lower

open LiuBangXiangYu Submission.Obl.push_step_two

theorem Submission.alt_three_lower : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) = m - 1 → (G j).length = 3) → (∀ (j : Fin m), (j : ℕ) < m - 2 → (G j).length = 1) → (∀ (j : Fin m), (j : ℕ) = m - 2 → 3 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (List.ofFn G).flatten.length ≤ 2 * m - 2 → (List.ofFn G).flatten.length ≤ 2 * m - 3 → ∀ (r : ℕ), 1 ≤ r → r ≤ 2 → 1 ≤ 2 * m - (List.ofFn G).flatten.length - r → (2 : ℝ) ^ r * (((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - r) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - r - 1)) / (3 * ((2 : ℝ) ^ m - 1))) ≤ List.alternatingSum (((List.ofFn G).flatten.drop r).mergeSort (· ≥ ·)) := by
  intro m hm G hsum hpos hlen0 hlast3le hsecond hlast3eq hlow hsecond3 IH hlen2 hlen3 r hr1 hr2 hleft
  -- ## Step 1: the bins `m-2` and `m-1` are distinct and both have at least three pieces,
  -- hence `N >= 6` and `m >= 5`.
  have hm2 : 2 ≤ m := by
    obtain ⟨j, hj, -⟩ := hsecond
    have := j.isLt
    omega
  obtain ⟨j₀, hj₀lt, hj₀ge2⟩ := hsecond
  have hj₀val : (j₀ : ℕ) = m - 2 := by
    have h1 : ¬ (j₀ : ℕ) < m - 2 := by
      intro hlt
      have h2 := hlow j₀ hlt
      omega
    omega
  have hj₀sec : 3 ≤ (G j₀).length := hsecond3 j₀ hj₀val
  have hlastlen : (G ⟨m - 1, by omega⟩).length = 3 := hlast3eq ⟨m - 1, by omega⟩ rfl
  have hne : j₀ ≠ (⟨m - 1, by omega⟩ : Fin m) := by
    intro h
    have h1 : (j₀ : ℕ) = ((⟨m - 1, by omega⟩ : Fin m) : ℕ) := congrArg Fin.val h
    simp only at h1
    omega
  have hN_eq : (List.ofFn G).flatten.length = ∑ j : Fin m, (G j).length := by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    simp
  have hN6 : 6 ≤ (List.ofFn G).flatten.length := by
    rw [hN_eq]
    have hsub : ({j₀, (⟨m - 1, by omega⟩ : Fin m)} : Finset (Fin m)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j : Fin m => (G j).length) hsub (fun i _ _ => Nat.zero_le _)
    have hpair : ∑ i ∈ ({j₀, (⟨m - 1, by omega⟩ : Fin m)} : Finset (Fin m)), (G i).length
        = (G j₀).length + (G ⟨m - 1, by omega⟩).length :=
      Finset.sum_pair (f := fun j : Fin m => (G j).length) hne
    rw [hpair] at hle
    omega
  have hm5 : 5 ≤ m := by omega
  obtain ⟨n, hn⟩ : ∃ n, m = n + 5 := ⟨m - 5, by omega⟩
  subst hn
  -- ## Step 2: the unit `c`, the total mass and the first two bins.
  have hApos : (0 : ℝ) < (2 : ℝ) ^ (n + 5) - 1 := by
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h2
    linarith
  have hAne : ((2 : ℝ) ^ (n + 5) - 1) ≠ 0 := ne_of_gt hApos
  set c : ℝ := 1 / ((2 : ℝ) ^ (n + 5) - 1) with hcdef
  have hQsum : (List.ofFn G).flatten.sum = 1 := by
    rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
    have hb : ∀ j : Fin (n + 5), (G j).sum = (2 : ℝ) ^ (j : ℕ) * c := by
      intro j
      rw [hsum j, hcdef]
      simp only [div_eq_mul_inv]
      ring
    simp only [hb]
    rw [← Finset.sum_mul, Submission.Obl.toponly_all_ge.geom_sum_two_fin, hcdef]
    field_simp
  have hlen0bin : (G 0).length = 1 := by
    apply hlow (0 : Fin (n + 5))
    show (0 : ℕ) < n + 5 - 2
    omega
  have hlen1bin : (G 1).length = 1 := by
    apply hlow (1 : Fin (n + 5))
    show (1 : ℕ) < n + 5 - 2
    omega
  have hG0sum : (G 0).sum = c := by
    have h := hsum (0 : Fin (n + 5))
    rw [hcdef]
    simpa using h
  have hG1sum : (G 1).sum = 2 * c := by
    have h := hsum (1 : Fin (n + 5))
    rw [hcdef]
    have h1 : ((1 : Fin (n + 5)) : ℕ) = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, pow_one] at h
    rw [h]
    rw [div_eq_mul_inv, one_div]
  -- ## Step 3: split the flattened list after the first and the first two bins.
  set tail1 : List ℝ := (List.ofFn (fun i : Fin (n + 4) => G i.succ)).flatten with htail1
  set tail2 : List ℝ := (List.ofFn (fun i : Fin (n + 3) => G i.succ.succ)).flatten with htail2
  have hflat1 : (List.ofFn G).flatten = G 0 ++ tail1 := by
    rw [htail1]
    exact show (List.ofFn G).flatten
        = G 0 ++ (List.ofFn (fun i : Fin (n + 4) => G i.succ)).flatten from by
      rw [List.ofFn_succ, List.flatten_cons]
  have hflat2 : (List.ofFn G).flatten = G 0 ++ G 1 ++ tail2 := by
    rw [htail2]
    rw [show (List.ofFn G).flatten
        = G 0 ++ (List.ofFn (fun i : Fin (n + 4) => G i.succ)).flatten from by
      rw [List.ofFn_succ, List.flatten_cons]]
    rw [show (List.ofFn (fun i : Fin (n + 4) => G i.succ)).flatten
        = G 1 ++ (List.ofFn (fun i : Fin (n + 3) => G i.succ.succ)).flatten from by
      rw [List.ofFn_succ, List.flatten_cons]
      rfl]
    rw [List.append_assoc]
  have hN1 : (List.ofFn G).flatten.length = tail1.length + 1 := by
    rw [hflat1, List.length_append, hlen0bin]
    omega
  have hN2 : (List.ofFn G).flatten.length = tail2.length + 2 := by
    rw [hflat2, List.length_append, List.length_append, hlen0bin, hlen1bin]
    omega
  have hpow : (2 : ℝ) ^ (n + 5) = 2 * (2 : ℝ) ^ (n + 4) := by
    rw [show n + 5 = (n + 4) + 1 by omega, pow_succ]
    ring
  have hpow2 : (2 : ℝ) ^ (n + 5) = 4 * (2 : ℝ) ^ (n + 3) := by
    rw [show n + 5 = (n + 3) + 2 by omega, pow_add]
    ring
  -- ## Step 4: split on `r ∈ {1,2}`.
  have hr12 : r = 1 ∨ r = 2 := by omega
  rcases hr12 with h | h
  · -- ### Case `r = 1`: drop the singleton bin `0`, keep the bins `1, ..., m-1`.
    subst h
    have hBpos : (0 : ℝ) < (2 : ℝ) ^ (n + 4) - 1 := by
      have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h2
      linarith
    have hBne : ((2 : ℝ) ^ (n + 4) - 1) ≠ 0 := ne_of_gt hBpos
    set s : ℝ := ((2 : ℝ) ^ (n + 5) - 1) / (((2 : ℝ) ^ (n + 4) - 1) * 2) with hsdef
    have hs : 0 < s := div_pos hApos (mul_pos hBpos (by norm_num))
    set G' : Fin (n + 4) → List ℝ := fun i => (G i.succ).map (fun x => x * s) with hG'def
    have hG'sum : ∀ i : Fin (n + 4),
        (G' i).sum = (2 : ℝ) ^ (i : ℕ) / ((2 : ℝ) ^ (n + 4) - 1) := by
      intro i
      have h1 : (G' i).sum = (G i.succ).sum * s := by
        rw [hG'def]
        exact sum_map_mul _ _
      have h2 : (G i.succ).sum = (2 : ℝ) ^ ((i.succ : Fin (n + 5)) : ℕ) / ((2 : ℝ) ^ (n + 5) - 1) :=
        hsum i.succ
      have h3 : ((i.succ : Fin (n + 5)) : ℕ) = (i : ℕ) + 1 := Fin.val_succ i
      rw [h1, h2, h3, hsdef]
      field_simp
      rw [pow_succ]
      ring
    have hG'pos : ∀ i : Fin (n + 4), ∀ x ∈ G' i, 0 < x := by
      intro i x hx
      rw [hG'def] at hx
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact mul_pos (hpos i.succ y hy) hs
    have hG'flat : (List.ofFn G').flatten = tail1.map (fun x => x * s) := by
      rw [hG'def, htail1]
      exact flatten_ofFn_map (fun i : Fin (n + 4) => G i.succ) (fun x => x * s)
    have hG'len : (List.ofFn G').flatten.length ≤ 2 * (n + 4) - 1 := by
      rw [hG'flat, List.length_map]
      omega
    have hIH1 := IH (n + 4) (by omega) (by omega) G' hG'sum hG'pos hG'len
    have e1 : 2 * (n + 4) - (List.ofFn G').flatten.length
        = 2 * (n + 5) - (List.ofFn G).flatten.length - 1 := by
      rw [hG'flat, List.length_map, hN1]
      omega
    have e2 : 2 * (n + 4) - (List.ofFn G').flatten.length - 1
        = 2 * (n + 5) - (List.ofFn G).flatten.length - 1 - 1 := by
      rw [hG'flat, List.length_map, hN1]
      omega
    rw [e2, e1] at hIH1
    have hdrop1 : (List.ofFn G).flatten.drop 1 = tail1 := by
      obtain ⟨a0, ha0⟩ := List.length_eq_one_iff.mp hlen0bin
      rw [hflat1, ha0]
      simp
    have hfps_scaled : firstPlayerShare (List.ofFn G').flatten
        = s * firstPlayerShare ((List.ofFn G).flatten.drop 1) := by
      rw [hG'flat, hdrop1]
      exact firstPlayerShare_map_mul hs tail1
    have hIHscaled : (1 + ((2 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 1) +
          (-1 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 1 - 1)) /
          (3 * ((2 : ℝ) ^ (n + 4) - 1))) / 2
        ≤ s * firstPlayerShare ((List.ofFn G).flatten.drop 1) := by
      rw [← hfps_scaled]
      exact hIH1
    have hfps_drop : (1 / s) * ((1 + ((2 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 1) +
          (-1 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 1 - 1)) /
          (3 * ((2 : ℝ) ^ (n + 4) - 1))) / 2)
        ≤ firstPlayerShare ((List.ofFn G).flatten.drop 1) := by
      have h1 : (1 / s) * ((1 + ((2 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 1) +
            (-1 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 1 - 1)) /
            (3 * ((2 : ℝ) ^ (n + 4) - 1))) / 2)
          ≤ (1 / s) * (s * firstPlayerShare ((List.ofFn G).flatten.drop 1)) :=
        mul_le_mul_of_nonneg_left hIHscaled (le_of_lt (one_div_pos.mpr hs))
      have h2 : (1 / s) * (s * firstPlayerShare ((List.ofFn G).flatten.drop 1))
          = firstPlayerShare ((List.ofFn G).flatten.drop 1) := by
        field_simp
      linarith
    have hsum_drop : ((List.ofFn G).flatten.drop 1).sum = 1 - c := by
      rw [hdrop1]
      have h := hQsum
      rw [hflat1, List.sum_append, hG0sum] at h
      linarith
    have harith : 2 * ((1 / s) * ((1 + ((2 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 1) +
          (-1 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 1 - 1)) /
          (3 * ((2 : ℝ) ^ (n + 4) - 1))) / 2)) - (1 - c)
        = 2 * (((2 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 1) +
          (-1 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 1 - 1)) /
          (3 * ((2 : ℝ) ^ (n + 5) - 1))) := by
      have h2Pne : 2 * (2 : ℝ) ^ (n + 4) - 1 ≠ 0 := by
        rw [← hpow]
        exact hAne
      rw [hsdef, hcdef, hpow]
      field_simp
      ring
    have hfa := Submission.fps_alt ((List.ofFn G).flatten.drop 1)
    rw [hsum_drop] at hfa
    have hgoal : (2 : ℝ) ^ 1 * (((2 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 1) +
          (-1 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 1 - 1)) /
          (3 * ((2 : ℝ) ^ (n + 5) - 1)))
        ≤ List.alternatingSum (((List.ofFn G).flatten.drop 1).mergeSort (· ≥ ·)) := by
      rw [show (2 : ℝ) ^ 1 = 2 by norm_num]
      linarith
    exact hgoal
  · -- ### Case `r = 2`: drop the singleton bins `0, 1`, keep the bins `2, ..., m-1`.
    subst h
    have hBpos : (0 : ℝ) < (2 : ℝ) ^ (n + 3) - 1 := by
      have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h2
      linarith
    have hBne : ((2 : ℝ) ^ (n + 3) - 1) ≠ 0 := ne_of_gt hBpos
    set s : ℝ := ((2 : ℝ) ^ (n + 5) - 1) / (((2 : ℝ) ^ (n + 3) - 1) * 4) with hsdef
    have hs : 0 < s := div_pos hApos (mul_pos hBpos (by norm_num))
    set G' : Fin (n + 3) → List ℝ := fun i => (G i.succ.succ).map (fun x => x * s) with hG'def
    have hG'sum : ∀ i : Fin (n + 3),
        (G' i).sum = (2 : ℝ) ^ (i : ℕ) / ((2 : ℝ) ^ (n + 3) - 1) := by
      intro i
      have h1 : (G' i).sum = (G i.succ.succ).sum * s := by
        rw [hG'def]
        exact sum_map_mul _ _
      have h2 : (G i.succ.succ).sum
          = (2 : ℝ) ^ ((i.succ.succ : Fin (n + 5)) : ℕ) / ((2 : ℝ) ^ (n + 5) - 1) :=
        hsum i.succ.succ
      have h3 : ((i.succ.succ : Fin (n + 5)) : ℕ) = (i : ℕ) + 2 := by
        rw [Fin.val_succ, Fin.val_succ]
      rw [h1, h2, h3, hsdef]
      have h4 : (2 : ℝ) ^ ((i : ℕ) + 2) = (2 : ℝ) ^ (i : ℕ) * 4 := by
        rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 by omega, pow_succ, pow_succ]
        ring
      field_simp
      rw [h4]
      ring
    have hG'pos : ∀ i : Fin (n + 3), ∀ x ∈ G' i, 0 < x := by
      intro i x hx
      rw [hG'def] at hx
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact mul_pos (hpos i.succ.succ y hy) hs
    have hG'flat : (List.ofFn G').flatten = tail2.map (fun x => x * s) := by
      rw [hG'def, htail2]
      exact flatten_ofFn_map (fun i : Fin (n + 3) => G i.succ.succ) (fun x => x * s)
    have hG'len : (List.ofFn G').flatten.length ≤ 2 * (n + 3) - 1 := by
      rw [hG'flat, List.length_map]
      omega
    have hIH1 := IH (n + 3) (by omega) (by omega) G' hG'sum hG'pos hG'len
    have e1 : 2 * (n + 3) - (List.ofFn G').flatten.length
        = 2 * (n + 5) - (List.ofFn G).flatten.length - 2 := by
      rw [hG'flat, List.length_map, hN2]
      omega
    have e2 : 2 * (n + 3) - (List.ofFn G').flatten.length - 1
        = 2 * (n + 5) - (List.ofFn G).flatten.length - 2 - 1 := by
      rw [hG'flat, List.length_map, hN2]
      omega
    rw [e2, e1] at hIH1
    have hdrop2 : (List.ofFn G).flatten.drop 2 = tail2 := by
      obtain ⟨a0, ha0⟩ := List.length_eq_one_iff.mp hlen0bin
      obtain ⟨a1, ha1⟩ := List.length_eq_one_iff.mp hlen1bin
      rw [hflat2, ha0, ha1]
      simp
    have hfps_scaled : firstPlayerShare (List.ofFn G').flatten
        = s * firstPlayerShare ((List.ofFn G).flatten.drop 2) := by
      rw [hG'flat, hdrop2]
      exact firstPlayerShare_map_mul hs tail2
    have hIHscaled : (1 + ((2 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 2) +
          (-1 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 2 - 1)) /
          (3 * ((2 : ℝ) ^ (n + 3) - 1))) / 2
        ≤ s * firstPlayerShare ((List.ofFn G).flatten.drop 2) := by
      rw [← hfps_scaled]
      exact hIH1
    have hfps_drop : (1 / s) * ((1 + ((2 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 2) +
          (-1 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 2 - 1)) /
          (3 * ((2 : ℝ) ^ (n + 3) - 1))) / 2)
        ≤ firstPlayerShare ((List.ofFn G).flatten.drop 2) := by
      have h1 : (1 / s) * ((1 + ((2 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 2) +
            (-1 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 2 - 1)) /
            (3 * ((2 : ℝ) ^ (n + 3) - 1))) / 2)
          ≤ (1 / s) * (s * firstPlayerShare ((List.ofFn G).flatten.drop 2)) :=
        mul_le_mul_of_nonneg_left hIHscaled (le_of_lt (one_div_pos.mpr hs))
      have h2 : (1 / s) * (s * firstPlayerShare ((List.ofFn G).flatten.drop 2))
          = firstPlayerShare ((List.ofFn G).flatten.drop 2) := by
        field_simp
      linarith
    have hsum_drop : ((List.ofFn G).flatten.drop 2).sum = 1 - 3 * c := by
      rw [hdrop2]
      have h := hQsum
      rw [hflat2, List.sum_append, List.sum_append, hG0sum, hG1sum] at h
      linarith
    have harith : 2 * ((1 / s) * ((1 + ((2 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 2) +
          (-1 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 2 - 1)) /
          (3 * ((2 : ℝ) ^ (n + 3) - 1))) / 2)) - (1 - 3 * c)
        = 4 * (((2 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 2) +
          (-1 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 2 - 1)) /
          (3 * ((2 : ℝ) ^ (n + 5) - 1))) := by
      have h2Pne : 4 * (2 : ℝ) ^ (n + 3) - 1 ≠ 0 := by
        rw [← hpow2]
        exact hAne
      rw [hsdef, hcdef, hpow2]
      field_simp
      ring
    have hfa := Submission.fps_alt ((List.ofFn G).flatten.drop 2)
    rw [hsum_drop] at hfa
    have hgoal : (2 : ℝ) ^ 2 * (((2 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 2) +
          (-1 : ℝ) ^ (2 * (n + 5) - (List.ofFn G).flatten.length - 2 - 1)) /
          (3 * ((2 : ℝ) ^ (n + 5) - 1)))
        ≤ List.alternatingSum (((List.ofFn G).flatten.drop 2).mergeSort (· ≥ ·)) := by
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
      linarith
    exact hgoal
