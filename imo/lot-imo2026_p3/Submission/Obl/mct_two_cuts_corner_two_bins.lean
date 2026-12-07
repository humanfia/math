import Mathlib
import ChallengeDeps
import Submission.Obl.many_cut_three_near_many
import Submission.Obl.toponly_all_ge
set_option linter.unusedVariables false

/-!
# `Submission.mct_two_cuts_corner_two_bins`

The corner `d = 1` with the two lower cuts in two distinct bins.

The proof does not need the structure of the corner at all: the accepted
obligation `o069` (`Submission.Obl.many_cut_three_near_many`) contains, in its
module, the general core lemma `coreN`: for any configuration of `m` bins whose
bin sums are at most `2^j c`, with `c > 0` and `N` pieces,

`F (2m - N) * c - ((2^m - 1) * c - (flatten G).sum) ≤ alt (flatten G)`.

Here `d = 2m - N = 1`, the bin sums are exactly `2^j c` with `c = 1/(2^m - 1)`
and the total sum is `1`, so `F 1 * c = c ≤ alt (flatten G)`, and the dictionary
`2 * firstPlayerShare = sum + alt` turns this into the claim.
-/

open LiuBangXiangYu

theorem Submission.mct_two_cuts_corner_two_bins : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → ((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m + 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 4 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (2 * m - (List.ofFn G).flatten.length = 1) → ¬ (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 3 ≤ (G j).length) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen htop3 hcut hLsum htop4 hIH hd hno3
  set c : ℝ := 1 / ((2 : ℝ) ^ m - 1) with hcdef
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
    have h2 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
      have h := pow_succ (2 : ℝ) (m - 1)
      rwa [Nat.sub_add_cancel hm] at h
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    rw [h2]; nlinarith
  have hDne : ((2 : ℝ) ^ m - 1) ≠ 0 := ne_of_gt hDpos
  have hcpos : 0 < c := by rw [hcdef]; exact one_div_pos.mpr hDpos
  have hne : ∀ j : Fin m, G j ≠ [] := by
    intro j hj
    have h := hsum j
    rw [hj] at h
    simp at h
    exact (div_ne_zero (pow_ne_zero _ (by norm_num)) hDne) h.symm
  have hcap : ∀ j : Fin m, (G j).sum ≤ (2 : ℝ) ^ (j : ℕ) * c := by
    intro j
    rw [hsum j, hcdef, div_eq_mul_inv, one_div]
  have hcore := Submission.Obl.many_cut_three_near_many.coreN m c hcpos
    (List.ofFn G).flatten.length G hne hcap hpos rfl
  unfold Submission.Obl.many_cut_three_near_many.Good at hcore
  have hsumQ : (List.ofFn G).flatten.sum = 1 := by
    rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
    have hb : ∀ j : Fin m, (G j).sum = (2 : ℝ) ^ (j : ℕ) * c := by
      intro j; rw [hsum j, hcdef, div_eq_mul_inv, one_div]
    simp only [hb]
    rw [← Finset.sum_mul, Submission.Obl.toponly_all_ge.geom_sum_two_fin, hcdef]
    field_simp
  have hdelta : ((2 : ℝ) ^ m - 1) * c - (List.ofFn G).flatten.sum = 0 := by
    rw [hsumQ, hcdef]
    field_simp
    norm_num
  have halt : c ≤ Submission.Obl.push_step_two.alt (List.ofFn G).flatten := by
    rw [hd, hdelta] at hcore
    norm_num [Submission.Obl.many_cut_three_near_many.F] at hcore
    linarith
  have htwo := Submission.Obl.push_step_two.two_mul_firstPlayerShare (List.ofFn G).flatten
  rw [hsumQ] at htwo
  have hfin : (1 + c) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
    linarith
  rw [hd]
  have hgoal : (1 + ((2 : ℝ) ^ 1 + (-1 : ℝ) ^ (1 - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2
      = (1 + c) / 2 := by
    rw [hcdef]
    norm_num
    field_simp
  rw [hgoal]
  exact hfin
