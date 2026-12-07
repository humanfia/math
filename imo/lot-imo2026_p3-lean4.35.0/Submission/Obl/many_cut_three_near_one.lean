import Mathlib
import ChallengeDeps
import Submission.Obl.fps_alt
import Submission.Obl.many_cut_three_near_one.Bound
set_option linter.unusedVariables false

/-!
# `Submission.many_cut_three_near_one`

The frozen statement is an instance of the generalized alternating-sum bound
`Submission.Obl.many_cut_three_near_one.core_bound` (`delta = 0`), converted to
the `firstPlayerShare` language with `Submission.fps_alt`.
-/

theorem Submission.many_cut_three_near_one : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → ¬ (((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m) ∧ ¬ (((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m + 1) → (∀ (j : Fin m), (j : ℕ) = m - 1 → 4 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) < m - 2 → (G j).length = 1) → (((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m + 2) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hN htop3 hcut hne htop4 hunit hLsum hIH
  set c : ℝ := 1 / ((2 : ℝ) ^ m - 1) with hcdef
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
    have h2 : (2 : ℝ) ^ m ≥ 2 := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  have hc : 0 < c := by rw [hcdef]; positivity
  -- the bin sums in the `c` normalisation
  have hcap : ∀ j : Fin m, (G j).sum ≤ (2 : ℝ) ^ (j : ℕ) * c := by
    intro j
    rw [hsum j, hcdef, div_eq_mul_inv, one_div]
  -- every bin is nonempty
  have hne' : ∀ j, G j ≠ [] := by
    intro j h
    have h1 : (G j).sum = 0 := by rw [h]; simp
    have h3 : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1) := by positivity
    rw [hsum j] at h1
    linarith
  -- the total sum is one
  have hsum1 : (List.ofFn G).flatten.sum = 1 := by
    rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
    have h1 : ∀ j : Fin m, (G j).sum = (2 : ℝ) ^ (j : ℕ) * c := by
      intro j
      rw [hsum j, hcdef, div_eq_mul_inv, one_div]
    simp only [h1]
    rw [← Finset.sum_mul, Submission.Obl.toponly_all_ge.geom_sum_two_fin, hcdef]
    field_simp
  -- apply the generalized bound
  have hcore := Submission.Obl.many_cut_three_near_one.core_bound m (by omega) c hc
    (List.ofFn G).flatten.length G hne' hpos hcap rfl (by omega)
  have hdelta0 : ((2 : ℝ) ^ m - 1) * c - (List.ofFn G).flatten.sum = 0 := by
    rw [hsum1, hcdef]
    field_simp
    ring
  have halt_ge :
      Submission.Obl.many_cut_three_near_one.Fp (2 * m - (List.ofFn G).flatten.length) * c
        ≤ List.alternatingSum ((List.ofFn G).flatten.mergeSort (· ≥ ·)) := by
    rw [← Submission.Obl.many_cut_three_near_one.altSort_eq_alternatingSum]
    linarith
  -- identify `Fp (2m-N) c` with the expression in the statement
  have hFp_eq :
      Submission.Obl.many_cut_three_near_one.Fp (2 * m - (List.ofFn G).flatten.length) * c
        = ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length)
            + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1))
          / (3 * ((2 : ℝ) ^ m - 1)) := by
    unfold Submission.Obl.many_cut_three_near_one.Fp
    rw [hcdef]
    have hlt : 1 ≤ 2 * m - (List.ofFn G).flatten.length := by omega
    have hsplit : 2 * m - (List.ofFn G).flatten.length
        = (2 * m - (List.ofFn G).flatten.length - 1) + 1 := by omega
    have hsign : (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length)
        = -(-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1) := by
      conv_lhs => rw [hsplit]
      rw [pow_succ]; ring
    rw [hsign]
    have hne : ((2 : ℝ) ^ m - 1) ≠ 0 := ne_of_gt hDpos
    field_simp
    ring_nf
  rw [hFp_eq] at halt_ge
  -- convert to the first-player share
  have hfps := Submission.fps_alt (List.ofFn G).flatten
  rw [hsum1] at hfps
  linarith
