import Mathlib
import ChallengeDeps
import Submission.Obl.many_cut_three_near_many
import Submission.Obl.push_step_two
import Submission.Obl.toponly_all_ge
set_option linter.unusedVariables false

/-!
# `Submission.mct_two_cuts_d_ge_two`

The case `d = 2m - N ≠ 1` of the induction step for `many_cut_two`.

The proof follows the route recorded by session x0196 (post of 2026-11-19T03:02Z
on o057): the accepted obligation `o069` (`Submission.Obl.many_cut_three_near_many`,
in lib since 2026-11-19T01:57Z) contains, in its module, the general core lemma
`coreN`: for any configuration of `m` bins whose bin sums are at most `2^j c`,
with `c > 0` and `N` pieces,

`F (2m - N) * c - ((2^m - 1) * c - (flatten G).sum) ≤ alt (flatten G)`.

Here the bin sums are exactly `2^j c` with `c = 1/(2^m - 1)` and the total sum is
`1`, so the core lemma gives `F d * c ≤ alt (flatten G)` with `d = 2m - N ≥ 1`
(because `N ≤ 2m - 1`).  Since `F d = (2^d + (-1)^(d-1))/3`, the dictionary
`2 * firstPlayerShare = sum + alt` turns this into the claim.  The hypothesis
`d ≠ 1` is not needed: the argument covers every `d ≥ 1`.
-/

theorem Submission.mct_two_cuts_d_ge_two : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → ((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m + 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 4 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (2 * m - (List.ofFn G).flatten.length ≠ 1) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen htop3 hcut hLsum htop4 hIH hd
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
      intro j
      rw [hsum j, hcdef, div_eq_mul_inv, one_div]
    simp only [hb]
    rw [← Finset.sum_mul, Submission.Obl.toponly_all_ge.geom_sum_two_fin, hcdef]
    field_simp
  have hdelta0 : ((2 : ℝ) ^ m - 1) * c - (List.ofFn G).flatten.sum = 0 := by
    rw [hsumQ, hcdef]
    field_simp
    ring
  have hF : Submission.Obl.many_cut_three_near_many.F
      (2 * m - (List.ofFn G).flatten.length) * c
      ≤ Submission.Obl.push_step_two.alt (List.ofFn G).flatten := by
    linarith
  have ht : 1 ≤ 2 * m - (List.ofFn G).flatten.length := by omega
  have hFval : Submission.Obl.many_cut_three_near_many.F
        (2 * m - (List.ofFn G).flatten.length) * c
      = ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) +
          (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1))
        / (3 * ((2 : ℝ) ^ m - 1)) := by
    have e : 2 * m - (List.ofFn G).flatten.length
        = (2 * m - (List.ofFn G).flatten.length - 1) + 1 := by omega
    rw [e, Submission.Obl.many_cut_three_near_many.F_succ, hcdef]
    rw [show 2 * m - (List.ofFn G).flatten.length - 1 + 1
        = 2 * m - (List.ofFn G).flatten.length from by omega]
    field_simp [hDne]
  have htwo := Submission.Obl.push_step_two.two_mul_firstPlayerShare (List.ofFn G).flatten
  have hsum1 : (List.ofFn G).flatten.sum = 1 := hsumQ
  have hfin : (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) +
        (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2
      ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
    rw [← hFval]
    linarith
  exact hfin
