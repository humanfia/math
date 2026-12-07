import Mathlib
import ChallengeDeps
import Submission.Obl.many_cut_three_near_many
import Submission.Obl.push_step_two
import Submission.Obl.toponly_all_ge
set_option linter.unusedVariables false

/-!
# `Submission.push_step_many_three`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.push_step_many_three`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/push_step_many_three/`
belong to this obligation.

The proof uses the core lemma of o069 (`Submission.Obl.many_cut_three_near_many.coreN`):
for nonempty bins `G j` of positive pieces with `(G j).sum ≤ 2^j c`, the alternating sum
of the descending sort of the flattening satisfies
`F (2m - N) * c - ((2^m - 1)c - sum) ≤ alt`, where `N` is the number of pieces and
`F 0 = 0`, `F (n+1) = (2^(n+1) + (-1)^n)/3`.  For the geometric configuration of the
target (`c = 1/(2^m - 1)` and exact bin sums) the slack term vanishes and
`F (2m - N) * c` is exactly the numerator of the frozen conclusion; the dictionary
`2 * firstPlayerShare L = L.sum + alt L` finishes.
-/

namespace Submission.Obl.push_step_many_three

/-- `F (2m - N)` at `N ≤ 2m - 1` is the value appearing in the target. -/
lemma F_eq_target (m N : ℕ) (hm : 0 < m) (hN : N ≤ 2 * m - 1) :
    Submission.Obl.many_cut_three_near_many.F (2 * m - N) =
      ((2 : ℝ) ^ (2 * m - N) + (-1 : ℝ) ^ (2 * m - N - 1)) / 3 := by
  have e : 2 * m - N = (2 * m - N - 1) + 1 := by omega
  conv_lhs => rw [e]
  rw [Submission.Obl.many_cut_three_near_many.F_succ]
  rw [show 2 * m - N - 1 + 1 = 2 * m - N from by omega]

end Submission.Obl.push_step_many_three

theorem Submission.push_step_many_three : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) = m - 1 → (G j).length = 3) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen htop3 hcut htop3eq hIH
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
  have hFval : Submission.Obl.many_cut_three_near_many.F
        (2 * m - (List.ofFn G).flatten.length) * c
      = ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) +
          (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1))
        / (3 * ((2 : ℝ) ^ m - 1)) := by
    rw [Submission.Obl.push_step_many_three.F_eq_target m (List.ofFn G).flatten.length hm hlen,
      hcdef]
    field_simp [hDne]
  have htwo := Submission.Obl.push_step_two.two_mul_firstPlayerShare (List.ofFn G).flatten
  have hfin : (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) +
        (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2
      ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
    rw [← hFval]
    linarith
  exact hfin
