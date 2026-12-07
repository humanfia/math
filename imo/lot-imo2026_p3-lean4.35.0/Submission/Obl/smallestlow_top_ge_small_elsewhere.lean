import Mathlib
import ChallengeDeps
import Submission.Obl.many_cut_three_near_many
import Submission.Obl.push_step_two
import Submission.Obl.toponly_all_ge
set_option linter.unusedVariables false

/-!
# `Submission.smallestlow_top_ge_small_elsewhere`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.smallestlow_top_ge_small_elsewhere`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/smallestlow_top_ge_small_elsewhere/`
belong to this obligation.
-/

theorem Submission.smallestlow_top_ge_small_elsewhere : ∀ (n : ℕ), 0 < n + 1 → ∀ (G : Fin (n + 1) → List ℝ) (t1 t2 t3 : ℝ), (∀ (j : Fin (n + 1)), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1)) → (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * (n + 1) - 1 → (∀ (j : Fin (n + 1)), (j : ℕ) = n → 3 ≤ (G j).length) → (∃ (j : Fin (n + 1)), (j : ℕ) < n ∧ 2 ≤ (G j).length) → (∀ (j : Fin (n + 1)), (j : ℕ) = n → (G j).length = 3) → (∀ (j : Fin (n + 1)), (j : ℕ) < n - 1 → (G j).length = 1) → (∀ (j : Fin (n + 1)), (j : ℕ) = n - 1 → (G j).length = 2) → (∀ (m' : ℕ), 0 < m' → m' < n + 1 → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → G (Fin.last n) = [t1, t2, t3] → 2 * max (min t1 t2) (min (max t1 t2) t3) < (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) - ((2 : ℝ) ^ (n - 2) + 2 * (-1 : ℝ) ^ (n - 2)) / (3 * ((2 : ℝ) ^ (n + 1) - 1)) → (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) < t3 → min (min t1 t2) t3 ≤ (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) → ((∀ (x : ℝ), x ∈ G (Fin.last n) → 1 / ((2 : ℝ) ^ (n + 1) - 1) ≤ x) ∧ (∃ (j : Fin (n + 1)) (x : ℝ), x ∈ G j ∧ x < 1 / ((2 : ℝ) ^ (n + 1) - 1))) → (1 + ((2 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ (n + 1) - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro n hn G t1 t2 t3 hsum hpos hlen htop hcut htop3 hsingle htwo hIH hlast hmid ht3 hmin hboth
  -- The bound `D = 2^(n+1) - 1` and the scale `c = 1/D`.
  set D : ℝ := (2 : ℝ) ^ (n + 1) - 1 with hDdef
  have hDpos : 0 < D := by
    rw [hDdef]
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
      calc (1 : ℝ) = 2 ^ 0 := by norm_num
        _ < 2 ^ (n + 1) := by apply pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hDne' : (2 : ℝ) ^ (n + 1) - 1 ≠ 0 := by rw [← hDdef]; exact hDne
  set c : ℝ := 1 / D with hcdef
  have hcpos : 0 < c := by rw [hcdef]; exact one_div_pos.mpr hDpos
  -- The bin sums are bounded by `2^j c`.
  have hcap : ∀ j : Fin (n + 1), (G j).sum ≤ (2 : ℝ) ^ (j : ℕ) * c := by
    intro j
    rw [hsum j, hcdef, div_eq_mul_inv, one_div]
  have hne : ∀ j : Fin (n + 1), G j ≠ [] := by
    intro j hj
    have h := hsum j
    rw [hj, List.sum_nil] at h
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) / D := div_pos (by positivity) hDpos
    linarith [h.symm]
  -- The general alternating-sum bound of `many_cut_three_near_many`.
  have hcore := Submission.Obl.many_cut_three_near_many.coreN (n + 1) c hcpos
    (List.ofFn G).flatten.length G hne hcap hpos rfl
  unfold Submission.Obl.many_cut_three_near_many.Good at hcore
  -- The total sum of all pieces is one.
  have hsum1 : (List.ofFn G).flatten.sum = 1 := by
    rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
    have hb : ∀ j : Fin (n + 1), (G j).sum = (2 : ℝ) ^ (j : ℕ) * c := by
      intro j
      rw [hsum j, hcdef, div_eq_mul_inv, one_div]
    simp only [hb]
    rw [← Finset.sum_mul, Submission.Obl.toponly_all_ge.geom_sum_two_fin, hcdef, hDdef]
    field_simp
  have hzero : ((2 : ℝ) ^ (n + 1) - 1) * c - (List.ofFn G).flatten.sum = 0 := by
    rw [hsum1, hcdef, ← hDdef]
    field_simp
    norm_num
  -- The exponent `k = 2(n+1) - |flatten G|` is at least one.
  have hk : 1 ≤ 2 * (n + 1) - (List.ofFn G).flatten.length := by omega
  obtain ⟨k, hk'⟩ : ∃ k : ℕ, 2 * (n + 1) - (List.ofFn G).flatten.length = k + 1 := by
    exact ⟨2 * (n + 1) - (List.ofFn G).flatten.length - 1, by omega⟩
  have hFval : Submission.Obl.many_cut_three_near_many.F
        (2 * (n + 1) - (List.ofFn G).flatten.length) * c
      = ((2 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length)
          + (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1))
        / (3 * ((2 : ℝ) ^ (n + 1) - 1)) := by
    rw [hk', Submission.Obl.many_cut_three_near_many.F_succ, hcdef, hDdef]
    rw [show k + 1 - 1 = k from by omega]
    field_simp
  have halt : ((2 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length)
        + (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1))
        / (3 * ((2 : ℝ) ^ (n + 1) - 1))
      ≤ Submission.Obl.push_step_two.alt (List.ofFn G).flatten := by
    rw [← hFval]
    linarith
  have htwo := Submission.Obl.push_step_two.two_mul_firstPlayerShare (List.ofFn G).flatten
  rw [hsum1] at htwo
  linarith
