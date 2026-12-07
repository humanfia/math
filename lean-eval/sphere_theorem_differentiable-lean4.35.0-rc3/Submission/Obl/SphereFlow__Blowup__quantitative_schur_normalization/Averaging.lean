import Mathlib

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

lemma sum_off_diagonal (n : ℕ) (a : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else a) =
      (n : ℝ) * ((n : ℝ) - 1) * a := by
  have heq (i j : Fin n) : (if i = j then (0 : ℝ) else a) =
      a - (if i = j then a else 0) := by split_ifs <;> simp
  simp_rw [heq, Finset.sum_sub_distrib]
  simp
  ring

/-- The normalized off-diagonal trace is as close to a constant as each
sectional term. This is the scalar-curvature averaging argument. -/
theorem average_error (n : ℕ) (hn : 2 ≤ n) (K : Fin n → Fin n → ℝ)
    (κ ε : ℝ) (hdiag : ∀ i, K i i = 0)
    (hround : ∀ i j, i ≠ j → |K i j - κ| ≤ ε) :
    |(∑ i, ∑ j, K i j) / ((n : ℝ) * ((n : ℝ) - 1)) - κ| ≤ ε := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hpoint (i j : Fin n) :
      |K i j - (if i = j then 0 else κ)| ≤ if i = j then 0 else ε := by
    split_ifs with h
    · subst j
      simp [hdiag]
    · exact hround i j h
  have hsum : |(∑ i, ∑ j, K i j) - (n : ℝ) * ((n : ℝ) - 1) * κ| ≤
      (n : ℝ) * ((n : ℝ) - 1) * ε := by
    rw [← sum_off_diagonal n κ, ← sum_off_diagonal n ε]
    simp_rw [← Finset.sum_sub_distrib]
    calc
      |∑ i, ∑ j, (K i j - (if i = j then 0 else κ))| ≤
          ∑ i, |∑ j, (K i j - (if i = j then 0 else κ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |K i j - (if i = j then 0 else κ)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, if i = j then 0 else ε :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
  rw [div_sub' (ne_of_gt hd), abs_div, abs_of_pos hd]
  exact (div_le_iff₀ hd).mpr (by simpa only [mul_comm ε] using hsum)

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
