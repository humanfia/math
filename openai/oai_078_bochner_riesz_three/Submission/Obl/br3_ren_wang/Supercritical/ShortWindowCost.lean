import Submission.Obl.br3_ren_wang.Supercritical.GlobalProfileCost

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

/-- If the terminal observation stays above the original precision,
every unusable window is short. Its total logarithmic length is at most
`K * ℓ * log(1/ρ)`, including repeated cuts and zero-length windows. -/
theorem short_window_length_sum_le {ρ ℓ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hℓ : 0 ≤ ℓ) (N K : ℕ) (lev : ℕ → ℕ)
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ K → lev i ≤ lev j)
    (hterminal : ρ ≤ mesh N (lev K)) :
    (∑ i ∈ range K, if ρ ≤ mesh N (lev (i + 1)) ∧
        wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ ℓ then 0 else
      ((N : ℝ) * Real.log 2) * ((lev (i + 1) : ℝ) - lev i)) ≤
      (K : ℝ) * ℓ * Real.log (1 / ρ) := by
  have hlog : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg (by rw [one_le_div hρ]; exact hρ1.le)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hterm (i : ℕ) (hi : i ∈ range K) :
      (if ρ ≤ mesh N (lev (i + 1)) ∧ wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ ℓ then 0 else
        ((N : ℝ) * Real.log 2) * ((lev (i + 1) : ℝ) - lev i)) ≤
      ℓ * Real.log (1 / ρ) := by
    have hiK : i < K := mem_range.mp hi
    have hfin : ρ ≤ mesh N (lev (i + 1)) :=
      hterminal.trans (mesh_mono N (hmono (i + 1) K (by omega) le_rfl))
    by_cases hl : wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ ℓ
    · rw [if_pos ⟨hfin, hl⟩]
      exact mul_nonneg hℓ hlog
    · rw [if_neg (by tauto)]
      have hh := Real.log_lt_log (Real.rpow_pos_of_pos hρ ℓ) (lt_of_not_ge hl)
      rw [Real.log_rpow hρ] at hh
      have hlg : Real.log (1 / wmesh N (lev i) (lev (i + 1))) < ℓ * Real.log (1 / ρ) := by
        simp only [one_div, Real.log_inv]
        linarith only [hh]
      rw [log_inv_wmesh, Nat.cast_sub (hmono i (i + 1) (by omega) (by omega))] at hlg
      linarith only [hlg, hlog4]
  have hs := sum_le_sum hterm
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_assoc] using hs

end Submission.Obl.br3_ren_wang.Supercritical
