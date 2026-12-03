import Submission.Obl.br3_endpoint_expansion.FourierMoments

namespace Submission.Obl.br3_endpoint_expansion

open MeasureTheory Set
open scoped Interval Topology

theorem endpointAmplitude_symbol_bound {β : ℝ} (hβ : 0 ≤ β) (c : ℂ)
    (hc : c.re = 0) (hcn : 1 ≤ ‖c‖) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ‖iteratedDeriv j (endpointAmplitude β c) R‖ ≤ C * R ^ (-β - 1 - (j : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := power_cutoff_integral_bound (β + (j : ℝ))
    (add_nonneg hβ (Nat.cast_nonneg j)) (contDiff_endpointFactor β)
    (fun t ht => endpointFactor_zero β ht.le)
  refine ⟨‖c‖ ^ j * C, mul_nonneg (pow_nonneg (norm_nonneg _) _) hC, ?_⟩
  intro R hR
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hqr : (c * (R : ℂ)).re = 0 := by simp [Complex.mul_re, hc]
  have hqn : R ≤ ‖c * (R : ℂ)‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hRp.le]
    calc
      R = 1 * R := (one_mul R).symm
      _ ≤ ‖c‖ * R := mul_le_mul_of_nonneg_right hcn hRp.le
  rw [iteratedDeriv_endpointAmplitude hβ c hc, norm_mul, norm_pow]
  calc
    _ ≤ ‖c‖ ^ j * (C * R ^ (-(β + (j : ℝ)) - 1)) :=
      mul_le_mul_of_nonneg_left (hbound R hR (c * (R : ℂ)) hqr hqn)
        (pow_nonneg (norm_nonneg _) _)
    _ = _ := by
      rw [show -(β + (j : ℝ)) - 1 = -β - 1 - (j : ℝ) by ring]
      ring

lemma two_pi_I_re : (2 * Real.pi * Complex.I : ℂ).re = 0 := by simp

lemma one_le_norm_two_pi_I : 1 ≤ ‖(2 * Real.pi * Complex.I : ℂ)‖ := by
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_two,
    Complex.norm_of_nonneg Real.pi_pos.le]
  linarith [Real.two_le_pi]

end Submission.Obl.br3_endpoint_expansion
