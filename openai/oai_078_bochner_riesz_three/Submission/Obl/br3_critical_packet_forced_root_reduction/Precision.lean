import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

/-- Combine finitely many positive precision thresholds before any
finite system, geometric label or current sample is chosen. -/
theorem exists_common_precision {ι : Type*} [Fintype ι] [Nonempty ι]
    (threshold : ι → ℝ) (hpos : ∀ i, 0 < threshold i) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε < ε₀ → ∀ i, ε < threshold i := by
  classical
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  refine ⟨Finset.univ.inf' hne threshold, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff hne).mpr (fun i _ => hpos i)
  · intro ε hε i
    exact hε.trans_le (Finset.inf'_le threshold (Finset.mem_univ i))

/-- A small power cutoff simultaneously makes coarse-fiber trimming
cheap and the corresponding reciprocal tail cutoff at least two. -/
theorem exists_power_precision {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ε ^ θ ≤ 1 / 2 ∧ 2 ≤ ε ^ (-θ) := by
  let ε₀ : ℝ := (1 / 2 : ℝ) ^ (1 / θ)
  have hε₀ : 0 < ε₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hroot : ε₀ ^ θ = 1 / 2 := by
    dsimp [ε₀]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [one_div_mul_cancel hθ.ne', Real.rpow_one]
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε heps
  have hpow : ε ^ θ ≤ 1 / 2 := by
    rw [← hroot]
    exact (Real.rpow_lt_rpow hε.le heps hθ).le
  refine ⟨hpow, ?_⟩
  rw [Real.rpow_neg hε.le]
  rw [← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hε θ)).mpr
  linarith only [hpow]

end Submission.Obl.br3_critical_packet_forced_root_reduction
