import Submission.Obl.br3_affine_block_law_closure_rules.SelectedPairStep
import Submission.Obl.br3_affine_block_law_closure_rules.DirectionProfiles

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Filter Set MeasureTheory
open scoped Topology

theorem derivative_lower_of_right_quotients {F : ℝ → ℝ} {j c : ℝ}
    (hF : DifferentiableAt ℝ F j)
    (hbound : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      c ≤ (F (j + a) - F j) / a) : c ≤ deriv F j := by
  obtain ⟨a₀, ha₀, hbound⟩ := hbound
  have hlim : Tendsto (fun a : ℝ => (F (j + a) - F j) / a)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv F j)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hF.hasDerivAt.tendsto_slope_zero_right
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a < a₀ :=
    (eventually_lt_nhds ha₀).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with a ha ha'
  exact hbound a ha ha'

namespace BlockLawSequence

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (S : BlockLawSequence r A s σ)
    (T : DirectionProfileSelection S.ρ S.pairLaw S.pairDirection S.pairPin)

/-- The reciprocal derivative improvement now follows from the actual
finite pair sequence, with no additional projection-test hypothesis. -/
theorem reciprocal_derivative_bound (H : Submission.Lib.BR3RateModel.ProjectionHypothesis)
    (ht : r 1 = r 2) (hs : 0 < s) (hs1 : s ≤ 1) (i : Fin 2)
    {u j : ℝ} (hu : 0 < u) (hus : u ≤ s) (hj : j ∈ Ioo (0 : ℝ) 1)
    (hDiff : DifferentiableAt ℝ (T.profile i) j)
    (hLower : ∀ d : ℝ, 0 ≤ d → d ≤ 1 → u * d ≤ T.profile (otherPin i) d) :
    (s + u) / 2 ≤ deriv (T.profile i) j := by
  apply derivative_lower_of_right_quotients hDiff
  refine ⟨min (j / 3) ((1 - j) / 2), lt_min (by linarith [hj.1]) (by linarith [hj.2]), ?_⟩
  intro a ha ha₀
  have haj : 2 * a < j := by have := ha₀.trans_le (min_le_left _ _); linarith
  have hja : j + a < 1 := by have := ha₀.trans_le (min_le_right _ _); linarith
  have h := ReferenceTest.rate_ge H hs (by linarith) hu (hus.trans hs1)
    (S.local_reference_tests T ht hs i hu.le hj.1 ha hja haj hLower)
  have hmin : min 1 (min s ((s + u) / 2)) = (s + u) / 2 := by
    rw [min_eq_right (show (s + u) / 2 ≤ s by linarith), min_eq_right (by linarith)]
  rwa [hmin] at h

theorem reciprocal_derivative_ae (H : Submission.Lib.BR3RateModel.ProjectionHypothesis)
    (ht : r 1 = r 2) (hs : 0 < s) (hs1 : s ≤ 1)
    {u : ℝ} (hu : 0 < u) (hus : u ≤ s)
    (hLower : ∀ i d, d ∈ Icc (0 : ℝ) 1 → u * d ≤ T.profile i d) (i : Fin 2) :
    ∀ᵐ j ∂(volume : Measure ℝ), j ∈ Ioo (0 : ℝ) 1 → (s + u) / 2 ≤ deriv (T.profile i) j := by
  filter_upwards [(T.lipschitz i).ae_differentiableAt] with j hj hI
  exact S.reciprocal_derivative_bound T H ht hs hs1 i hu hus hI hj
    (fun d hd0 hd1 => hLower (otherPin i) d ⟨hd0, hd1⟩)

/-- Once the elementary two-pin base is supplied, the actual reciprocal
tests force both fixed direction profiles to have the full exponent. -/
theorem full_profiles_of_base (H : Submission.Lib.BR3RateModel.ProjectionHypothesis)
    (ht : r 1 = r 2) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : ∀ i d, d ∈ Ioc (0 : ℝ) 1 → s / 2 * d ≤ T.profile i d) :
    ∀ i d, d ∈ Icc (0 : ℝ) 1 → s * d ≤ T.profile i d := by
  apply directional_profile_bootstrap hs T.profile (fun _ => 1) T.lipschitz T.zero hbase
  intro u hu hus hLower i
  exact S.reciprocal_derivative_ae T H ht hs hs1 hu hus.le hLower i

end BlockLawSequence

end Submission.Obl.br3_affine_block_law_closure_rules
