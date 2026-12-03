import Submission.Obl.br3_affine_block_law_closure_rules.TiedRateTests

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Filter MeasureTheory Set
open scoped Topology

/-- Integrating a derivative lower bound for a Lipschitz profile. -/
theorem profile_lower_of_deriv {f : ℝ → ℝ} {c : ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hf0 : f 0 = 0)
    (hder : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (0 : ℝ) 1 → c ≤ deriv f t)
    (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : c * d ≤ f d := by
  have hAC := hf.lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := d)
  have hn0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by simp [ae_iff]
  have hn1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by simp [ae_iff]
  have hbound : (fun _ : ℝ => c) ≤ᵐ[volume.restrict (Icc (0 : ℝ) d)] deriv f := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hder, hn0, hn1] with t ht ht0 ht1 htd
    exact ht ⟨lt_of_le_of_ne htd.1 ht0.symm,
      lt_of_le_of_ne (htd.2.trans hd1) ht1⟩
  have h := intervalIntegral.integral_mono_ae_restrict hd0
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c) volume 0 d)
    hAC.intervalIntegrable_deriv hbound
  rw [hAC.integral_deriv_eq_sub, hf0] at h
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h

/-- Local projection tests at each sufficiently small increment bound the derivative. -/
theorem derivative_lower_of_local_tests (H : Submission.Lib.BR3FiniteCore.ProjHyp)
    {F : ℝ → ℝ} {j s u : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hu : 0 < u) (hus : u ≤ s) (hF : DifferentiableAt ℝ F j)
    (htest : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      ProjectionTests s u ((F (j + a) - F j) / a)) :
    (s + u) / 2 ≤ deriv F j := by
  obtain ⟨a₀, ha₀, htest⟩ := htest
  have hlim : Tendsto (fun a : ℝ => (F (j + a) - F j) / a)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv F j)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hF.hasDerivAt.tendsto_slope_zero_right
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a < a₀ :=
    (eventually_lt_nhds ha₀).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with a ha ha₀'
  have h := Submission.Lib.BR3FiniteCore.rate_of_projConfigs H hs
    (by linarith) hu (hus.trans hs1) (htest a ha ha₀')
  have hmin : min 1 (min s ((s + u) / 2)) = (s + u) / 2 := by
    rw [show min s ((s + u) / 2) = (s + u) / 2 from min_eq_right (by linarith)]
    exact min_eq_right (by linarith)
  rwa [hmin] at h

/-- The reciprocal directional bootstrap closes by an infimum argument.
Both profiles are fixed before the local tests. A lower starting rate s/2
and the improvement u -> (s+u)/2 force the full rate s on both profiles. -/
theorem directional_profile_bootstrap {s : ℝ} (hs : 0 < s)
    (F : Fin 2 → ℝ → ℝ) (K : Fin 2 → NNReal)
    (hlip : ∀ i, LipschitzWith (K i) (F i)) (hzero : ∀ i, F i 0 = 0)
    (hbase : ∀ i d, d ∈ Ioc (0 : ℝ) 1 → s / 2 * d ≤ F i d)
    (hstep : ∀ u : ℝ, 0 < u → u < s →
      (∀ i d, d ∈ Icc (0 : ℝ) 1 → u * d ≤ F i d) →
      ∀ i, ∀ᵐ j ∂(volume : Measure ℝ), j ∈ Ioo (0 : ℝ) 1 →
        (s + u) / 2 ≤ deriv (F i) j) :
    ∀ i d, d ∈ Icc (0 : ℝ) 1 → s * d ≤ F i d := by
  let S : Set ℝ := {a | ∃ (i : Fin 2) (d : ℝ), d ∈ Ioc (0 : ℝ) 1 ∧ a = F i d / d}
  have hne : S.Nonempty := ⟨F 0 1 / 1, 0, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  have hbd : BddBelow S := by
    refine ⟨s / 2, ?_⟩
    rintro a ⟨i, d, hd, rfl⟩
    exact (le_div_iff₀ hd.1).mpr (hbase i d hd)
  have hhalf : s / 2 ≤ sInf S := by
    apply le_csInf hne
    rintro a ⟨i, d, hd, rfl⟩
    exact (le_div_iff₀ hd.1).mpr (hbase i d hd)
  let u := min s (sInf S)
  have hu : 0 < u := lt_min hs (by linarith)
  have hus : u ≤ s := min_le_left _ _
  have hprefix : ∀ i d, d ∈ Icc (0 : ℝ) 1 → u * d ≤ F i d := by
    intro i d hd
    rcases hd.1.eq_or_lt with h | h
    · rw [← h, hzero]
      simp
    · have hratio : u ≤ F i d / d := (min_le_right _ _).trans
        (csInf_le hbd ⟨i, d, ⟨h, hd.2⟩, rfl⟩)
      exact (le_div_iff₀ h).mp hratio
  have hsu : s ≤ u := by
    by_contra hn
    have hus' : u < s := lt_of_not_ge hn
    have hder := hstep u hu hus' hprefix
    have himproved : ∀ i d, d ∈ Icc (0 : ℝ) 1 → (s + u) / 2 * d ≤ F i d := by
      intro i d hd
      exact profile_lower_of_deriv (hlip i) (hzero i) (hder i) d hd.1 hd.2
    have hinf : (s + u) / 2 ≤ sInf S := by
      apply le_csInf hne
      rintro a ⟨i, d, hd, rfl⟩
      exact (le_div_iff₀ hd.1).mpr (himproved i d ⟨hd.1.le, hd.2⟩)
    have hcontr : (s + u) / 2 ≤ u := le_min (by linarith) hinf
    linarith
  have hueq : u = s := le_antisymm hus hsu
  simpa only [hueq] using hprefix

end Submission.Obl.br3_affine_block_law_closure_rules
