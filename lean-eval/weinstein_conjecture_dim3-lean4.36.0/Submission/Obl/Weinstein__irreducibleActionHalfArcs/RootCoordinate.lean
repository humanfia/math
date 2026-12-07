import Mathlib

/-! # Inversion of a one-sided real analytic germ in a root coordinate -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open Filter Set
open scoped Topology

/-- Along the positive half-line, a germ vanishing at zero either misses all positive
values or admits a single analytic inverse in a positive integral root of the value. -/
theorem positive_root_inverse {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ 0) ∨
    ∃ (n : ℕ) (k : ℝ → ℝ), 0 < n ∧ AnalyticAt ℝ k 0 ∧ k 0 = 0 ∧
      Tendsto k (𝓝[>] 0) (𝓝[>] 0) ∧
      (∀ᶠ y in 𝓝[>] (0 : ℝ), f (k (y ^ (1 / (n : ℝ)))) = y) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t ∧ k ((f t) ^ (1 / (n : ℝ))) = t) := by
  by_cases hzero : ∀ᶠ x in 𝓝 (0 : ℝ), f x = 0
  · exact Or.inl ((hzero.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le)
  obtain ⟨n, g, hg, hg0, he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hzero
  simp only [sub_zero, smul_eq_mul] at he
  have hn : 0 < n := by
    by_contra! h
    have := he.self_of_nhds
    simp [Nat.eq_zero_of_le_zero h, hz, hg0.symm] at this
  have htpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  rcases lt_or_gt_of_ne hg0 with hneg | hpos
  · left
    filter_upwards [htpos, he.filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.eventually_lt continuousAt_const hneg).filter_mono
        nhdsWithin_le_nhds] with t ht het hgt
    rw [het]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_pos ht n).le hgt.le
  right
  let u := fun t => Real.exp (Real.log (g t) * (1 / (n : ℝ)))
  have hu : AnalyticAt ℝ u 0 :=
    ((hg.log hpos).mul analyticAt_const).rexp
  have hup (t : ℝ) : 0 < u t := Real.exp_pos _
  let p := fun t => t * u t
  have hp : AnalyticAt ℝ p 0 := analyticAt_id.mul hu
  have hp0 : p 0 = 0 := zero_mul _
  have hpd : deriv p 0 ≠ 0 := by
    have hd := (hasDerivAt_id (0 : ℝ)).mul hu.differentiableAt.hasDerivAt
    have heq : deriv (id * u) 0 = u 0 := by simpa using hd.deriv
    exact heq.trans_ne (hup 0).ne'
  let k := hp.hasStrictDerivAt.localInverse p _ 0 hpd
  have hk : AnalyticAt ℝ k 0 := hp0 ▸ hp.analyticAt_localInverse hpd
  have hleft : ∀ᶠ t in 𝓝 (0 : ℝ), k (p t) = t :=
    hp.hasStrictDerivAt.eventually_left_inverse hpd
  have hright : ∀ᶠ y in 𝓝 (0 : ℝ), p (k y) = y :=
    hp0 ▸ hp.hasStrictDerivAt.eventually_right_inverse hpd
  have hk0 : k 0 = 0 := by simpa only [hp0] using hleft.self_of_nhds
  have hkt : Tendsto k (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [hk0] using hk.continuousAt.tendsto
  have hkpos : Tendsto k (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hkt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hright.filter_mono nhdsWithin_le_nhds, htpos] with y hey hy
    exact (mul_pos_iff_of_pos_right (hup (k y))).mp (hey.symm ▸ hy : 0 < p (k y))
  have hfactor : ∀ᶠ t in 𝓝 (0 : ℝ), f t = p t ^ n := by
    filter_upwards [he, continuousAt_const.eventually_lt hg.continuousAt hpos] with t het hgt
    rw [het, show p t ^ n = t ^ n * u t ^ n from mul_pow ..]
    congr 1
    dsimp [u]
    rw [← Real.rpow_def_of_pos hgt, one_div, Real.rpow_inv_natCast_pow hgt.le hn.ne']
  let root := fun y : ℝ => y ^ (1 / (n : ℝ))
  have hroot : Tendsto root (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hr : Continuous root := continuous_id.rpow_const fun _ => Or.inr (by positivity)
    have h0 : root 0 = 0 := Real.zero_rpow (by positivity)
    simpa only [h0] using hr.tendsto 0
  refine ⟨n, k, hn, hk, hk0, hkpos, ?_, ?_⟩
  · filter_upwards [htpos, ((hkt.comp hroot).eventually hfactor).filter_mono nhdsWithin_le_nhds,
      (hroot.eventually hright).filter_mono nhdsWithin_le_nhds] with y hy hf' hinv
    change f (k (root y)) = _
    simp only [Function.comp_apply] at hf'
    rw [hf', hinv]
    simpa only [root, one_div] using Real.rpow_inv_natCast_pow hy.le hn.ne'
  · filter_upwards [htpos, hfactor.filter_mono nhdsWithin_le_nhds,
      hleft.filter_mono nhdsWithin_le_nhds] with t ht hft hinv
    have hpt : 0 < p t := mul_pos ht (hup _)
    rw [hft, one_div, Real.pow_rpow_inv_natCast hpt.le hn.ne']
    exact ⟨pow_pos hpt _, hinv⟩

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
