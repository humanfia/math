/-
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li
Adapted from: lean-pool:Chudnovsky
LeanPool.Chudnovsky, SingularModuli/Valence.lean
-/
import Submission.Lib.PrimeModularPolynomial.JInvariant
noncomputable section
namespace Submission.Lib.PrimeModularPolynomial
open UpperHalfPlane Complex ModularForm EisensteinSeries
open scoped Real Manifold MatrixGroups Modular Topology
/-- Every `τ : ℍ` is `SL(2,ℤ)`-equivalent to a point of the closed fundamental domain `𝒟`,
and `j` is constant along this move. Wrapper of `ModularGroup.exists_smul_mem_fd` and
`j_smul`; used by the surjectivity argument (move a would-be limit point into `𝒟`). -/
theorem exists_smul_mem_fd_j (τ : ℍ) :
    ∃ γ : SL(2, ℤ), γ • τ ∈ ModularGroup.fd ∧ j (γ • τ) = j τ := by
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  exact ⟨γ, hγ, j_smul γ τ⟩
/-- The simple pole at infinity makes the norm of j tend to infinity. -/
theorem tendsto_norm_j : Filter.Tendsto (fun τ : ℍ => ‖j τ‖) atImInfty Filter.atTop := by
  have hE : Filter.Tendsto (fun τ : ℍ => E₄ τ) atImInfty (𝓝 1) := tendsto_E_atImInfty
  have hP := tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  have hjq : Filter.Tendsto (fun τ : ℍ => j τ * q τ) atImInfty (𝓝 1) := by
    simpa only [jq_eq_inv, one_pow, inv_one, mul_one] using (hE.pow 3).mul hP
  have hq : Filter.Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  refine Filter.tendsto_atTop.2 fun b => ?_
  have hlarge := hjq.norm.eventually_const_lt (by norm_num : (1/2 : ℝ) < ‖(1 : ℂ)‖)
  have hb : 0 < 1 / (2*(|b|+1)) := by positivity
  have hsmall := hq.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < 1 / (2*(|b|+1)) by simpa using hb)
  filter_upwards [hlarge, hsmall] with τ h₁ h₂
  simp only [norm_mul] at h₁ h₂
  have hpos : 0 < 2*(|b|+1) := by positivity
  have hmul := (lt_div_iff₀ hpos).mp h₂
  by_contra! h
  have h₃ := mul_le_mul_of_nonneg_right (h.le.trans (le_abs_self b)) (norm_nonneg (q τ))
  nlinarith [norm_nonneg (q τ)]
theorem j_two_values : ∃ τ₁ τ₂ : ℍ, j τ₁ ≠ j τ₂ := by
  let τ₀ : ℍ := UpperHalfPlane.mk Complex.I (by simp)
  obtain ⟨τ, hτ⟩ := (tendsto_norm_j.eventually_gt_atTop ‖j τ₀‖).exists
  exact ⟨τ₀, τ, fun h => hτ.ne (congrArg norm h)⟩
/-- `Set.range j = (j ∘ ofComplex) '' {z : ℂ | 0 < z.im}`, the `ℂ`-picture of the image. -/
theorem range_j_eq_image :
    (j ∘ ofComplex) '' upperHalfPlaneSet = Set.range (j : ℍ → ℂ) := by
  ext c
  constructor
  · rintro ⟨z, _, rfl⟩
    exact ⟨ofComplex z, rfl⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨↑τ, τ.2, by rw [Function.comp_apply, ofComplex_apply]⟩
/-- **The image of `j` is open** (open mapping theorem for the nonconstant holomorphic `j`). -/
theorem isOpen_range_j : IsOpen (Set.range (j : ℍ → ℂ)) := by
  have hdiff : DifferentiableOn ℂ (j ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_j
  have hana : AnalyticOnNhd ℂ (j ∘ ofComplex) upperHalfPlaneSet :=
    hdiff.analyticOnNhd isOpen_upperHalfPlaneSet
  have hpre : IsPreconnected upperHalfPlaneSet :=
    (convex_halfSpace_im_gt 0).isPreconnected
  rcases AnalyticOnNhd.is_constant_or_isOpen hana hpre with hconst | hopenmap
  · exfalso
    obtain ⟨w, hw⟩ := hconst
    obtain ⟨τ₁, τ₂, hne⟩ := j_two_values
    apply hne
    have h1 := hw (τ₁ : ℂ) τ₁.2
    have h2 := hw (τ₂ : ℂ) τ₂.2
    rw [Function.comp_apply, ofComplex_apply] at h1 h2
    rw [h1, h2]
  · have ho := hopenmap upperHalfPlaneSet subset_rfl isOpen_upperHalfPlaneSet
    rwa [range_j_eq_image] at ho
/-- **The image of `j` is closed**: a limit `w` of `j`-values is a `j`-value. Move the
approximating points into `𝒟`, bound their imaginary parts (above by the cusp estimate, below
by `𝒟`), extract a convergent subsequence in a compact truncation of `𝒟`, and use continuity. -/
theorem isClosed_range_j : IsClosed (Set.range (j : ℍ → ℂ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro y w hy hlim
  have hpick : ∀ n, ∃ τ : ℍ, τ ∈ ModularGroup.fd ∧ j τ = y n := by
    intro n
    obtain ⟨σ, hσ⟩ := hy n
    obtain ⟨γ, hγfd, hγj⟩ := exists_smul_mem_fd_j σ
    exact ⟨γ • σ, hγfd, by rw [hγj, hσ]⟩
  choose τ hτfd hτj using hpick
  have hnormlim : Filter.Tendsto (fun n => ‖y n‖) Filter.atTop (𝓝 ‖w‖) := hlim.norm
  obtain ⟨C, hC⟩ := hnormlim.bddAbove_range
  have hnorm_le : ∀ n, ‖y n‖ ≤ C := fun n => hC ⟨n, rfl⟩
  obtain ⟨M, hM⟩ := (atImInfty_mem _).mp (tendsto_norm_j.eventually_gt_atTop C)
  have him_le (n : ℕ) : (τ n).im ≤ M := by
    by_contra! hn
    have hlt : C < ‖j (τ n)‖ := hM (τ n) hn.le
    rw [hτj] at hlt
    exact (hnorm_le n).not_gt hlt
  have him_ge : ∀ n, (3 : ℝ) / 4 ≤ (τ n).im := by
    intro n
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd (hτfd n)
    nlinarith only [h3, (τ n).im_pos]
  set Kc : Set ℂ :=
    {z | 1 ≤ Complex.normSq z ∧ |z.re| ≤ 1 / 2 ∧ (3 : ℝ) / 4 ≤ z.im ∧ z.im ≤ M} with hKc
  have hKc_closed : IsClosed Kc := by
    change IsClosed ( {z : ℂ | 1 ≤ Complex.normSq z} ∩
      ({z : ℂ | |z.re| ≤ 1 / 2} ∩ ({z : ℂ | 3 / 4 ≤ z.im} ∩ {z : ℂ | z.im ≤ M})))
    apply IsClosed.inter
    · exact isClosed_le continuous_const Complex.continuous_normSq
    apply IsClosed.inter
    · exact isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const
    apply IsClosed.inter
    · exact isClosed_le continuous_const Complex.continuous_im
    · exact isClosed_le Complex.continuous_im continuous_const
  have hKc_bdd : Bornology.IsBounded Kc := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 / 2 + |M|, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |z.re| ≤ 1 / 2 := hz.2.1
    have him1 : (3 : ℝ) / 4 ≤ z.im := hz.2.2.1
    have him2 : z.im ≤ M := hz.2.2.2
    have habs : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    have himabs : |z.im| ≤ |M| := by
      rw [abs_of_nonneg (le_trans (by norm_num) him1)]
      exact him2.trans (le_abs_self M)
    exact habs.trans (add_le_add hre himabs)
  have hKc_compact : IsCompact Kc :=
    Metric.isCompact_of_isClosed_isBounded hKc_closed hKc_bdd
  have hmem : ∀ n, (τ n : ℂ) ∈ Kc := by
    intro n
    refine ⟨(hτfd n).1, ?_, ?_, ?_⟩
    · rw [UpperHalfPlane.coe_re]; exact (hτfd n).2
    · rw [UpperHalfPlane.coe_im]; exact him_ge n
    · rw [UpperHalfPlane.coe_im]; exact him_le n
  obtain ⟨a, haKc, φ, hφmono, hφlim⟩ := hKc_compact.tendsto_subseq hmem
  have haim : (0 : ℝ) < a.im := lt_of_lt_of_le (by norm_num) haKc.2.2.1
  set τstar : ℍ := UpperHalfPlane.mk a haim with hτstar
  have hcoe : (τstar : ℂ) = a := rfl
  have htend : Filter.Tendsto (fun k => τ (φ k)) Filter.atTop (𝓝 τstar) := by
    rw [UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff]
    simpa [Function.comp_def, hcoe] using hφlim
  have hjcont : Continuous (j : ℍ → ℂ) := mdifferentiable_j.continuous
  have htendj : Filter.Tendsto (fun k => j (τ (φ k))) Filter.atTop (𝓝 (j τstar)) :=
    (hjcont.tendsto τstar).comp htend
  have htendw : Filter.Tendsto (fun k => j (τ (φ k))) Filter.atTop (𝓝 w) := by
    have heqfun : (fun k => j (τ (φ k))) = fun k => y (φ k) := by
      funext k; exact hτj (φ k)
    rw [heqfun]
    exact hlim.comp hφmono.tendsto_atTop
  have hjw : j τstar = w := tendsto_nhds_unique htendj htendw
  exact ⟨τstar, hjw⟩
/-- **Surjectivity of the modular `j`-function** (§4.3, unconditional): every complex number is
a `j`-value. The image `Set.range j` is nonempty, open (`isOpen_range_j`) and closed
(`isClosed_range_j`) in the preconnected space `ℂ`, hence all of `ℂ`. -/
theorem j_surjective : Function.Surjective (j : ℍ → ℂ) := by
  intro w
  have hcl : IsClopen (Set.range (j : ℍ → ℂ)) := ⟨isClosed_range_j, isOpen_range_j⟩
  have hne : (Set.range (j : ℍ → ℂ)).Nonempty :=
    ⟨j (UpperHalfPlane.mk ⟨0, 1⟩ (by norm_num)), Set.mem_range_self _⟩
  have hall : Set.range (j : ℍ → ℂ) = Set.univ := hcl.eq_univ hne
  have hw : w ∈ Set.range (j : ℍ → ℂ) := hall ▸ Set.mem_univ w
  exact hw
end Submission.Lib.PrimeModularPolynomial
