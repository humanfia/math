import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.RayLanding

/-!
# Uniform local connectivity of the Julia set from a chart

Under the hypotheses of `uniform_ray_landing`, plus surjectivity of the chart onto the
complement of `K` and a lower bound on `infDist (Ψ ζ) K` away from the unit circle, the
radial limits `γ t = lim_{s ↓ 1} Ψ (s e^{it})` exist uniformly, `γ` is continuous, and
`frontier K = γ '' [-π, π]`. A continuous image of a compact interval is preconnected and
uniformly locally connected (`ulc_image_Icc`), which gives `julia_ulc_of_chart`.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.parabolic_basin_jordan_boundary

/-- Local uniform local connectivity of a continuous image of a compact interval. -/
lemma ulc_image_Icc_local {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    {g : ℂ} {η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0:ℝ), ρ ≤ η ∧ ∃ Λ ⊆ γ '' Icc a b, IsCompact Λ ∧ IsPreconnected Λ ∧
      γ '' Icc a b ∩ ball g ρ ⊆ Λ ∧ Λ ⊆ closedBall g η := by
  obtain ⟨κ, hκ, hκγ⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ) η hη
  set Θ : Set ℝ := Icc a b ∩ γ ⁻¹' {g} with hΘ
  have hΘc : IsCompact Θ := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  set S : Set (ℝ × ℝ) := (Θ ×ˢ Icc a b) ∩ {p | |p.2 - p.1| ≤ κ} with hS
  have hSc : IsCompact S := (hΘc.prod isCompact_Icc).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  set Y : Set ℝ := Icc a b \ thickening κ Θ with hY
  have hYc : IsCompact Y := isCompact_Icc.diff isOpen_thickening
  have hγY : IsCompact (γ '' Y) := hYc.image_of_continuousOn (hγ.mono sdiff_subset)
  have hgY : g ∉ γ '' Y := by
    rintro ⟨t, ⟨htI, htT⟩, hγt⟩
    exact htT (self_subset_thickening hκ Θ ⟨htI, hγt⟩)
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.mp hγY.isClosed.isOpen_compl g hgY
  refine ⟨min ρ₀ η, lt_min hρ₀ hη, min_le_right _ _, (fun p : ℝ × ℝ => γ p.2) '' S,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.2, hp.1.2, rfl⟩
  · exact hSc.image_of_continuousOn
      (hγ.comp continuous_snd.continuousOn (fun p hp => hp.1.2))
  · apply isPreconnected_of_forall g
    rintro _ ⟨⟨θ, t⟩, ⟨⟨hθ, ht⟩, htθ⟩, rfl⟩
    have hθg : γ θ = g := hθ.2
    have hsub : uIcc θ t ⊆ Icc a b := uIcc_subset_Icc hθ.1 ht
    refine ⟨γ '' uIcc θ t, ?_, ⟨θ, left_mem_uIcc, hθg⟩, ⟨t, right_mem_uIcc, rfl⟩, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨(θ, s), ⟨⟨hθ, hsub hs⟩, ?_⟩, rfl⟩
      exact (abs_sub_left_of_mem_uIcc hs).trans htθ
    · exact isPreconnected_uIcc.image _ (hγ.mono hsub)
  · rintro x ⟨⟨t, htI, rfl⟩, hxball⟩
    have htY : t ∉ Y := fun htY =>
      hball (ball_subset_ball (min_le_left _ _) hxball) ⟨t, htY, rfl⟩
    have htT : t ∈ thickening κ Θ := by
      by_contra h; exact htY ⟨htI, h⟩
    obtain ⟨θ, hθ, hdist⟩ := mem_thickening_iff.mp htT
    exact ⟨(θ, t), ⟨⟨hθ, htI⟩, by simpa [Real.dist_eq] using hdist.le⟩, rfl⟩
  · rintro _ ⟨⟨θ, t⟩, ⟨⟨hθ, ht⟩, htθ⟩, rfl⟩
    have hθg : γ θ = g := hθ.2
    rw [mem_closedBall]
    have := hκγ t ht θ hθ.1 (by rw [Real.dist_eq]; exact htθ)
    rwa [hθg] at this

/-- A continuous image of a compact interval is uniformly locally connected. -/
theorem ulc_image_Icc {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) :
    ∀ η > (0:ℝ), ∃ ρ > (0:ℝ), ∀ g ∈ γ '' Icc a b, ∃ Λ ⊆ γ '' Icc a b,
      IsCompact Λ ∧ IsPreconnected Λ ∧ γ '' Icc a b ∩ closedBall g ρ ⊆ Λ ∧
      Λ ⊆ closedBall g η := by
  intro η hη
  have hloc : ∀ g : ℂ, ∃ ρ > (0:ℝ), ρ ≤ η / 2 ∧ ∃ Λ ⊆ γ '' Icc a b, IsCompact Λ ∧
      IsPreconnected Λ ∧ γ '' Icc a b ∩ ball g ρ ⊆ Λ ∧ Λ ⊆ closedBall g (η / 2) :=
    fun g => ulc_image_Icc_local hγ (by positivity)
  choose ρf hρf hρη Λf hΛJ hΛc hΛp hΛin hΛball using hloc
  have hJc : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hγ
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hJc
    (c := fun i : ℂ => ball i (ρf i)) (fun i => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (hρf x)⟩)
  refine ⟨δ / 2, by positivity, fun x hx => ?_⟩
  obtain ⟨i, hsub⟩ := hleb x hx
  refine ⟨Λf i, hΛJ i, hΛc i, hΛp i, ?_, ?_⟩
  · rintro y ⟨hyJ, hyb⟩
    exact hΛin i ⟨hyJ, hsub (closedBall_subset_ball (by linarith) hyb)⟩
  · have hxi : dist x i < ρf i := mem_ball.mp (hsub (mem_ball_self hδ))
    intro y hy
    have := mem_closedBall.mp (hΛball i hy)
    rw [mem_closedBall]
    calc dist y x ≤ dist y i + dist i x := dist_triangle _ _ _
      _ ≤ η / 2 + η / 2 := by rw [dist_comm i x]; linarith [hρη i]
      _ = η := by ring

lemma ulc_norm_ofReal_mul_unit {ξ : ℂ} (hξ : ‖ξ‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖(s : ℂ) * ξ‖ = s := by
  rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]

/-- The frontier of the filled Julia set is a continuous image of `[-π, π]`, the
parametrisation being the boundary values of the chart along radial rays. -/
lemma julia_eq_image_of_landing {c : ℂ} {Ψ : ℂ → ℂ}
    (hΨc : ContinuousOn Ψ {ζ : ℂ | 1 < ‖ζ‖})
    (hΨK : Set.MapsTo Ψ {ζ : ℂ | 1 < ‖ζ‖} (filledJulia c)ᶜ)
    (hΨnear : ∀ ε > (0:ℝ), ∃ τ > (0:ℝ), ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ →
        Metric.infDist (Ψ ζ) (filledJulia c) < ε)
    (hΨsurj : Set.SurjOn Ψ {ζ : ℂ | 1 < ‖ζ‖} (filledJulia c)ᶜ)
    (hΨfar : ∀ τ > (0:ℝ), ∃ ε > (0:ℝ), ∀ ζ : ℂ, 1 + τ ≤ ‖ζ‖ →
        ε ≤ Metric.infDist (Ψ ζ) (filledJulia c))
    (hland : ∀ ε > (0:ℝ), ∃ τ > (0:ℝ), ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ s ∈ Set.Ioo (1:ℝ) (1 + τ),
      ∀ s' ∈ Set.Ioo (1:ℝ) (1 + τ), dist (Ψ ((s:ℂ) * ξ)) (Ψ ((s':ℂ) * ξ)) < ε) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ frontier (filledJulia c) = γ '' Icc (-Real.pi) Real.pi := by
  have he : ∀ t : ℝ, ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hsn : ∀ n : ℕ, 1 < 1 + 1 / ((n:ℝ) + 1) := fun n => by
    have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    linarith
  have hev : ∀ τ > (0:ℝ), ∀ᶠ n : ℕ in atTop, (1 + 1 / ((n:ℝ) + 1)) ∈ Ioo (1:ℝ) (1 + τ) := by
    intro τ hτ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / τ)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine ⟨hsn n, ?_⟩
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1 / ((n:ℝ) + 1) < τ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hτ] at hN
      nlinarith
    linarith
  set F : ℕ → ℝ → ℂ := fun n t =>
    Ψ (((1 + 1 / ((n:ℝ) + 1) : ℝ) : ℂ) * Complex.exp (t * Complex.I)) with hF
  have hFc : ∀ n, Continuous (F n) := by
    intro n
    apply hΨc.comp_continuous (by fun_prop)
    intro t
    show 1 < ‖(((1 + 1 / ((n:ℝ) + 1) : ℝ) : ℂ) * Complex.exp (t * Complex.I))‖
    rw [ulc_norm_ofReal_mul_unit (he t) (by linarith [hsn n])]
    exact hsn n
  have hUC : UniformCauchySeqOn F atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨τ, hτ, hτl⟩ := hland ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev τ hτ)
    exact ⟨N, fun m hm n hn t _ => hτl _ (he t) _ (hN m hm) _ (hN n hn)⟩
  set γ : ℝ → ℂ := fun t => limUnder atTop (fun n => F n t) with hγdef
  have hlim : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (γ t)) := fun t =>
    (hUC.cauchySeq (mem_univ t)).tendsto_limUnder
  have hTU : TendstoUniformly F γ atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact hUC.tendstoUniformlyOn_of_tendsto (fun t _ => hlim t)
  have hγc : Continuous γ := hTU.continuous (Frequently.of_forall hFc)
  have hE : ∀ ε > (0:ℝ), ∃ τ > (0:ℝ), ∀ t : ℝ, ∀ s ∈ Ioo (1:ℝ) (1 + τ),
      dist (Ψ ((s:ℂ) * Complex.exp (t * Complex.I))) (γ t) ≤ ε := by
    intro ε hε
    obtain ⟨τ, hτ, hτl⟩ := hland ε hε
    refine ⟨τ, hτ, fun t s hs => ?_⟩
    apply le_of_tendsto (tendsto_const_nhds.dist (hlim t))
    filter_upwards [hev τ hτ] with n hn
    exact (hτl _ (he t) s hs _ hn).le
  refine ⟨γ, hγc, ?_⟩
  have hKc : IsClosed (filledJulia c) := (isCompact_filledJulia c).isClosed
  apply Subset.antisymm
  · intro x hx
    have hcl : IsClosed (γ '' Icc (-Real.pi) Real.pi) := (isCompact_Icc.image hγc).isClosed
    rw [← hcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨τ, hτ, hτE⟩ := hE (ε / 2) (by positivity)
    obtain ⟨ε', hε', hfar⟩ := hΨfar τ hτ
    have hx' := hx
    rw [frontier_eq_closure_inter_closure, hKc.closure_eq] at hx'
    obtain ⟨hxK, hxcl⟩ := hx'
    obtain ⟨w, hwK, hwx⟩ :=
      Metric.mem_closure_iff.mp hxcl (min (ε / 2) ε') (lt_min (by positivity) hε')
    obtain ⟨ζ, hζ, rfl⟩ := hΨsurj hwK
    have hζτ : ‖ζ‖ < 1 + τ := by
      by_contra hcon
      have h1 := hfar ζ (not_lt.mp hcon)
      have h2 : Metric.infDist (Ψ ζ) (filledJulia c) ≤ dist (Ψ ζ) x :=
        Metric.infDist_le_dist_of_mem hxK
      rw [dist_comm] at hwx
      linarith [min_le_right (ε / 2) ε']
    refine ⟨γ (Complex.arg ζ), ⟨Complex.arg ζ,
      ⟨(Complex.neg_pi_lt_arg ζ).le, Complex.arg_le_pi ζ⟩, rfl⟩, ?_⟩
    have h3 := hτE (Complex.arg ζ) ‖ζ‖ ⟨hζ, hζτ⟩
    rw [Complex.norm_mul_exp_arg_mul_I ζ] at h3
    calc dist x (γ (Complex.arg ζ)) ≤ dist x (Ψ ζ) + dist (Ψ ζ) (γ (Complex.arg ζ)) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by linarith [min_le_left (ε / 2) ε']
      _ = ε := by ring
  · rintro _ ⟨t, -, rfl⟩
    rw [frontier_eq_closure_inter_closure, hKc.closure_eq]
    refine ⟨?_, ?_⟩
    · rw [← hKc.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨τ, hτ, hτn⟩ := hΨnear (ε / 2) (by positivity)
      obtain ⟨τ', hτ', hτ'E⟩ := hE (ε / 2) (by positivity)
      have hmin : 0 < min τ τ' := lt_min hτ hτ'
      have hs1 : (1:ℝ) < 1 + min τ τ' / 2 := by linarith
      have hnorm : ‖((1 + min τ τ' / 2 : ℝ) : ℂ) * Complex.exp (t * Complex.I)‖ =
          1 + min τ τ' / 2 := ulc_norm_ofReal_mul_unit (he t) (by linarith)
      have h1 := hτn _ (by rw [hnorm]; exact hs1)
        (by rw [hnorm]; linarith [min_le_left τ τ'])
      obtain ⟨y, hyK, hy⟩ := (Metric.infDist_lt_iff (landing_filledJulia_nonempty c)).mp h1
      refine ⟨y, hyK, ?_⟩
      have h2 := hτ'E t (1 + min τ τ' / 2) ⟨hs1, by linarith [min_le_right τ τ']⟩
      rw [dist_comm] at h2
      calc dist (γ t) y ≤ dist (γ t) (Ψ (((1 + min τ τ' / 2 : ℝ) : ℂ) *
            Complex.exp (t * Complex.I))) + dist (Ψ (((1 + min τ τ' / 2 : ℝ) : ℂ) *
            Complex.exp (t * Complex.I))) y := dist_triangle _ _ _
        _ < ε := by linarith
    · refine mem_closure_of_tendsto (hlim t) (Eventually.of_forall fun n => hΨK ?_)
      show 1 < ‖(((1 + 1 / ((n:ℝ) + 1) : ℝ) : ℂ) * Complex.exp (t * Complex.I))‖
      rw [ulc_norm_ofReal_mul_unit (he t) (by linarith [hsn n])]
      exact hsn n

theorem julia_ulc_of_chart {c z : ℂ} {Ψ : ℂ → ℂ}
    (hΨc : ContinuousOn Ψ {ζ : ℂ | 1 < ‖ζ‖})
    (hΨK : Set.MapsTo Ψ {ζ : ℂ | 1 < ‖ζ‖} (filledJulia c)ᶜ)
    (hΨf : ∀ ζ : ℂ, 1 < ‖ζ‖ → Tantibar c (Ψ ζ) = Ψ ((starRingEnd ℂ ζ) ^ 2))
    (hΨnear : ∀ ε > (0:ℝ), ∃ τ > (0:ℝ), ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ →
        Metric.infDist (Ψ ζ) (filledJulia c) < ε)
    (hΨsurj : Set.SurjOn Ψ {ζ : ℂ | 1 < ‖ζ‖} (filledJulia c)ᶜ)
    (hΨfar : ∀ τ > (0:ℝ), ∃ ε > (0:ℝ), ∀ ζ : ℂ, 1 + τ ≤ ‖ζ‖ →
        ε ≤ Metric.infDist (Ψ ζ) (filledJulia c))
    (hpar : ∃ r > (0:ℝ), ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M, ∀ j < 5, ∀ C : Set ℂ, IsPreconnected C →
        Set.MapsTo ((Tantibar c)^[10 * m]) C (Metric.ball ((Tantibar c)^[j] z) r \ filledJulia c) →
        ∀ x ∈ C, ∀ y ∈ C, dist x y < ε)
    (hoff : ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M,
        ∀ w ∈ frontier (filledJulia c), (∀ j < 5, η ≤ dist w ((Tantibar c)^[j] z)) →
        ∀ C : Set ℂ, IsPreconnected C → Set.MapsTo ((Tantibar c)^[2 * m]) C (Metric.closedBall w δ) →
        ∀ x ∈ C, ∀ y ∈ C, dist x y < ε) :
    IsPreconnected (frontier (filledJulia c)) ∧
    ∀ η > (0:ℝ), ∃ ρ > (0:ℝ), ∀ g ∈ frontier (filledJulia c), ∃ Λ ⊆ frontier (filledJulia c),
      IsCompact Λ ∧ IsPreconnected Λ ∧ frontier (filledJulia c) ∩ Metric.closedBall g ρ ⊆ Λ ∧
      Λ ⊆ Metric.closedBall g η := by
  obtain ⟨γ, hγc, hJ⟩ := julia_eq_image_of_landing hΨc hΨK hΨnear hΨsurj hΨfar
    (uniform_ray_landing hΨc hΨK hΨf hΨnear hpar hoff)
  rw [hJ]
  exact ⟨isPreconnected_Icc.image _ hγc.continuousOn, ulc_image_Icc hγc.continuousOn⟩

end Submission.Obl.parabolic_basin_jordan_boundary
