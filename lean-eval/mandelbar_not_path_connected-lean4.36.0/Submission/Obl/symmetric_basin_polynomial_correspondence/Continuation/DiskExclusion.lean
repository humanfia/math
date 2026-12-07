import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.DiskEmbedding

-- v4.36 port: noncomputable section
noncomputable section


/-!
# No parabolic self-map on a hyperbolic simply connected surface

Let `X` be a connected, simply connected Riemann surface carrying a bounded nonconstant
holomorphic function, `H : X → X` holomorphic with `H p = p`, and `P : X → ℂ` holomorphic,
unramified at `p`, with `P ∘ H = F ∘ P` for a germ `F` with `F' = 1`, `F'' ≠ 0` at `P p`.
This is impossible: with the injective conjugate `φ` of the Green function with pole `p`
(`DiskEmbedding.lean`), minimality gives `‖φ ∘ H‖ ≤ ‖φ‖`; the semiconjugacy gives `H'(p) = 1`;
so `u = (φ ∘ H) / φ` has `‖u‖ ≤ 1` and `u(p) = 1`, hence `u ≡ 1` near `p` (maximum modulus),
`φ ∘ H = φ` (identity theorem), `H = id`, and `F = id` near `P p`.

This replaces the disk covering in the classification: no Riemann mapping theorem is needed.
-/

open Set Filter Topology Metric Rado

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A holomorphic self-map of a Riemann surface, read in the preferred charts. -/
def IsHolomorphicMap (H : X → X) : Prop :=
  ∀ x, ContinuousAt H x ∧
    AnalyticAt ℂ (chartAt ℂ (H x) ∘ H ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

theorem IsHolomorphicMap.eventually_mem_source {H : X → X} (hH : IsHolomorphicMap H) (x : X) :
    ∀ᶠ z in 𝓝 (chartAt ℂ x x), H ((chartAt ℂ x).symm z) ∈ (chartAt ℂ (H x)).source := by
  have hx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have htend : ContinuousAt (H ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    ContinuousAt.comp_of_eq (hH x).1 ((chartAt ℂ x).continuousAt_symm
      ((chartAt ℂ x).map_source hx)) ((chartAt ℂ x).left_inv hx)
  have : (H ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = H x := by
    simp [(chartAt ℂ x).left_inv hx]
  rw [ContinuousAt, this] at htend
  exact htend.eventually ((chartAt ℂ (H x)).open_source.mem_nhds (mem_chart_source ℂ (H x)))

theorem IsHolomorphicMap.comp_holomorphicOn {H : X → X} (hH : IsHolomorphicMap H) {g : X → ℂ}
    (hg : HolomorphicOn g univ) : HolomorphicOn (g ∘ H) univ := by
  intro x _
  have hx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hg' : AnalyticAt ℂ (g ∘ (chartAt ℂ (H x)).symm) (chartAt ℂ (H x) (H x)) := hg (H x) trivial
  have hpt : (chartAt ℂ (H x) ∘ H ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
      chartAt ℂ (H x) (H x) := by
    simp [(chartAt ℂ x).left_inv hx]
  have hcomp : AnalyticAt ℂ ((g ∘ (chartAt ℂ (H x)).symm) ∘
      (chartAt ℂ (H x) ∘ H ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) :=
    AnalyticAt.comp (by rw [hpt]; exact hg') (hH x).2
  refine hcomp.congr ?_
  filter_upwards [hH.eventually_mem_source x] with z hz
  simp only [Function.comp_apply, (chartAt ℂ (H x)).left_inv hz]

variable [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [T2Space X] [ConnectedSpace X]

/-- **Equality in a Schwarz-type inequality.** If `‖Ψ‖ ≤ ‖Φ‖` near `c`, both vanish at `c`, and
`Ψ'(c) = Φ'(c) ≠ 0`, then `Ψ = Φ` near `c`. -/
theorem eventuallyEq_of_norm_le_of_deriv_eq {Φ Ψ : ℂ → ℂ} {c : ℂ} (hΦ : AnalyticAt ℂ Φ c)
    (hΨ : AnalyticAt ℂ Ψ c) (hΦc : Φ c = 0) (hΨc : Ψ c = 0) (hd : deriv Φ c ≠ 0)
    (hdd : deriv Ψ c = deriv Φ c) (hle : ∀ᶠ z in 𝓝 c, ‖Ψ z‖ ≤ ‖Φ z‖) : Ψ =ᶠ[𝓝 c] Φ := by
  obtain ⟨r, hr, hΦr⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ Φ) c hΦ
  obtain ⟨r', hr', hΨr⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ Ψ) c hΨ
  set ρ := min r r' with hρ
  have hρ0 : 0 < ρ := lt_min hr hr'
  have hΦd : DifferentiableOn ℂ Φ (ball c ρ) := fun z hz ↦
    (hΦr (ball_subset_ball (min_le_left _ _) hz)).differentiableAt.differentiableWithinAt
  have hΨd : DifferentiableOn ℂ Ψ (ball c ρ) := fun z hz ↦
    (hΨr (ball_subset_ball (min_le_right _ _) hz)).differentiableAt.differentiableWithinAt
  have hB : ball c ρ ∈ 𝓝 c := ball_mem_nhds c hρ0
  have hsΦ : DifferentiableOn ℂ (dslope Φ c) (ball c ρ) := (Complex.differentiableOn_dslope hB).mpr hΦd
  have hsΨ : DifferentiableOn ℂ (dslope Ψ c) (ball c ρ) := (Complex.differentiableOn_dslope hB).mpr hΨd
  have hsΦc : dslope Φ c c ≠ 0 := by rw [dslope_same]; exact hd
  have hsΦne : ∀ᶠ z in 𝓝 c, dslope Φ c z ≠ 0 :=
    ((hsΦ.differentiableAt hB).continuousAt).eventually_ne hsΦc
  set u : ℂ → ℂ := fun z ↦ dslope Ψ c z / dslope Φ c z with hu
  have huc : u c = 1 := by
    simp only [hu, dslope_same, hdd]; exact div_self hd
  have hud : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ u z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ0), hsΦne.eventually_nhds] with z hz hz'
    exact ((hsΨ.differentiableAt (isOpen_ball.mem_nhds hz)).div
      (hsΦ.differentiableAt (isOpen_ball.mem_nhds hz)) hz'.self_of_nhds)
  -- for `z ≠ c`, `u z = Ψ z / Φ z`
  have hslope : ∀ z, z ≠ c → u z = Ψ z / Φ z := by
    intro z hz
    have hzc : z - c ≠ 0 := sub_ne_zero.mpr hz
    simp only [hu, dslope_of_ne _ hz, slope_def_module, hΦc, hΨc, sub_zero, smul_eq_mul]
    field_simp
  have hmax : IsLocalMax (norm ∘ u) c := by
    filter_upwards [hle, hsΦne] with z hz1 hz2
    simp only [Function.comp_apply, huc, norm_one]
    by_cases hzc : z = c
    · rw [hzc, huc, norm_one]
    · rw [hslope z hzc, norm_div]
      have hΦz : Φ z ≠ 0 := by
        intro h0
        apply hz2
        simp only [dslope_of_ne _ hzc, slope_def_module, h0, hΦc, sub_self, smul_zero]
      exact div_le_one_of_le₀ hz1 (norm_nonneg _)
  have hconst := Complex.eventually_eq_of_isLocalMax_norm hud hmax
  filter_upwards [hconst, hsΦne] with z hz hz2
  by_cases hzc : z = c
  · rw [hzc, hΦc, hΨc]
  · rw [huc, hslope z hzc] at hz
    have hΦz : Φ z ≠ 0 := by
      intro h0
      apply hz2
      simp only [dslope_of_ne _ hzc, slope_def_module, h0, hΦc, sub_self, smul_zero]
    exact (div_eq_one_iff_eq hΦz).mp hz

/-- **No parabolic self-map on a hyperbolic simply connected surface.** -/
theorem no_bounded_holomorphic_parabolic_model [SimplyConnectedSpace X] {f : X → ℂ}
    (hf : HolomorphicOn f univ) (hfb : ∃ B, ∀ x, ‖f x‖ ≤ B) (hfc : ∃ x y, f x ≠ f y)
    {H : X → X} (hH : IsHolomorphicMap H) {p : X} (hfix : H p = p)
    {P : X → ℂ} (hP : HolomorphicOn P univ)
    (hpn : deriv (P ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0)
    {F : ℂ → ℂ} (hF : AnalyticAt ℂ F (P p)) (hFd : deriv F (P p) = 1)
    (hFdd : deriv (deriv F) (P p) ≠ 0) (hsemi : ∀ t, P (H t) = F (P t)) : False := by
  -- the normalized bounded function and the Green conjugate with pole `p`
  obtain ⟨B, hB⟩ := hfb
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p)
  have hB1 : (0 : ℝ) < B + 1 := by linarith
  have hd : DiskData (fun x ↦ ((B + 1 : ℝ) : ℂ)⁻¹ * f x) := by
    refine ⟨holomorphicOn_const_mul _ hf, fun x ↦ ?_, ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB1,
        inv_mul_lt_iff₀ hB1]
      linarith [hB x]
    · obtain ⟨x, y, hxy⟩ := hfc
      refine ⟨x, y, fun h ↦ hxy ?_⟩
      have hne : ((B + 1 : ℝ) : ℂ)⁻¹ ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr hB1.ne')
      exact mul_left_cancel₀ hne h
  obtain ⟨φ, h1, h2, h3⟩ := hd.exists_conjugate p
  have hφ : IsGreenConjugate p φ := ⟨h1, h2, h3⟩
  have hinj : Function.Injective φ := hφ.injective hd
  -- `ψ = φ ∘ H` is dominated by `φ`
  have hψ : HolomorphicOn (φ ∘ H) univ := hH.comp_holomorphicOn hφ.holo
  have hψle : ∀ x, ‖φ (H x)‖ ≤ ‖φ x‖ := by
    intro x
    by_cases hxp : x = p
    · rw [hxp, hfix]
    by_cases h0 : φ (H x) = 0
    · rw [h0, norm_zero]; exact norm_nonneg _
    have := green_le_neg_log_norm hψ (fun y ↦ hφ.norm_le_one hd (H y))
      (by simp [Function.comp_apply, hfix, hφ.zero]) hxp h0
    rw [hφ.norm_eq x hxp]
    calc ‖φ (H x)‖ = Real.exp (Real.log ‖φ (H x)‖) :=
          (Real.exp_log (norm_pos_iff.mpr h0)).symm
      _ ≤ Real.exp (-green p x) := Real.exp_le_exp.mpr (by
          simp only [Function.comp_apply] at this; linarith)
  -- read everything in the chart at `p`
  have hpζ : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  set c := chartAt ℂ p p with hc
  set Φ : ℂ → ℂ := φ ∘ (chartAt ℂ p).symm with hΦ
  set Ψ : ℂ → ℂ := (φ ∘ H) ∘ (chartAt ℂ p).symm with hΨ
  set h : ℂ → ℂ := chartAt ℂ p ∘ H ∘ (chartAt ℂ p).symm with hh
  set Q : ℂ → ℂ := P ∘ (chartAt ℂ p).symm with hQ
  have hΦa : AnalyticAt ℂ Φ c := hφ.holo p trivial
  have hΨa : AnalyticAt ℂ Ψ c := hψ p trivial
  have hQa : AnalyticAt ℂ Q c := hP p trivial
  have hha : AnalyticAt ℂ h c := by
    have := (hH p).2
    rwa [hfix] at this
  have hsrc : ∀ᶠ z in 𝓝 c, H ((chartAt ℂ p).symm z) ∈ (chartAt ℂ p).source := by
    have := hH.eventually_mem_source p
    rwa [hfix] at this
  have hhc : h c = c := by simp [hh, hc, (chartAt ℂ p).left_inv hpζ, hfix]
  have hQc : Q c = P p := by simp [hQ, hc, (chartAt ℂ p).left_inv hpζ]
  -- `H'(p) = 1` in the chart
  have hsemi' : Q ∘ h =ᶠ[𝓝 c] F ∘ Q := by
    filter_upwards [hsrc] with z hz
    simp only [hQ, hh, Function.comp_apply, (chartAt ℂ p).left_inv hz, hsemi]
  have hderiv1 : deriv (Q ∘ h) c = deriv Q c * deriv h c := by
    rw [deriv_comp_of_eq c hQa.differentiableAt hha.differentiableAt hhc, hhc]
  have hderiv2 : deriv (F ∘ Q) c = deriv Q c := by
    rw [deriv_comp_of_eq c hF.differentiableAt hQa.differentiableAt hQc, hQc, hFd, one_mul]
  have hh1 : deriv h c = 1 := by
    have := hsemi'.deriv_eq
    rw [hderiv1, hderiv2] at this
    have hQd : deriv Q c ≠ 0 := hpn
    field_simp at this
    exact this
  -- `Ψ = Φ ∘ h` near `c`, hence `Ψ'(c) = Φ'(c)`
  have hΨh : Ψ =ᶠ[𝓝 c] Φ ∘ h := by
    filter_upwards [hsrc] with z hz
    simp only [hΨ, hΦ, hh, Function.comp_apply, (chartAt ℂ p).left_inv hz]
  have hΨd : deriv Ψ c = deriv Φ c := by
    rw [hΨh.deriv_eq, deriv_comp_of_eq c hΦa.differentiableAt hha.differentiableAt hhc, hhc, hh1,
      mul_one]
  have hΦc : Φ c = 0 := by simp [hΦ, hc, (chartAt ℂ p).left_inv hpζ, hφ.zero]
  have hΨc : Ψ c = 0 := by simp [hΨ, hc, (chartAt ℂ p).left_inv hpζ, hfix, hφ.zero]
  have hΦd : deriv Φ c ≠ 0 := hφ.deriv_ne_zero hd
  have hle : ∀ᶠ z in 𝓝 c, ‖Ψ z‖ ≤ ‖Φ z‖ := Filter.Eventually.of_forall fun z ↦ hψle _
  have heq := eventuallyEq_of_norm_le_of_deriv_eq hΦa hΨa hΦc hΨc hΦd hΨd hle
  -- `φ ∘ H = φ` near `p`, hence everywhere, hence `H = id`
  have heqX : (φ ∘ H) =ᶠ[𝓝 p] φ := by
    have htend : Tendsto (chartAt ℂ p) (𝓝 p) (𝓝 c) := (chartAt ℂ p).continuousAt hpζ
    filter_upwards [htend.eventually heq, (chartAt ℂ p).open_source.mem_nhds hpζ] with x hx hxs
    simpa [hΨ, hΦ, Function.comp_apply, (chartAt ℂ p).left_inv hxs] using hx
  have hglob := HolomorphicOn.eqOn_of_eventuallyEq hψ hφ.holo isOpen_univ isPreconnected_univ
    (mem_univ p) heqX
  have hHid : ∀ x, H x = x := fun x ↦ hinj (hglob (mem_univ x))
  -- then `F = id` near `P p`
  have hFid : ∀ t, F (P t) = P t := fun t ↦ by rw [← hsemi, hHid]
  have hnc : ¬ ∀ᶠ z in 𝓝 c, Q z = Q c := by
    intro hev
    have hev' : Q =ᶠ[𝓝 c] fun _ ↦ Q c := hev
    have : deriv Q c = deriv (fun _ ↦ Q c) c := hev'.deriv_eq
    rw [deriv_const] at this
    exact hpn this
  have hopen := (hQa.eventually_constant_or_nhds_le_map_nhds).resolve_left hnc
  have hFev : F =ᶠ[𝓝 (P p)] id := by
    rw [← hQc]
    have hmem : {w | F w = id w} ∈ map Q (𝓝 c) := by
      rw [Filter.mem_map]
      exact Filter.Eventually.of_forall fun z ↦ (hFid ((chartAt ℂ p).symm z) : _)
    exact hopen hmem
  have hdF : deriv F =ᶠ[𝓝 (P p)] fun _ ↦ 1 := by
    filter_upwards [hFev.eventuallyEq_nhds] with w hw
    rw [hw.deriv_eq, deriv_id]
  have : deriv (deriv F) (P p) = 0 := by
    rw [hdF.deriv_eq, deriv_const]
  exact hFdd this

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
