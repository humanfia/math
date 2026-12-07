import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.JuliaAssembly
import Submission.Obl.root_characteristic_loop_common_access.AccessLifting

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_characteristic_loop_common_access

/-- Uniform Cauchy control of external rays as their potentials approach zero. -/
def UniformRadialLanding (φ : ℂ → ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ ξ : ℂ, ‖ξ‖ = 1 →
    ∀ s ∈ Ioo (1 : ℝ) (1 + τ), ∀ t ∈ Ioo (1 : ℝ) (1 + τ),
      dist (φ ((s : ℂ) * ξ)) (φ ((t : ℂ) * ξ)) < ε

private noncomputable def radialLevel (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

private lemma radialLevel_gt_one (n : ℕ) : 1 < radialLevel n := by
  unfold radialLevel
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

private lemma radialLevel_eventually {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, radialLevel n ∈ Ioo (1 : ℝ) (1 + τ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / τ)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨radialLevel_gt_one n, ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : 1 / ((n : ℝ) + 1) < τ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hτ] at hN
    nlinarith
  change 1 + 1 / ((n : ℝ) + 1) < 1 + τ
  linarith

private lemma norm_real_mul_circle (s : ℝ) (hs : 0 ≤ s) (ξ : Circle) :
    ‖(s : ℂ) * (ξ : ℂ)‖ = s := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs]

/-- The boundary value selected by radial approximation. -/
noncomputable def externalLanding (φ : ℂ → ℂ) (ξ : Circle) : ℂ :=
  limUnder atTop (fun n : ℕ => φ ((radialLevel n : ℂ) * (ξ : ℂ)))

private lemma UniformRadialLanding.uniformCauchy {φ : ℂ → ℂ}
    (h : UniformRadialLanding φ) :
    UniformCauchySeqOn (fun n : ℕ => fun ξ : Circle =>
      φ ((radialLevel n : ℂ) * (ξ : ℂ))) atTop univ := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨τ, hτ, hτdist⟩ := h ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (radialLevel_eventually hτ)
  exact ⟨N, fun m hm n hn ξ _ =>
    hτdist ξ (Circle.norm_coe ξ) _ (hN m hm) _ (hN n hn)⟩

lemma UniformRadialLanding.tendsto_externalLanding {φ : ℂ → ℂ}
    (h : UniformRadialLanding φ) (ξ : Circle) :
    Tendsto (fun n : ℕ => φ ((radialLevel n : ℂ) * (ξ : ℂ))) atTop
      (𝓝 (externalLanding φ ξ)) :=
  (h.uniformCauchy.cauchySeq (mem_univ ξ)).tendsto_limUnder

lemma UniformRadialLanding.continuous_externalLanding {φ : ℂ → ℂ}
    (h : UniformRadialLanding φ) (hφ : ContinuousOn φ {w : ℂ | 1 < ‖w‖}) :
    Continuous (externalLanding φ) := by
  have hlim : TendstoUniformly (fun n : ℕ => fun ξ : Circle =>
      φ ((radialLevel n : ℂ) * (ξ : ℂ))) (externalLanding φ) atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact h.uniformCauchy.tendstoUniformlyOn_of_tendsto
      (fun ξ _ => h.tendsto_externalLanding ξ)
  apply hlim.continuous (Frequently.of_forall fun n => ?_)
  apply hφ.comp_continuous (by fun_prop)
  intro ξ
  change 1 < ‖(radialLevel n : ℂ) * (ξ : ℂ)‖
  rw [norm_real_mul_circle _ (by linarith [radialLevel_gt_one n])]
  exact radialLevel_gt_one n

/-- Radial convergence is uniform in the direction, with an explicit estimate useful
for forming a curve that includes its landing point. -/
lemma UniformRadialLanding.estimate {φ : ℂ → ℂ}
    (h : UniformRadialLanding φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > (0 : ℝ), ∀ ξ : Circle, ∀ s ∈ Ioo (1 : ℝ) (1 + τ),
      dist (φ ((s : ℂ) * (ξ : ℂ))) (externalLanding φ ξ) < ε := by
  obtain ⟨τ, hτ, hτdist⟩ := h (ε / 2) (by positivity)
  refine ⟨τ, hτ, fun ξ s hs => ?_⟩
  have hle : dist (φ ((s : ℂ) * (ξ : ℂ))) (externalLanding φ ξ) ≤ ε / 2 := by
    apply le_of_tendsto (tendsto_const_nhds.dist (h.tendsto_externalLanding ξ))
    filter_upwards [radialLevel_eventually hτ] with n hn
    exact (hτdist ξ (Circle.norm_coe ξ) s hs _ hn).le
  linarith

lemma UniformRadialLanding.tendsto_radial {φ : ℂ → ℂ}
    (h : UniformRadialLanding φ) (ξ : Circle) {α : Type*} {l : Filter α}
    {s : α → ℝ} (hs : Tendsto s l (𝓝 1)) (hs1 : ∀ᶠ a in l, 1 < s a) :
    Tendsto (fun a => φ ((s a : ℂ) * (ξ : ℂ))) l (𝓝 (externalLanding φ ξ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨τ, hτ, hτdist⟩ := h.estimate hε
  have hev : ∀ᶠ a in l, s a < 1 + τ :=
    hs (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + τ))
  filter_upwards [hs1, hev] with a ha ha'
  exact hτdist ξ _ ⟨ha, ha'⟩

/-- The boundary landing map retains the antiholomorphic angle dynamics. -/
lemma UniformRadialLanding.equation {c : ℂ} {φ : ℂ → ℂ}
    (h : UniformRadialLanding φ)
    (hf : ∀ w : ℂ, 1 < ‖w‖ → Tantibar c (φ w) = φ ((starRingEnd ℂ w) ^ 2))
    (ξ : Circle) :
    Tantibar c (externalLanding φ ξ) = externalLanding φ (ξ⁻¹ ^ 2) := by
  have hlev : Tendsto radialLevel atTop (𝓝 1) := by
    change Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim := h.tendsto_radial (ξ⁻¹ ^ 2)
    (by simpa using hlev.pow 2)
    (Eventually.of_forall fun n => one_lt_pow₀ (radialLevel_gt_one n) (by norm_num : (2 : ℕ) ≠ 0))
  have hfcont : Continuous (Tantibar c) := by
    unfold Tantibar
    fun_prop
  have hlim' := hfcont.continuousAt.tendsto.comp (h.tendsto_externalLanding ξ)
  apply tendsto_nhds_unique hlim'
  convert hlim using 1
  funext n
  have hn : 1 < ‖(radialLevel n : ℂ) * (ξ : ℂ)‖ := by
    rw [norm_real_mul_circle _ (by linarith [radialLevel_gt_one n])]
    exact radialLevel_gt_one n
  change Tantibar c (φ ((radialLevel n : ℂ) * (ξ : ℂ))) = _
  rw [hf _ hn]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, mul_pow, Complex.ofReal_pow,
    Circle.coe_pow, Circle.coe_inv_eq_conj]

/-- A landed radial ray with its literal radial formula retained. -/
lemma UniformRadialLanding.radial_access {φ : ℂ → ℂ}
    (h : UniformRadialLanding φ) (hφ : ContinuousOn φ {w : ℂ | 1 < ‖w‖})
    (ξ : Circle) :
    ∃ δ : C(unitInterval, ℂ), δ 0 = externalLanding φ ξ ∧
      ∀ s : unitInterval, s ≠ 0 →
        δ s = φ (((1 + (s : ℝ) : ℝ) : ℂ) * (ξ : ℂ)) := by
  classical
  let δ : unitInterval → ℂ := fun s =>
    if s = 0 then externalLanding φ ξ else φ (((1 + (s : ℝ) : ℝ) : ℂ) * (ξ : ℂ))
  have hδ0 : δ 0 = externalLanding φ ξ := by simp [δ]
  have hδc : Continuous δ := by
    apply continuous_iff_continuousAt.mpr
    intro s
    by_cases hs : s = 0
    · subst s
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      obtain ⟨τ, hτ, hτdist⟩ := h.estimate hε
      refine ⟨τ, hτ, fun {u} hu => ?_⟩
      by_cases hu0 : u = 0
      · simpa only [hu0, dist_self] using hε
      · have huτ : (u : ℝ) < τ := by
          change |(u : ℝ) - 0| < τ at hu
          simpa only [sub_zero, abs_of_nonneg u.2.1] using hu
        have hu_pos : (0 : ℝ) < u :=
          unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hu0)
        rw [hδ0]
        dsimp only [δ]
        rw [ite_eq_right hu0]
        exact hτdist ξ _ ⟨by linarith, by linarith⟩
    · have hs_pos : (0 : ℝ) < s :=
        unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hs)
      have hnorm : 1 < ‖(((1 + (s : ℝ) : ℝ) : ℂ) * (ξ : ℂ))‖ := by
        rw [norm_real_mul_circle _ (by linarith)]
        linarith
      have hc : ContinuousAt
          (fun u : unitInterval => φ (((1 + (u : ℝ) : ℝ) : ℂ) * (ξ : ℂ))) s :=
        ContinuousAt.comp (f := fun u : unitInterval =>
          (((1 + (u : ℝ) : ℝ) : ℂ) * (ξ : ℂ)))
          (hφ.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hnorm))
          (by fun_prop)
      apply hc.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hs] with u hu
      simp only [δ, ite_eq_right hu]
  exact ⟨⟨δ, hδc⟩, hδ0, fun s hs => by simp [δ, hs]⟩

/-- A landed radial ray is an access in the literal sense used by the frozen goal. -/
lemma UniformRadialLanding.accessible {φ : ℂ → ℂ} {E : Set ℂ}
    (h : UniformRadialLanding φ) (hφ : ContinuousOn φ {w : ℂ | 1 < ‖w‖})
    (hE : MapsTo φ {w : ℂ | 1 < ‖w‖} E) (ξ : Circle) :
    Accessible E (externalLanding φ ξ) := by
  obtain ⟨δ, hδ0, hδ⟩ := h.radial_access hφ ξ
  refine ⟨δ, hδ0, fun s hs => ?_⟩
  rw [hδ s hs]
  apply hE
  change 1 < ‖(((1 + (s : ℝ) : ℝ) : ℂ) * (ξ : ℂ))‖
  rw [norm_real_mul_circle _ (by linarith [s.2.1])]
  have := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hs)
  linarith

/-- Properness at the inner boundary identifies the landing map's range, while
retaining the actual radial limits and hence their accesses. -/
lemma UniformRadialLanding.range_externalLanding {φ : ℂ → ℂ} {K : Set ℂ}
    (h : UniformRadialLanding φ) (hφ : ContinuousOn φ {w : ℂ | 1 < ‖w‖})
    (hK : IsClosed K) (hKne : K.Nonempty)
    (hm : MapsTo φ {w : ℂ | 1 < ‖w‖} Kᶜ)
    (hs : SurjOn φ {w : ℂ | 1 < ‖w‖} Kᶜ)
    (hnear : ∀ ε > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ w : ℂ,
      1 < ‖w‖ → ‖w‖ < 1 + τ → infDist (φ w) K < ε)
    (hfar : ∀ τ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ w : ℂ,
      1 + τ ≤ ‖w‖ → ε ≤ infDist (φ w) K) :
    range (externalLanding φ) = frontier K := by
  apply Subset.antisymm
  · rintro x ⟨ξ, rfl⟩
    rw [frontier_eq_closure_inter_closure, hK.closure_eq]
    refine ⟨?_, ?_⟩
    · rw [← hK.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨τ₁, hτ₁, hτ₁near⟩ := hnear (ε / 2) (by positivity)
      obtain ⟨τ₂, hτ₂, hτ₂dist⟩ := h.estimate (show 0 < ε / 2 by positivity)
      let s : ℝ := 1 + min τ₁ τ₂ / 2
      have hs1 : 1 < s := by dsimp [s]; linarith [lt_min hτ₁ hτ₂]
      have hs₁ : s < 1 + τ₁ := by dsimp [s]; linarith [min_le_left τ₁ τ₂]
      have hs₂ : s < 1 + τ₂ := by dsimp [s]; linarith [min_le_right τ₁ τ₂]
      have hn := norm_real_mul_circle s (by linarith) ξ
      obtain ⟨y, hyK, hy⟩ := (infDist_lt_iff hKne).mp
        (hτ₁near _ (by rwa [hn]) (by rwa [hn]))
      refine ⟨y, hyK, ?_⟩
      have hr := hτ₂dist ξ s ⟨hs1, hs₂⟩
      calc dist (externalLanding φ ξ) y ≤
          dist (φ ((s : ℂ) * (ξ : ℂ))) (externalLanding φ ξ) +
            dist (φ ((s : ℂ) * (ξ : ℂ))) y := dist_triangle_left _ _ _
        _ < ε := by linarith
    · apply mem_closure_of_tendsto (h.tendsto_externalLanding ξ)
      apply Eventually.of_forall
      intro n
      apply hm
      change 1 < ‖(radialLevel n : ℂ) * (ξ : ℂ)‖
      rw [norm_real_mul_circle _ (by linarith [radialLevel_gt_one n])]
      exact radialLevel_gt_one n
  · intro x hx
    have hr : IsClosed (range (externalLanding φ)) :=
      (isCompact_range (h.continuous_externalLanding hφ)).isClosed
    rw [← hr.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨τ, hτ, hτdist⟩ := h.estimate (show 0 < ε / 2 by positivity)
    obtain ⟨κ, hκ, hκfar⟩ := hfar τ hτ
    have hxK : x ∈ K := hK.frontier_subset hx
    have hxcl : x ∈ closure Kᶜ := by
      rw [frontier_eq_closure_inter_closure] at hx
      exact hx.2
    obtain ⟨w, hwK, hwx⟩ := Metric.mem_closure_iff.mp hxcl
      (min (ε / 2) κ) (lt_min (by positivity) hκ)
    obtain ⟨ζ, hζ, rfl⟩ := hs hwK
    have hζτ : ‖ζ‖ < 1 + τ := by
      by_contra hn
      have h1 := hκfar ζ (not_lt.mp hn)
      have h2 := infDist_le_dist_of_mem hxK (x := φ ζ)
      rw [dist_comm] at hwx
      linarith [min_le_right (ε / 2) κ]
    let ξ : Circle := Circle.exp (Complex.arg ζ)
    have hrepr : (‖ζ‖ : ℂ) * (ξ : ℂ) = ζ := Complex.norm_mul_exp_arg_mul_I ζ
    have hdist := hτdist ξ ‖ζ‖ ⟨hζ, hζτ⟩
    rw [hrepr] at hdist
    refine ⟨externalLanding φ ξ, mem_range_self ξ, ?_⟩
    calc dist x (externalLanding φ ξ) ≤ dist x (φ ζ) + dist (φ ζ) (externalLanding φ ξ) :=
        dist_triangle _ _ _
      _ < ε := by linarith [min_le_left (ε / 2) κ]

/-- Every Julia point has a genuine external access under the parabolic hypotheses. -/
lemma parabolic_julia_accessible {c z p : ℂ}
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hf : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hp : p ∈ frontier (filledSet c)) : Accessible (filledSet c)ᶜ p := by
  obtain ⟨φ, hφc, hm, hs, hφf, hnear, hfar⟩ :=
    parabolic_basin_jordan_boundary.exists_external_chart hi hf hper hd hd2 ht
  have h : UniformRadialLanding φ :=
    parabolic_basin_jordan_boundary.uniform_ray_landing hφc hm hφf hnear
      (parabolic_basin_jordan_boundary.parabolic_pullbacks_shrink hi hf hper hd hd2 ht)
      (parabolic_basin_jordan_boundary.offcycle_pullbacks_shrink hi hf hper hd hd2 ht)
  have hr := h.range_externalLanding hφc
    (parabolic_basin_jordan_boundary.isCompact_filledJulia c).isClosed
    (parabolic_basin_jordan_boundary.landing_filledJulia_nonempty c) hm hs hnear hfar
  change p ∈ frontier (parabolic_basin_jordan_boundary.filledJulia c) at hp
  rw [← hr] at hp
  obtain ⟨ξ, rfl⟩ := hp
  exact h.accessible hφc hm ξ

lemma RepellingData.extension_mem_frontier {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {p : ℂ} (hp : p ∈ frontier (escapingCoordinates c ψ R)) :
    repellingExtension c ψ R p ∈ frontier (filledSet c) := by
  rw [h.escapingCoordinates_eq_preimage] at hp
  have hm := h.extension_differentiable.continuous.frontier_preimage_subset (filledSet c)ᶜ hp
  simpa only [mem_preimage, frontier_compl] using hm

/-- Every boundary point of the full repelling escaping set is accessible from
at least one of its actual components. Selecting both characteristic components
at one point remains a separate geometric condition. -/
lemma RepellingData.frontier_accessible {c z : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hf : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {p : ℂ} (hp : p ∈ frontier (escapingCoordinates c ψ R)) :
    ∃ a ∈ escapingCoordinates c ψ R,
      Accessible (pathComponentIn (escapingCoordinates c ψ R) a) p := by
  exact h.lift_access
    (h.extension_frontier_not_critical_orbit
      (critical_value_mem_interior_filledSet hi hf hper hd hd2 ht) hp)
    (parabolic_julia_accessible hi hf hper hd hd2 ht (h.extension_mem_frontier hp))

end Submission.Obl.root_characteristic_loop_common_access
