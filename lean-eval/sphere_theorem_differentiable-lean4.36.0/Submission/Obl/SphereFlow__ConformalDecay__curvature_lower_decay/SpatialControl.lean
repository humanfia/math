import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.UpperBound
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Set Filter Topology Bundle MeasureTheory Metric
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E]

/-- Local bounds on coordinate derivatives yield local Lipschitz estimates. -/
theorem local_lipschitz_of_chart_derivatives {u : ℝ → M → ℝ}
    (hs : ∀ t : ℝ, 1 ≤ t → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hbound : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ y ∈ U,
      ‖fderiv ℝ (fun z => u t ((extChartAt I x₀).symm z)) (extChartAt I x₀ y)‖ ≤ B) :
    ∀ x₀ : M, ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
      closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target ∧
      ∀ t : ℝ, 1 ≤ t → ∀ z ∈ ball (extChartAt I x₀ x₀) r,
        ∀ y ∈ ball (extChartAt I x₀ x₀) r,
        |u t ((extChartAt I x₀).symm z) - u t ((extChartAt I x₀).symm y)| ≤ L * ‖z - y‖ := by
  intro x₀
  obtain ⟨U, hU, B, hB⟩ := hbound x₀
  let φ := extChartAt I x₀
  have hN : φ.symm ⁻¹' U ∩ φ.target ∈ 𝓝 (φ x₀) :=
    inter_mem (extChartAt_preimage_mem_nhds hU) (extChartAt_target_mem_nhds x₀)
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hsub : closedBall (φ x₀) (a / 2) ⊆ ball (φ x₀) a := closedBall_subset_ball (by linarith)
  refine ⟨a / 2, |B| + 1, by positivity, by positivity, fun z hz => (hball (hsub hz)).2, ?_⟩
  intro t ht z hz y hy
  have hf : ContDiffOn ℝ ∞ (fun z => u t (φ.symm z)) φ.target :=
    ((hs t ht).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  have hdiff : ∀ z ∈ ball (φ x₀) (a / 2), DifferentiableAt ℝ (fun z => u t (φ.symm z)) z := by
    intro z hz
    exact (hf.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
      (hball (hsub (ball_subset_closedBall hz))).2)).differentiableAt (by simp)
  have hn : ∀ z ∈ ball (φ x₀) (a / 2), ‖fderiv ℝ (fun z => u t (φ.symm z)) z‖ ≤ |B| + 1 := by
    intro z hz
    have hh := hball (hsub (ball_subset_closedBall hz))
    have hb := hB t ht (φ.symm z) hh.1
    rw [φ.right_inv hh.2] at hb
    exact hb.trans (by linarith [le_abs_self B])
  simpa only [Real.norm_eq_abs] using
    (convex_ball (φ x₀) (a / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hn hy hz

/-- Fixed chart balls give uniform two-dimensional area and oscillation bounds
for a family with locally bounded coordinate derivatives. -/
theorem late_spatial_control_of_local_lipschitz
    (hdim : Module.finrank ℝ E = 2) (μ : Measure M) [IsFiniteMeasure μ]
    (hdensity : HasChartDensity (I := I) μ) {w u : ℝ → M → ℝ}
    (hwc : ∀ t : ℝ, 1 ≤ t → Continuous (w t)) {C : ℝ}
    (hlo : ∀ t : ℝ, 1 ≤ t → ∀ x, -C ≤ w t x)
    (hlip : ∀ x₀ : M, ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
      closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target ∧
      ∀ t : ℝ, 1 ≤ t → ∀ z ∈ ball (extChartAt I x₀ x₀) r,
        ∀ y ∈ ball (extChartAt I x₀ x₀) r,
        |u t ((extChartAt I x₀).symm z) - u t ((extChartAt I x₀).symm y)| ≤ L * ‖z - y‖) :
    ∃ L c : ℝ, 0 ≤ L ∧ 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ∀ x δ, 0 < δ → δ ≤ 1 →
      ∃ S : Set M, MeasurableSet S ∧
        c * δ ^ 2 ≤ ∫ y in S, Real.exp (2 * w t y) ∂μ ∧
        ∀ y ∈ S, u t x - L * δ ≤ u t y := by
  let G : M → ℝ → Prop := fun x D => 0 ≤ D ∧
    ∀ t : ℝ, 1 ≤ t → ∀ δ, 0 < δ → δ ≤ 1 → ∃ S : Set M, MeasurableSet S ∧
      (1 / (D + 1)) * δ ^ 2 ≤ ∫ y in S, Real.exp (2 * w t y) ∂μ ∧
      ∀ y ∈ S, u t x - D * δ ≤ u t y
  have hmono : ∀ x D D', G x D → D ≤ D' → G x D' := by
    intro x D D' h hDD'
    have hD0 := h.1
    refine ⟨h.1.trans hDD', ?_⟩
    intro t ht δ hδ hδ1
    obtain ⟨S, hS, hvol, hosc⟩ := h.2 t ht δ hδ hδ1
    refine ⟨S, hS, ?_, fun y hy => ?_⟩
    · exact (mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by linarith : 0 < D + 1) (by linarith)) (sq_nonneg δ)).trans hvol
    · have hh := mul_le_mul_of_nonneg_right hDD' hδ.le
      linarith [hosc y hy]
  have hloc : ∀ x₀ : M, ∃ D : ℝ, ∀ᶠ x in 𝓝 x₀, G x D := by
    intro x₀
    let φ := extChartAt I x₀
    obtain ⟨r₀, L, hr₀, hL, hr₀T, hLip⟩ := hlip x₀
    obtain ⟨ρ, hρc, hρpos, hmap⟩ := hdensity x₀
    let a := ρ (φ x₀) / 2
    have ha : 0 < a := half_pos (hρpos _ (mem_extChartAt_target x₀))
    have hρN : {z | a < ρ z} ∈ 𝓝 (φ x₀) := continuousAt_const.eventually_lt
      (hρc.continuousAt (extChartAt_target_mem_nhds x₀)) (by dsimp [a] at ha ⊢; linarith)
    obtain ⟨r₁, hr₁, hr₁ρ⟩ := Metric.mem_nhds_iff.mp hρN
    let R := min r₀ r₁ / 3
    have hR : 0 < R := by dsimp [R]; positivity
    have hR0 : 2 * R < r₀ := by dsimp [R]; linarith [min_le_left r₀ r₁, lt_min hr₀ hr₁]
    have hR1 : 2 * R < r₁ := by dsimp [R]; linarith [min_le_right r₀ r₁, lt_min hr₀ hr₁]
    let ν : Measure E := Measure.addHaar
    have hv : 0 < ν.real (ball (0 : E) 1) := by
      exact ENNReal.toReal_pos (measure_ball_pos ν 0 zero_lt_one).ne' measure_ball_lt_top.ne
    let c := Real.exp (-2 * C) * a * ν.real (ball (0 : E) 1) * R ^ 2
    have hc : 0 < c := by dsimp [c]; positivity
    let D := max 0 (max (L * R) (1 / c))
    have hD : 0 ≤ D := le_max_left _ _
    have hDL : L * R ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    have hDc : 1 / c ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    have hcc : 1 / (D + 1) ≤ c := by
      apply (div_le_iff₀ (by linarith : 0 < D + 1)).mpr
      have hh := (div_le_iff₀ hc).mp hDc
      nlinarith
    let N : Set M := φ.source ∩ φ ⁻¹' ball (φ x₀) R
    have hN : N ∈ 𝓝 x₀ := inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (ball_mem_nhds _ hR))
    refine ⟨D, Filter.mem_of_superset hN ?_⟩
    intro x hx
    refine ⟨hD, ?_⟩
    intro t ht δ hδ hδ1
    let U : Set E := ball (φ x) (R * δ)
    let S : Set M := φ.source ∩ φ ⁻¹' U
    have hUT : U ⊆ φ.target := by
      intro z hz
      apply hr₀T
      apply ball_subset_closedBall
      have hz' : dist z (φ x) < R * δ := hz
      have hx' : dist (φ x) (φ x₀) < R := hx.2
      have htri := dist_triangle z (φ x) (φ x₀)
      change dist z (φ x₀) < r₀
      nlinarith [mul_le_mul_of_nonneg_left hδ1 hR.le]
    have hUa : ∀ z ∈ U, a ≤ ρ z := by
      intro z hz
      have hzball : z ∈ ball (φ x₀) r₁ := by
        have hz' : dist z (φ x) < R * δ := hz
        have hx' : dist (φ x) (φ x₀) < R := hx.2
        have htri := dist_triangle z (φ x) (φ x₀)
        change dist z (φ x₀) < r₁
        nlinarith [mul_le_mul_of_nonneg_left hδ1 hR.le]
      exact (hr₁ρ hzball).le
    have hSm : MeasurableSet S :=
      ((continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
        isOpen_ball).measurableSet
    have harea : c * δ ^ 2 ≤ ∫ y in S, Real.exp (2 * w t y) ∂μ := by
      have hm := measure_chart_preimage_lower x₀ hmap measurableSet_ball hUT ha.le hUa
      have hν : ν.real U = (R * δ) ^ 2 * ν.real (ball (0 : E) 1) := by
        simp only [U, measureReal_def, Measure.addHaar_ball_of_pos ν _ (mul_pos hR hδ),
          hdim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
      change a * ν.real U ≤ μ.real S at hm
      rw [hν] at hm
      have hFc : Continuous (fun y => Real.exp (2 * w t y)) := (continuous_const.mul (hwc t ht)).rexp
      have hFi := hFc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
      have hlow : Real.exp (-2 * C) * μ.real S ≤ ∫ y in S, Real.exp (2 * w t y) ∂μ := by
        have hh := setIntegral_mono_on (integrable_const (Real.exp (-2 * C))).integrableOn
          hFi.integrableOn hSm (fun y _ => Real.exp_le_exp.mpr (by linarith [hlo t ht y]))
        simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hh
      have hmul := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-2 * C)).le
      exact (by dsimp [c]; nlinarith : c * δ ^ 2 ≤ Real.exp (-2 * C) * μ.real S).trans hlow
    refine ⟨S, hSm, (mul_le_mul_of_nonneg_right hcc (sq_nonneg δ)).trans harea, ?_⟩
    intro y hy
    have hxball : φ x ∈ ball (φ x₀) r₀ :=
      ball_subset_ball (show R ≤ r₀ by linarith) hx.2
    have hyball : φ y ∈ ball (φ x₀) r₀ := by
      have hy' : dist (φ y) (φ x) < R * δ := hy.2
      have hx' : dist (φ x) (φ x₀) < R := hx.2
      have htri := dist_triangle (φ y) (φ x) (φ x₀)
      change dist (φ y) (φ x₀) < r₀
      nlinarith [mul_le_mul_of_nonneg_left hδ1 hR.le]
    have hh := hLip t ht (φ x) hxball (φ y) hyball
    rw [φ.left_inv hx.1, φ.left_inv hy.1] at hh
    have hdist : ‖φ x - φ y‖ ≤ R * δ := by
      rw [← dist_eq_norm, dist_comm]
      exact (mem_ball.mp hy.2).le
    have hosc := hh.trans (mul_le_mul_of_nonneg_left hdist hL.le)
    have hmul := mul_le_mul_of_nonneg_right hDL hδ.le
    linarith [le_abs_self (u t x - u t y)]
  obtain ⟨D, hD, hG⟩ := Glo_uniform G hmono hloc
  exact ⟨D, 1 / (D + 1), hD, by positivity,
    fun t ht x δ hδ hδ1 => (hG x).2 t ht δ hδ hδ1⟩

/-- Accepted parabolic regularity supplies the spatial estimate needed for
interpolation, once the conformal factor is bounded. -/
theorem SmoothTrajectory.late_spatial_control [ConnectedSpace M]
    {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {k : ℝ} {w : ℝ → M → ℝ}
    (hw : SmoothTrajectory g₀ cov k ⊤ w) (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov)
    (μ : Measure M) [IsFiniteMeasure μ] (hdensity : HasChartDensity (I := I) μ)
    (hbound : ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x : M, |w t x| ≤ C) :
    ∃ L c : ℝ, 0 ≤ L ∧ 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ∀ x δ, 0 < δ → δ ≤ 1 →
      ∃ S : Set M, MeasurableSet S ∧
        c * δ ^ 2 ≤ ∫ y in S, Real.exp (2 * w t y) ∂μ ∧
        ∀ y ∈ S, Dw w t x - L * δ ≤ Dw w t y := by
  have hLB := Submission.SphereFlow.StationaryLimit.parabolic_chart_bounds g₀ hdim hg cov hcov
    htor hmet k w (hw.smooth.mono (fun p hp => ⟨hp.le, WithTop.coe_lt_top _⟩))
    (fun t ht => hw.evolution t ht (WithTop.coe_lt_top _)) hbound
  have hlip := local_lipschitz_of_chart_derivatives (u := Dw w)
    (fun t ht => (hw.smooth_slices (by linarith) (WithTop.coe_lt_top _)).2)
    (by
      intro x₀
      obtain ⟨U, hU, hB⟩ := hLB x₀
      obtain ⟨B, hB⟩ := hB 1
      refine ⟨U, hU, B, ?_⟩
      intro t ht y hy
      have hh := (hB t ht y hy).2
      rw [norm_iteratedFDeriv_one] at hh
      simpa only [Dw_eq_deriv (by linarith : 0 < t)] using hh)
  obtain ⟨C, hC⟩ := hbound
  exact late_spatial_control_of_local_lipschitz hdim μ hdensity
    (fun t ht => (hw.smooth_slices (by linarith) (WithTop.coe_lt_top _)).1.continuous)
    (fun t ht x => (abs_le.mp (hC t (by linarith) x)).1) hlip

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
