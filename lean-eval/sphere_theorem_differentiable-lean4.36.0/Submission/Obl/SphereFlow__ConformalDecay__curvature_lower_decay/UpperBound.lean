import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.GradientLipschitz
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.InverseSquare
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Volume
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.TimeBounds

open Set Filter Topology Bundle MeasureTheory Metric
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E]

/-- In dimension two, bounded reciprocal gradients and preserved area prevent
concentration of the conformal factor. -/
theorem SmoothTrajectory.upper_bound_of_reciprocal_gradient
    {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {k : ℝ} {w : ℝ → M → ℝ}
    (hw : SmoothTrajectory g₀ cov k ⊤ w) (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov)
    (μ : Measure M) [IsFiniteMeasure μ] (hdensity : HasChartDensity (I := I) μ)
    (hmass : ∀ t : ℝ, 1 ≤ t → ∫ x, Real.exp (2 * w t x) ∂μ = μ.real univ)
    {B : ℝ} (hB : 0 ≤ B)
    (hgrad : ∀ t : ℝ, 1 ≤ t → ∀ x₀ : M, ∀ z ∈ (extChartAt I x₀).target,
      gradSq (chartBasis hdim) (chartP g₀ hdim x₀)
        (fun y => Real.exp (-w t ((extChartAt I x₀).symm y))) z ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x : M, w t x ≤ C := by
  suffices hlocal : ∀ x : M, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ t : ℝ, 1 ≤ t → w t y ≤ C by
    obtain ⟨C, hC, hbound⟩ := Glo_uniform (fun x C => ∀ t : ℝ, 1 ≤ t → w t x ≤ C)
      (fun y A A' h hAA' t ht => (h t ht).trans hAA') hlocal
    exact ⟨C, hC, fun t ht x => hbound x t ht⟩
  intro x₀
  let φ := extChartAt I x₀
  have hz₀ : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
  have hc := chart_coeffHyp g₀ hdim hg cov hcov htor hmet x₀
  obtain ⟨r₀, L, hr₀, hL, hr₀T, hLip⟩ := exists_chart_lipschitz hc hz₀ hB
  obtain ⟨ρ, hρc, hρpos, hmap⟩ := hdensity x₀
  let a := ρ (φ x₀) / 2
  have ha : 0 < a := by dsimp [a]; exact half_pos (hρpos _ hz₀)
  have hρN : {z | a < ρ z} ∈ 𝓝 (φ x₀) :=
    (continuousAt_const.eventually_lt
      (hρc.continuousAt ((isOpen_extChartAt_target x₀).mem_nhds hz₀))
      (by dsimp [a]; linarith [hρpos _ hz₀]))
  obtain ⟨r₁, hr₁, hr₁ρ⟩ := Metric.mem_nhds_iff.mp hρN
  let r := min r₀ (r₁ / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hr₁)
  have hrT : closedBall (φ x₀) r ⊆ φ.target :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hr₀T
  have hrρ : ∀ z ∈ ball (φ x₀) r, a ≤ ρ z := by
    intro z hz
    exact (hr₁ρ (ball_subset_ball (by dsimp [r]; linarith [min_le_right r₀ (r₁ / 2)]) hz)).le
  have hws : ∀ t : ℝ, 1 ≤ t → ContDiffOn ℝ ∞ (fun z => w t (φ.symm z)) φ.target := by
    intro t ht
    exact ((hw.smooth_slices (by linarith) (WithTop.coe_lt_top _)).1.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  have hrec : ∀ t : ℝ, 1 ≤ t → ContDiffOn ℝ ∞
      (fun z => Real.exp (-w t (φ.symm z))) φ.target := fun t ht => (hws t ht).neg.exp
  obtain ⟨ε, hε, hεbound⟩ := exists_positive_lower_of_inverse_square
    (μ := (Measure.addHaar : Measure E)) hdim (φ x₀) hr hL (μ.real univ / a)
  have hcentre : ∀ t : ℝ, 1 ≤ t → ε ≤ Real.exp (-w t x₀) := by
    intro t ht
    let F : M → ℝ := fun x => Real.exp (2 * w t x)
    have hFc : Continuous F := (continuous_const.mul
      (hw.smooth_slices (by linarith) (WithTop.coe_lt_top _)).1.continuous).rexp
    have hFi : Integrable F μ := hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcharti : IntegrableOn (fun z => F (φ.symm z)) (ball (φ x₀) r)
        (Measure.addHaar : Measure E) :=
      ((contDiffOn_const.mul (hws t ht)).exp.continuousOn.mono hrT).integrableOn_compact
        (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
    have heq : (fun z => (Real.exp (-w t (φ.symm z)))⁻¹ ^ 2) = (fun z => F (φ.symm z)) := by
      funext z
      simp only [F, Real.exp_neg, inv_inv, ← Real.exp_nat_mul]
      congr 1
    have hεt := hεbound (fun z => Real.exp (-w t (φ.symm z))) (fun z _ => Real.exp_pos _)
      (by
        intro z hz
        have hl := hLip _ (hrec t ht) (hgrad t ht x₀) z
          (ball_subset_ball (min_le_left _ _) hz) (φ x₀) (mem_ball_self hr₀)
        have hh := le_abs_self (Real.exp (-w t (φ.symm z)) - Real.exp (-w t (φ.symm (φ x₀))))
        linarith)
      (by rw [heq]; exact hcharti)
      (by
        rw [heq]
        apply (le_div_iff₀ ha).mpr
        have hm := integral_chart_le x₀ hρc hmap measurableSet_ball
          (ball_subset_closedBall.trans hrT) ha hrρ hFc (fun x => (Real.exp_pos _).le) hFi hcharti
        rw [hmass t ht] at hm
        simpa only [mul_comm] using hm)
    simpa only [φ, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] using hεt
  let δ := min r (ε / (2 * L))
  have hδ : 0 < δ := lt_min hr (by positivity)
  let N : Set M := φ.source ∩ φ ⁻¹' ball (φ x₀) δ
  have hN : N ∈ 𝓝 x₀ := inter_mem (extChartAt_source_mem_nhds x₀)
    ((continuousAt_extChartAt x₀).preimage_mem_nhds (ball_mem_nhds _ hδ))
  refine ⟨-Real.log (ε / 2), Filter.mem_of_superset hN ?_⟩
  intro y hy t ht
  have hyr : φ y ∈ ball (φ x₀) r₀ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy.2
  have hl := hLip _ (hrec t ht) (hgrad t ht x₀) (φ y) hyr (φ x₀) (mem_ball_self hr₀)
  have hinv : Real.exp (-w t y) ≥ ε / 2 := by
    rw [φ.left_inv hy.1, φ.left_inv (mem_extChartAt_source x₀)] at hl
    have hdist : ‖φ y - φ x₀‖ ≤ ε / (2 * L) := by
      rw [← dist_eq_norm]
      exact (mem_ball.mp hy.2).le.trans (min_le_right _ _)
    have hprod : L * ‖φ y - φ x₀‖ ≤ ε / 2 := by
      calc
        _ ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_left hdist hL.le
        _ = ε / 2 := by field_simp
    linarith [hcentre t ht, neg_le_abs (Real.exp (-w t y) - Real.exp (-w t x₀))]
  have hlog := Real.log_le_log (by positivity : 0 < ε / 2) hinv
  rw [Real.log_exp] at hlog
  linarith

/-- The one-sided decay hypothesis bounds the entire conformal factor on a
global trajectory. -/
theorem SmoothTrajectory.uniform_conformal_bound
    {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {k : ℝ} {w : ℝ → M → ℝ}
    (hw : SmoothTrajectory g₀ cov k ⊤ w) (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) (hk : 0 ≤ k) (hK : PositiveInitialCurvature g₀ cov)
    (μ : Measure M) [IsFiniteMeasure μ] (hμ : LaplacianMeasure g₀ cov μ)
    (hdensity : HasChartDensity (I := I) μ)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (hnorm : PoissonNormalization g₀ cov v k)
    {A r : ℝ} (hr : 0 < r)
    (hneg : ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < (⊤ : WithTop ℝ) → ∀ x d,
      HasDerivAt (fun s => w s x) d t → -(A * Real.exp (-(r * t))) ≤ d) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x : M, |w t x| ≤ C := by
  have hlo : ∀ t : ℝ, 0 < t → ∀ x : M, -(|A| / r) ≤ w t x :=
    fun t ht x => (hw.conformal_factor_bounds hdim hK hr hneg ht.le (WithTop.coe_lt_top _) x).1
  obtain ⟨B, hB, hgrad⟩ := hw.reciprocal_gradient_bound hdim hg hcov htor hmet hk hlo
  obtain ⟨C, hC, hupper⟩ := hw.upper_bound_of_reciprocal_gradient hdim hg hcov htor hmet μ hdensity
    (fun t ht => (hw.conservation hdim μ hμ hv hnorm (by linarith) (WithTop.coe_lt_top _)).2.2.1)
    hB hgrad
  refine ⟨max (|A| / r) (max k C), ?_⟩
  intro t ht x
  apply abs_le.mpr
  refine ⟨?_, ?_⟩
  · exact (neg_le_neg (le_max_left _ _)).trans (hlo t ht x)
  · by_cases ht1 : 1 ≤ t
    · exact (hupper t ht1 x).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have hh := (hw.conformal_factor_bounds hdim hK hr hneg ht.le (WithTop.coe_lt_top _) x).2
      have hkt : k * t ≤ k := by nlinarith
      exact (hh.trans hkt).trans ((le_max_left _ _).trans (le_max_right _ _))

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
