import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.CurveCoordinates
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ChartStokes
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.CompactExtension
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.RadialComplex

open Set Filter Metric Bundle MeasureTheory CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (φ : PartialDiffeomorph 𝓘(ℝ,ℝ × ℝ) I (ℝ × ℝ) M ∞)

lemma chartDualCoeff_sum {Z : (x : M) → TangentSpace I x} {p : ℝ × ℝ}
    (hp : p ∈ φ.source) (w : ℝ × ℝ) :
    chartDualCoeff φ Z (1,0) p * w.1 + chartDualCoeff φ Z (0,1) p * w.2 =
      inner ℝ (Z (φ p)) (mfderiv 𝓘(ℝ,ℝ × ℝ) I φ p w) := by
  unfold chartDualCoeff
  rw [partialChartField_apply φ hp, partialChartField_apply φ hp]
  let A : (ℝ × ℝ) →L[ℝ] TangentSpace I (φ p) := mfderiv 𝓘(ℝ,ℝ × ℝ) I φ p
  have hw : w = w.1 • ((1 : ℝ),0) + w.2 • ((0 : ℝ),1) := by ext <;> simp
  have he : A w = w.1 • A (1,0) + w.2 • A (0,1) := by
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
  change inner ℝ (Z (φ p)) (A (1,0)) * w.1 +
    inner ℝ (Z (φ p)) (A (0,1)) * w.2 = inner ℝ (Z (φ p)) (A w)
  rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

set_option backward.isDefEq.respectTransparency false in
lemma correctedFramePeriod_chart_coordinates {v : M → ℝ}
    {γ : ℝ → M} {Z : (x : M) → TangentSpace I x}
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (ht : ∀ t, γ t ∈ φ.target)
    (hvel : ∀ t, mfderiv 𝓘(ℝ) I γ t 1 = Z (γ t)) :
    correctedFramePeriod cov (partialChartFrame φ) v Z γ =
      ∫ t in (0 : ℝ)..(2*Real.pi),
        chartDualCoeff φ (poissonDual cov (partialChartFrame φ) v) (1,0) (φ.symm (γ t)) *
          (deriv (φ.symm ∘ γ) t).1 +
        chartDualCoeff φ (poissonDual cov (partialChartFrame φ) v) (0,1) (φ.symm (γ t)) *
          (deriv (φ.symm ∘ γ) t).2 := by
  unfold correctedFramePeriod
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hh := chartDualCoeff_sum φ (Z := poissonDual cov (partialChartFrame φ) v)
    (φ.map_target (ht t)) (deriv (φ.symm ∘ γ) t)
  erw [partialChart_curve_velocity_at φ (hγ.contMDiffAt) (ht t), φ.right_inv (ht t), hvel] at hh
  exact hh.symm

/-- On a compact coordinate ball, a corrected connection period is radial
flux for a continuous density equal to the Riemannian area density. -/
theorem exists_chart_corrected_flux (hdim : Module.finrank ℝ E = 2)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {k : ℝ} (hk : k ≠ 0)
    (hP : PoissonFrameEquation cov v k)
    {R : ℝ} (hs : closedBall 0 R ⊆ φ.source)
    {γ : ℝ → M} {Z : (x : M) → TangentSpace I x}
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (ht : ∀ t, γ t ∈ φ.target)
    (hp : Function.Periodic γ (2*Real.pi))
    (hvel : ∀ t, mfderiv 𝓘(ℝ) I γ t 1 = Z (γ t))
    (hsize : ∀ t, ‖planeComplex (φ.symm (γ t))‖ ≤ R) :
    ∃ ρ : ℂ → ℝ, Continuous ρ ∧
      correctedFramePeriod cov (partialChartFrame φ) v Z γ =
        k * radialFlux ρ (planeComplex ∘ (φ.symm ∘ γ))
          (planeComplex ∘ deriv (φ.symm ∘ γ)) ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ρ z =
        Real.sqrt (diskGram (RiemannianBundle.g (E := TangentSpace I)) φ (z.re,z.im) (1,0) (1,0) *
          diskGram (RiemannianBundle.g (E := TangentSpace I)) φ (z.re,z.im) (0,1) (0,1) -
          diskGram (RiemannianBundle.g (E := TangentSpace I)) φ (z.re,z.im) (1,0) (0,1)^2) := by
  let c : ℝ → ℝ × ℝ := φ.symm ∘ γ
  let P := chartDualCoeff φ (poissonDual cov (partialChartFrame φ) v) (1,0)
  let Q := chartDualCoeff φ (poissonDual cov (partialChartFrame φ) v) (0,1)
  have hdual := contMDiffOn_poissonDual cov φ.open_target (partialChartFrame φ) hv
  have hPs : ContDiffOn ℝ 2 P φ.source := (contDiffOn_chartDualCoeff φ hdual (1,0)).of_le (by simp)
  have hQs : ContDiffOn ℝ 2 Q φ.source := (contDiffOn_chartDualCoeff φ hdual (0,1)).of_le (by simp)
  obtain ⟨P₀, hP₀, heP⟩ := exists_smooth_extension_near_compact
    (isCompact_closedBall (0 : ℝ × ℝ) R) φ.open_source hs hPs
  obtain ⟨Q₀, hQ₀, heQ⟩ := exists_smooth_extension_near_compact
    (isCompact_closedBall (0 : ℝ × ℝ) R) φ.open_source hs hQs
  have hc : ContDiff ℝ ∞ c := (φ.symm.contMDiffOn.comp_contMDiff hγ ht).contDiff
  have hcR (t : ℝ) : c t ∈ closedBall 0 R :=
    mem_closedBall_zero_iff.mpr ((norm_le_planeComplex _).trans (hsize t))
  refine ⟨normalizedCurl P₀ Q₀ k, continuous_normalizedCurl hP₀ hQ₀, ?_, ?_⟩
  · rw [correctedFramePeriod_chart_coordinates φ cov hγ ht hvel]
    have he : (∫ t in (0 : ℝ)..(2*Real.pi), P (c t) * (deriv c t).1 + Q (c t) * (deriv c t).2) =
        ∫ t in (0 : ℝ)..(2*Real.pi), P₀ (c t) * (deriv c t).1 + Q₀ (c t) * (deriv c t).2 := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [(heP _ (hcR t)).eq_of_nhds, (heQ _ (hcR t)).eq_of_nhds]
    exact he.trans (lineIntegral_eq_radialFlux hP₀ hQ₀ (hc.of_le (by simp))
      (by simpa [c, Function.comp_def] using congrArg φ.symm (hp 0)) hk)
  · intro z hz
    have hzR : (z.re,z.im) ∈ closedBall (0 : ℝ × ℝ) R :=
      mem_closedBall_zero_iff.mpr ((Complex.equivRealProd_apply_le z).trans hz)
    unfold normalizedCurl
    rw [(heQ _ hzR).fderiv_eq, (heP _ hzR).fderiv_eq,
      chartPoisson_curl φ cov hdim htor hmet hv hP (hs hzR)]
    exact mul_div_cancel_left₀ _ hk

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
