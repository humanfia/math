import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.BoundaryCoordinates
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.BoundaryMod
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ChartFlux
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.MetricLength
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.IntegerBridge

open Set Filter Metric Bundle MeasureTheory CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

theorem quantized_short_disk_area
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((RiemannianBundle.g (E := (TangentSpace I : M → Type _))).inner x)))
    (hdim : Module.finrank ℝ E = 2)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {k : ℝ} (hk : 0 < k)
    (hP : PoissonFrameEquation cov v k)
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hsmall : C * R^2 ≤ 1/2)
    (hcharts : ∀ x : M, NormalChartAt (I := I) R C x)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F)
    (hshort : 2 * diskLength (RiemannianBundle.g (E := TangentSpace I)) F < R) :
    ∃ (B : ℝ) (n : ℤ),
      k * diskArea (RiemannianBundle.g (E := TangentSpace I)) F = k * B + 4*Real.pi*(n : ℝ) ∧
      4*Real.pi*|B| ≤ diskLength (RiemannianBundle.g (E := TangentSpace I)) F ^ 2 +
        (2*C*2^2 + 2*(4*Real.pi*(3*C))*2^3) *
          diskLength (RiemannianBundle.g (E := TangentSpace I)) F ^ 4 := by
  obtain ⟨φ, hφ, hD, _⟩ := exists_disk_partialDiffeomorph hdim hF
  subst F
  let g := RiemannianBundle.g (E := (TangentSpace I : M → Type _))
  let L := diskLength g φ
  let r := 2*L
  have hL : 0 ≤ L := diskLength_nonneg g φ
  have hr : 0 ≤ r := by positivity
  have hrR : r ≤ R := hshort.le
  have hsmallr : C*r^2 ≤ 1/2 := (by gcongr : C*r^2 ≤ C*R^2).trans hsmall
  obtain ⟨ψ, hs, hm, hb⟩ := normalChart_short_disk_boundary hg hF hR hC hsmall
    (hcharts (φ (1,0))) hshort
  let γ : ℝ → M := fun t => φ (Real.cos t, Real.sin t)
  let Z := partialChartRotation φ
  have hγ : ContMDiff 𝓘(ℝ) I ∞ γ := contMDiff_partialChartBoundary φ hD
  have ht (t : ℝ) : γ t ∈ ψ.target := (hb t).1
  have hp : Function.Periodic γ (2*Real.pi) := by
    intro t
    simp only [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hvel (t : ℝ) : mfderiv 𝓘(ℝ) I γ t 1 = Z (γ t) :=
    partialChartRotation_boundary_velocity φ hD t
  have hne (t : ℝ) : Z (γ t) ≠ 0 := partialChartRotation_boundary_ne_zero φ hD t
  let c : ℝ → ℝ × ℝ := ψ.symm ∘ γ
  have hc : ContDiff ℝ ∞ c := (ψ.symm.contMDiffOn.comp_contMDiff hγ ht).contDiff
  have hcr (t : ℝ) : ‖planeComplex (c t)‖ ≤ r := (hb t).2
  have hcp : Function.Periodic c (2*Real.pi) := fun t => congrArg ψ.symm (hp t)
  let f : ℝ → ℂ := planeComplex ∘ c
  let f' : ℝ → ℂ := planeComplex ∘ deriv c
  have hf' : Continuous f' := Complex.equivRealProdCLM.symm.continuous.comp
    (hc.continuous_deriv (by simp))
  have hfd (t : ℝ) : HasDerivAt f (f' t) t :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by simp) t).hasDerivAt
  have hfp : Function.Periodic f (2*Real.pi) := fun t => congrArg planeComplex (hcp t)
  have hreg (t : ℝ) : f' t ≠ 0 := by
    intro hz
    have hdc : deriv c t = 0 := Complex.equivRealProdCLM.symm.injective
      (hz.trans (map_zero _).symm)
    have hh := partialChart_curve_velocity_at ψ (hγ.contMDiffAt) (ht t)
    change mfderiv 𝓘(ℝ,ℝ × ℝ) I ψ (c t) (deriv c t) = _ at hh
    erw [hdc, map_zero, hvel] at hh
    exact hne t hh.symm
  obtain ⟨ρ, hρ, heρ, hdensity⟩ := exists_chart_corrected_flux ψ cov hdim htor hmet hv
    hk.ne' hP hs hγ ht hp hvel (fun t => (hcr t).trans hrR)
  have herr (z : ℂ) (hz : ‖z‖ ≤ r) : |ρ z - 1| ≤ (3*C)*r^2 := by
    rw [hdensity z (hz.trans hrR)]
    exact normalChart_density_error ψ hC hr hrR hsmallr hs hm
      ((Complex.equivRealProd_apply_le z).trans hz)
  have hflux := radialFlux_isoperimetric hρ hf' hfd hfp hreg
    (by positivity : 0 ≤ 3*C) hr (fun t _ => hcr t) herr
  let l : ℝ → ℝ := fun t => Real.sqrt (diskGram g φ (Real.cos t, Real.sin t)
    (-Real.sin t, Real.cos t) (-Real.sin t, Real.cos t))
  have hl : Continuous l := continuous_diskLengthDensity g hg hF
  have hln (t : ℝ) : 0 ≤ l t := Real.sqrt_nonneg _
  have hpoint (t : ℝ) (_ : t ∈ Icc (0 : ℝ) (2*Real.pi)) :
      (1-C*r^2)*‖f' t‖^2 ≤ (l t)^2 := by
    have hcz : ‖c t‖ ≤ r := (norm_le_planeComplex _).trans (hcr t)
    have hczR : c t ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr (hcz.trans hrR)
    have hdiag : |diskGram g ψ (c t) (deriv c t) (deriv c t) -
        ((deriv c t).1*(deriv c t).1+(deriv c t).2*(deriv c t).2)| ≤
          (C*r^2)*‖deriv c t‖*‖deriv c t‖ := by
      apply (hm _ hczR _ _).trans
      gcongr
    have hlow := metric_speed_sq_lower (by positivity : 0 ≤ C*r^2) (deriv c t) hdiag
    have he := curve_coordinates_speed_sq ψ (hγ.contMDiffAt) (ht t)
    have hn : ‖mfderiv 𝓘(ℝ) I γ t 1‖ = l t := diskBoundary_speed hF t
    rw [hn] at he
    exact hlow.trans_eq he
  have hmetric : (1-C*r^2)*(∫ t in (0 : ℝ)..(2*Real.pi), ‖f' t‖)^2 ≤ L^2 :=
    integral_length_sq_of_metric_error hf' hl hln (by linarith) (by positivity) hpoint
  have hflat : 0 ≤ ∫ t in (0 : ℝ)..(2*Real.pi), ‖f' t‖ :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => norm_nonneg _)
  have hestimate := flux_estimate_of_quadratic_errors hL hflat hr
    (by positivity : 0 ≤ 4*Real.pi*(3*C)) hC hflux hmetric hsmallr
    (le_rfl : r ≤ 2*L)
  obtain ⟨δ, n, hδ, he⟩ := diskArea_mod_four_pi_connection cov hdim htor hmet hv hP φ ψ hD ht
  refine ⟨δ * radialFlux ρ f f', n, ?_, ?_⟩
  · rw [he, heρ]
    ring
  · rcases hδ with rfl | rfl
    · simpa only [one_mul] using hestimate
    · simpa only [neg_one_mul, abs_neg] using hestimate

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
