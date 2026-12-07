import Submission.Obl.Root.ConvexNormalizationContinuity
import Submission.Obl.Root.DensityLone
import Submission.Obl.Entropy__transport_covariance_completion.Entropy

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ContDiff Matrix.Norms.L2Operator

namespace Submission.Obl.Root

open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open HomotopyPotential InterpolationEntropy DensityLone

/-- The affine Gaussian-to-target homotopy has a continuous normalization
expectation whenever its smooth convex transports have common spectral bounds. -/
theorem normalization_expectation_of_affine_homotopy
    {m : ℕ} {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {V : EuclideanSpace ℝ (Fin m) → ℝ} (hV : Regular V)
    {θn : α → ℝ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hθn : ∀ n, θn n ∈ Icc (0 : ℝ) 1) (hθlim : Tendsto θn l (𝓝 θ))
    {Ln : α → EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hL : Tendsto (fun n => (Ln n : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m))) l (𝓝 (L : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m))))
    {bn : α → EuclideanSpace ℝ (Fin m)} {b₀ : EuclideanSpace ℝ (Fin m)}
    (hb₀ : Tendsto bn l (𝓝 b₀))
    {φ : α → EuclideanSpace ℝ (Fin m) → ℝ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ∀ n, ContDiff ℝ ∞ (φ n)) (hψ : ContDiff ℝ ∞ ψ)
    (hcφ : ∀ n, ConvexOn ℝ univ (φ n)) (hcψ : ConvexOn ℝ univ ψ)
    {a M : ℝ} {b : ℝ≥0} (ha : 0 < a)
    (hA : ∀ x, (coordinateJacobian (gradient ψ) x).PosDef)
    (hC : ∀ n x, (coordinateJacobian (gradient (φ n)) x).PosDef)
    (hAs : ∀ x, spectrum ℝ (coordinateJacobian (gradient ψ) x) ⊆ Icc a (b : ℝ))
    (hCs : ∀ n x, spectrum ℝ (coordinateJacobian (gradient (φ n)) x) ⊆ Icc a (b : ℝ))
    (hmean : ∀ n, ‖∫ x, gradient (φ n) x ∂stdGaussian (EuclideanSpace ℝ (Fin m))‖ ≤ M)
    (hmap : Measure.map (gradient ψ) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-affinePotential V θ L b₀ x))))
    (hmapn : ∀ n, Measure.map (gradient (φ n)) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal
        (Real.exp (-affinePotential V (θn n) (Ln n) (bn n) x)))) :
    Tendsto (fun n => ∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard
        (coordinateJacobian (gradient (φ n)) x) ∂stdGaussian (EuclideanSpace ℝ (Fin m))) l
      (𝓝 (∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard
        (coordinateJacobian (gradient ψ) x) ∂stdGaussian (EuclideanSpace ℝ (Fin m)))) := by
  have hgrad (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ ∞ χ) :
      ContDiff ℝ 2 (gradient χ) :=
    Submission.Obl.Entropy__transport_covariance_completion.contDiff_gradient hχ
      (WithTop.coe_le_coe.mpr (le_top : (3 : ENat) ≤ ⊤))
  have hi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (b' : EuclideanSpace ℝ (Fin m)) :
      Integrable (fun x => Real.exp (-affinePotential V t e b' x)) volume := by
    have hh := integrable_affineDensity e b' (regular_normalizedPotential hV ht).2.1
    change Integrable (fun x => affineDensity e b' (density (normalizedPotential V t)) x) volume at hh
    simpa only [affineDensity_eq_exp_potential, affinePotential] using hh
  have hcont (t : ℝ) (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (b' : EuclideanSpace ℝ (Fin m)) : Continuous (affinePotential V t e b') := by
    have hv := hV.1.1.continuous
    unfold affinePotential normalizedPotential potential
    fun_prop
  have hL1 := tendsto_affine_normalizedPotential_l1 hV hθ hθn hθlim hL hb₀
  simp only [affineDensity_eq_exp_potential] at hL1
  exact normalization_expectation_of_convex_transports ha
    (fun n => (hφ n).of_le (by norm_num)) (hψ.of_le (by norm_num)) hcφ hcψ
    (hgrad ψ hψ) (fun n => (hgrad (φ n) (hφ n)).of_le (by norm_num)) hA hC hAs hCs
    (hcont θ L b₀) (fun n => hcont (θn n) (Ln n) (bn n)) hmean
    (hi θ hθ L b₀) (fun n => hi (θn n) (hθn n) (Ln n) (bn n)) hL1
    (tendstoLocallyUniformly_affinePotential hV.1.1.continuous hV.2.1 hθ hθn hθlim hL hb₀)
    hmap hmapn

end Submission.Obl.Root
