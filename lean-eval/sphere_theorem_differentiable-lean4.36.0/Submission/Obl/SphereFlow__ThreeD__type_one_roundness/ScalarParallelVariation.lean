import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ParallelIndex
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ParallelTransport
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.LocalEndpointVariation

set_option maxSynthPendingDepth 4

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
open Set ParallelTransport
open scoped ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Smooth scalar multiples of a parallel field have a smooth coordinate
velocity, including at the ends of the closed interval. -/
theorem scalar_parallel_variation_data
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {U : Set F} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < G u v v)
    {y T e : ℝ → F} {a b : ℝ} {φ : ℝ → ℝ}
    (hyU : ∀ t ∈ Icc a b, y t ∈ U)
    (hy : ContDiffOn ℝ ∞ y (Icc a b)) (hT : ContDiffOn ℝ ∞ T (Icc a b))
    (he : ∀ t ∈ Icc a b,
      HasDerivWithinAt e (-christoffel G (y t) (T t) (e t)) (Icc a b) t)
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (fun t => φ t • e t) (Icc a b) ∧
    ContDiffOn ℝ ∞ (fun t => deriv φ t • e t +
      φ t • (-christoffel G (y t) (T t) (e t))) (Icc a b) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => φ s • e s)
      (deriv φ t • e t + φ t • (-christoffel G (y t) (T t) (e t)))
      (Icc a b) t := by
  have heC := parallel_contDiffOn hU hG hpos hyU hy hT he
  have hΓ : ContDiffOn ℝ ∞ (fun t => christoffel G (y t)) (Icc a b) :=
    (christoffel_contDiffOn hU hG hpos).comp hy (fun t ht => hyU t ht)
  have he'C := ((hΓ.clm_apply hT).clm_apply heC).neg
  refine ⟨hφ.contDiffOn.smul heC,
    ((contDiff_infty_iff_deriv.mp hφ).2.contDiffOn.smul heC).add
      (hφ.contDiffOn.smul he'C), ?_⟩
  intro t ht
  convert (((hφ.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt).smul (he t ht)
    using 1
  exact add_comm _ _

/-- Construct the energy variation of a scalar parallel field with a prescribed
right endpoint correction; all central jets and endpoint accelerations are explicit. -/
theorem exists_scalar_parallel_energy_variation
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {U : Set F} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < G u v v)
    {y T e β : ℝ → F} {a b : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    (hyU : ∀ t ∈ Icc a b, y t ∈ U)
    (hy : ContDiffOn ℝ ∞ y (Icc a b)) (hT : ContDiffOn ℝ ∞ T (Icc a b))
    (hy' : ∀ t ∈ Icc a b, HasDerivWithinAt y (T t) (Icc a b) t)
    (he : ∀ t ∈ Icc a b,
      HasDerivWithinAt e (-christoffel G (y t) (T t) (e t)) (Icc a b) t)
    (hφ : ContDiff ℝ ∞ φ)
    (hβ : ContDiffAt ℝ 2 β 0) (hβ0 : β 0 = 0) (hβd : deriv β 0 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ V : EnergyVariation U a b δ,
      V.p = endpointVariation a b y (fun t => φ t • e t) (fun _ => 0) β ∧
      V.p 0 = y ∧ V.q 0 = T ∧ V.v 0 = (fun t => φ t • e t) ∧
      V.w 0 = (fun t => deriv φ t • e t +
        φ t • (-christoffel G (y t) (T t) (e t))) ∧
      V.A 0 = (fun s => ((s - a) / (b - a)) • deriv (deriv β) 0) ∧
      V.A 0 a = 0 ∧ V.A 0 b = deriv (deriv β) 0 := by
  obtain ⟨hJ, hW, hJ'⟩ := scalar_parallel_variation_data hU hG hpos hyU hy hT he hφ
  exact exists_endpoint_energy_variation hU hab (hy.of_le (by simp))
    (hJ.of_le (by simp)) hT.continuousOn hW.continuousOn hy' hJ' hyU hβ hβ0 hβd

/-- The scalar comparison can be applied directly to the central jets of an
energy variation constructed from a parallel field. -/
theorem indexDensity_scalar_parallel_variation_le
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {Γ : F → F →L[ℝ] F →L[ℝ] F}
    {U : Set F} {a b δ t k : ℝ} (V : EnergyVariation U a b δ)
    {y T e : ℝ → F} {φ : ℝ → ℝ}
    (hp : V.p 0 = y) (hq : V.q 0 = T) (hv : V.v 0 = (fun s => φ s • e s))
    (hw : V.w 0 = (fun s => deriv φ s • e s + φ s • (-Γ (y s) (T s) (e s))))
    (hunit : G (y t) (e t) (e t) = 1)
    (hcurv : k ≤ G (y t)
      (coordinateCurvature (Γ (y t)) (fderiv ℝ Γ (y t)) (e t) (T t) (T t)) (e t)) :
    indexDensity G Γ (V.p 0) (V.q 0) (V.v 0) (V.w 0) t ≤
      deriv φ t ^ 2 - k * φ t ^ 2 := by
  rw [hp, hq, hv, hw]
  exact indexDensity_scalar_parallel_le rfl hunit hcurv

end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
