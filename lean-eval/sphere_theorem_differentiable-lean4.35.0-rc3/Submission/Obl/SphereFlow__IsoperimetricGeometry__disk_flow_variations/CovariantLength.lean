import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ChartConnectionSymmetry
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ChartMetricDifferential
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskLengthVariation

open Set Filter Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

set_option backward.isDefEq.respectTransparency false in
lemma fderiv_diskMetricForm_apply {p : ℝ × ℝ} (hp : p ∈ φ.source) (v a b : ℝ × ℝ) :
    (fderiv ℝ (diskMetricForm (I := I) RiemannianBundle.g φ) p v) a b =
      fderiv ℝ (fun q => diskGram (I := I) RiemannianBundle.g φ q a b) p v := by
  have hG := ((contDiffOn_partialChartMetricForm φ).contDiffAt
    (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have h := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const a p)).clm_apply
    (hasFDerivAt_const b p)
  have he : (fun q => diskMetricForm (I := I) RiemannianBundle.g φ q a b) =
      (fun q => diskGram (I := I) RiemannianBundle.g φ q a b) := by
    funext q
    exact diskMetricForm_apply _ _ _ _ _
  have h' := DFunLike.congr_fun h.fderiv v
  rw [he] at h'
  simpa using h'.symm

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

set_option backward.isDefEq.respectTransparency false in
theorem quadratic_speed_derivative_covariant (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov) {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (T : ℝ × ℝ) :
    (fderiv ℝ (diskMetricForm (I := I) RiemannianBundle.g φ) p (X p)) T T +
      2 * diskMetricForm (I := I) RiemannianBundle.g φ p (fderiv ℝ X p T) T =
    2 * inner ℝ
      (cov (planarChartField φ X) (φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p T))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p T) := by
  rw [fderiv_diskMetricForm_apply φ hp, fderiv_partialChartGram φ cov hmet hp,
    cov_partialChartField cov φ hp, chartConnectionTerm_symm cov φ htor hp (X p) T,
    cov_planarChartField cov φ hX hp T, inner_add_left, diskMetricForm_apply]
  change inner ℝ (chartConnectionTerm cov φ p T (X p))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p T) +
      inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p T) (chartConnectionTerm cov φ p T (X p)) +
      2 * inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (fderiv ℝ X p T))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p T) = _
  rw [real_inner_comm (chartConnectionTerm cov φ p T (X p))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p T)]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem quadraticLengthDerivativeDensity_zero_covariant (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov) {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X)
    (θ : ℝ) (hp : (Real.cos θ, Real.sin θ) ∈ φ.source) :
    quadraticLengthDerivativeDensity (I := I) RiemannianBundle.g (fun _ => 0) φ X θ =
      inner ℝ (cov (planarChartField φ X) (φ (Real.cos θ, Real.sin θ))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ)) /
      Real.sqrt (diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ)
        (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)) := by
  simp only [quadraticLengthDerivativeDensity, Function.comp_def, fderiv_const_apply,
    zero_apply, Real.exp_zero, mul_zero, zero_mul, zero_add, one_mul]
  rw [quadratic_speed_derivative_covariant φ cov htor hmet hX hp,
    diskMetricForm_apply]
  ring

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
