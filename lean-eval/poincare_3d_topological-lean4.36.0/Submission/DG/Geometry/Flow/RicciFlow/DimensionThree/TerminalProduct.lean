-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Green/Energy.lean, DifferentialGeometry/Analysis/Parabolic/Energy/Continuity.lean, DifferentialGeometry/Analysis/Parabolic/Energy/DirichletQuotient.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/HeatEnergy.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Backward/SurfaceHeat.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionTwo/TerminalRound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/TerminalProduct.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Integration.DivergenceTheorem.Green.Identities
import Submission.DG.Geometry.Operator.Gradient.NormSquared
import Submission.DG.Geometry.Operator.Laplacian.LeviCivitaIdentification
import Submission.DG.Analysis.Integration.Measure.Family.CompactSupportContinuity
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
import Submission.DG.Geometry.Metric.Family.JointSmoothness
import Submission.DG.Geometry.Metric.Family.Regularity.Pair
import Submission.DG.Geometry.Operator.Gradient.NormSquaredTime
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Submission.DG.Analysis.Calculus.Derivative.Right
import Submission.DG.Analysis.Integration.Measure.Family.LocalVariation
import Submission.DG.Geometry.Coordinates.Calculus.FixedBaseDerivative
import Submission.DG.Geometry.Curvature.DimensionTwo.RicciScalar
import Submission.DG.Geometry.Flow.RicciFlow.Equations.VolumeDensity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalVolumeVariation
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Metric.Family.Regularity.DifferentialOperator
import Submission.DG.Geometry.Operator.LaplacianRegularity
import Mathlib.MeasureTheory.Measure.OpenPos
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceMetricEvolution
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceEntropyDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Geometry.Curvature.Line
import Submission.DG.Geometry.Flow.RicciFlow.Solution.ProductFactor

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Green/Energy.lean ======
section


noncomputable section

open MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_normGradSqFun_eq_integral_neg_laplacian_mul
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hsupport : HasCompactSupport u) :
    (∫ x, normGradSqFun (I := I) g u x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, (-laplacian (I := I) (LeviCivita (I := I) g) g u x) * u x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    (I := I) g hu hu hsupport
  change (∫ x, normGradSqFun (I := I) g u x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
    -∫ x, u x * ΔG (I := I) g ⟨u, hu⟩ x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) at hgreen
  calc
    _ = -∫ x, u x * ΔG (I := I) g ⟨u, hu⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := hgreen
    _ = -∫ x, u x * laplacian (I := I) (LeviCivita (I := I) g) g u x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        congrArg (fun z => u x * z) (laplacian_levi_eq g hu x).symm
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by ring

end DifferentialGeometry.Integral.DivergenceTheorem
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Green/Energy.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Energy/Continuity.lean ======
section


noncomputable section

open Bundle MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem continuousOn_integral_sq_of_metricFamilySmoothOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {u : ℝ → M → ℝ}
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (D.carrier ×ˢ univ)) :
    ContinuousOn
      (fun t => ∫ x, u t x ^ 2 ∂riemannianVolumeMeasure I M (g t)) D.carrier := by
  exact continuousOn_integral_riemannianVolumeMeasure_of_compact_support
    g hg.chartGramMatrix_continuousOn_carrier (fun t x => u t x ^ 2)
    (hu.pow 2) isCompact_univ (fun _ _ _ hx => (hx (mem_univ _)).elim)

theorem continuousOn_integral_normGradSqFun_of_metricFamilySmoothOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ)) :
    ContinuousOn
      (fun t => ∫ x, normGradSqFun (g t) (u t) x
        ∂riemannianVolumeMeasure I M (g t)) D.regular := by
  have hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    exact (hg.metricCLMSmoothAt
      (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  have hgrad : ContinuousOn
      (fun p : ℝ × M => normGradSqFun (g p.1) (u p.1) p.2)
      (D.regular ×ˢ univ) :=
    (gradSq_joint g D.regular_isOpen
      (chartGramMatrix_joint_contMDiffOn g D.regular hmetric) u hu).continuousOn
  exact continuousOn_integral_riemannianVolumeMeasure_of_compact_support
    g (fun α i j => (hg.chartGramMatrix_continuousOn_carrier α i j).mono
      (prod_mono D.regular_subset Subset.rfl))
    (fun t x => normGradSqFun (g t) (u t) x) hgrad isCompact_univ
    (fun _ _ _ hx => (hx (mem_univ _)).elim)

namespace IsHeatPotOn

theorem continuousOn_integral_sq
    {D : RealTimeInterval} {G : MetricConnectionFamily (I := I) (M := M) ℝ}
    {V u : ℝ → M → ℝ} (hu : IsHeatPotOn D G V u)
    (hG : MetricFamilySmoothOn D G.metric) :
    ContinuousOn
      (fun t => ∫ x, u t x ^ 2 ∂riemannianVolumeMeasure I M (G.metric t))
      D.carrier :=
  continuousOn_integral_sq_of_metricFamilySmoothOn hG hu.jointCont

theorem continuousOn_integral_normGradSqFun
    {D : RealTimeInterval} {G : MetricConnectionFamily (I := I) (M := M) ℝ}
    {V u : ℝ → M → ℝ} (hu : IsHeatPotOn D G V u)
    (hG : MetricFamilySmoothOn D G.metric) :
    ContinuousOn
      (fun t => ∫ x, normGradSqFun (G.metric t) (u t) x
        ∂riemannianVolumeMeasure I M (G.metric t)) D.regular :=
  continuousOn_integral_normGradSqFun_of_metricFamilySmoothOn hG hu.jointSmooth

end IsHeatPotOn

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Energy/Continuity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Energy/DirichletQuotient.lean ======
section


noncomputable section
open scoped InnerProductSpace
namespace DifferentialGeometry.Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rayleigh_quotient_derivative_le_of_residual_bound
    (u z f : H) {A K C N e' d' : ℝ}
    (henergy : 0 < ‖u‖ ^ 2) (hdirichlet : 0 ≤ ⟪z, u⟫_ℝ)
    (hf : ‖f‖ ≤ A * ‖u‖)
    (hC : C ≤ K * ‖u‖ ^ 2)
    (hN : N = ⟪z, u⟫_ℝ / ‖u‖ ^ 2)
    (he : e' = -2 * ⟪z, u⟫_ℝ + 2 * ⟪u, f⟫_ℝ - C)
    (hd : d' = -2 * ‖z‖ ^ 2 + 2 * ⟪z, f⟫_ℝ) :
    (d' * ‖u‖ ^ 2 - ⟪z, u⟫_ℝ * e') / (‖u‖ ^ 2) ^ 2 ≤
      K * N + A ^ 2 / 2 := by
  have hNpos : 0 ≤ N := hN ▸ div_nonneg hdirichlet henergy.le
  have hNE : N * ‖u‖ ^ 2 = ⟪z, u⟫_ℝ := by
    rw [hN,div_mul_cancel₀ _ henergy.ne']
  have hsq : ‖z - N • u‖ ^ 2 = ‖z‖ ^ 2 - 2 * N * ⟪z, u⟫_ℝ + N ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hinn : ⟪z - N • u, f⟫_ℝ = ⟪z, f⟫_ℝ - N * ⟪u, f⟫_ℝ := by
    rw [inner_sub_left,real_inner_smul_left]
  have hyoung : -2 * ‖z - N • u‖ ^ 2 + 2 * ⟪z - N • u, f⟫_ℝ ≤ ‖f‖ ^ 2 / 2 := by
    have hsqnon : 0 ≤ (2 * ‖z - N • u‖ - ‖f‖) ^ 2 := sq_nonneg _
    have hnorm : 0 ≤ ‖z - N • u‖ := norm_nonneg _
    have hfnon : 0 ≤ ‖f‖ := norm_nonneg _
    nlinarith [real_inner_le_norm (z - N • u) f]
  have hfsq : ‖f‖ ^ 2 ≤ A ^ 2 * ‖u‖ ^ 2 := by
    nlinarith [norm_nonneg f, norm_nonneg u]
  have hNC : N * C ≤ K * N * ‖u‖ ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hC hNpos
    nlinarith
  have hbound : -2 * ‖z - N • u‖ ^ 2 + 2 * ⟪z - N • u, f⟫_ℝ + N * C ≤
      (K * N + A ^ 2 / 2) * ‖u‖ ^ 2 := by
    nlinarith
  have hnum : d' - N * e' =
      -2 * ‖z - N • u‖ ^ 2 + 2 * ⟪z - N • u, f⟫_ℝ + N * C := by
    rw [he,hd,hsq,hinn,← hNE]
    ring
  have hrat : (d' * ‖u‖ ^ 2 - ⟪z, u⟫_ℝ * e') / (‖u‖ ^ 2) ^ 2 =
      (d' - N * e') / ‖u‖ ^ 2 := by
    rw [← hNE]
    field_simp [henergy.ne']
  rw [hrat,hnum]
  exact (div_le_iff₀ henergy).mpr hbound

end DifferentialGeometry.Analysis

noncomputable section
open scoped InnerProductSpace
namespace DifferentialGeometry.Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem hasDerivAt_dirichlet_quotient_le
    (u z f : H) {energy dirichlet : ℝ → ℝ} {t A K C : ℝ}
    (henergy : energy t = ‖u‖ ^ 2) (hpositive : 0 < energy t)
    (hdirichlet : dirichlet t = ⟪z, u⟫_ℝ) (hdirichlet_nonneg : 0 ≤ dirichlet t)
    (hE : HasDerivAt energy (-2 * dirichlet t + 2 * ⟪u, f⟫_ℝ - C) t)
    (hD : HasDerivAt dirichlet (-2 * ‖z‖ ^ 2 + 2 * ⟪z, f⟫_ℝ) t)
    (hf : ‖f‖ ≤ A * ‖u‖) (hC : C ≤ K * energy t) :
    ∃ N' : ℝ, HasDerivAt (fun s => dirichlet s / energy s) N' t ∧
      N' ≤ K * (dirichlet t / energy t) + A ^ 2 / 2 := by
  let value := ((-2 * ‖z‖ ^ 2 + 2 * ⟪z, f⟫_ℝ) * energy t -
    dirichlet t * (-2 * dirichlet t + 2 * ⟪u, f⟫_ℝ - C)) / (energy t) ^ 2
  refine ⟨value, ?_, ?_⟩
  · exact hD.fun_div hE hpositive.ne'
  · dsimp only [value]
    rw [henergy] at hpositive hC ⊢
    rw [hdirichlet] at hdirichlet_nonneg ⊢
    exact rayleigh_quotient_derivative_le_of_residual_bound u z f hpositive
      hdirichlet_nonneg hf hC rfl rfl rfl

end DifferentialGeometry.Analysis


noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace DifferentialGeometry.Analysis

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private theorem norm_toLp_sq_eq_integral (u : C(X, ℝ)) :
    ‖u.toLp 2 μ ℝ‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp]
  simp only [conj_trivial,← pow_two]

theorem dirichlet_quotient_derivative_le_of_integrals
    (u z f R : C(X, ℝ)) {energy dirichlet : ℝ → ℝ} {t A K : ℝ}
    (henergy : energy t = ∫ x, (u x) ^ 2 ∂μ) (hpositive : 0 < energy t)
    (hdirichlet : dirichlet t = ∫ x, z x * u x ∂μ) (hDnonneg : 0 ≤ dirichlet t)
    (hE : HasDerivAt energy (-2 * dirichlet t + 2 * (∫ x, u x * f x ∂μ) -
      ∫ x, R x * (u x) ^ 2 ∂μ) t)
    (hD : HasDerivAt dirichlet (-2 * (∫ x, (z x) ^ 2 ∂μ) + 2 * (∫ x, z x * f x ∂μ)) t)
    (hA : 0 ≤ A) (hresidual : ∀ x, |f x| ≤ A * |u x|)
    (hR : ∀ x, R x ≤ K) :
    ∃ N' : ℝ, HasDerivAt (fun s => dirichlet s / energy s) N' t ∧
      N' ≤ K * (dirichlet t / energy t) + A ^ 2 / 2 := by
  have hinner (v w : C(X, ℝ)) : ⟪v.toLp 2 μ ℝ, w.toLp 2 μ ℝ⟫_ℝ = ∫ x, v x * w x ∂μ := by
    rw [ContinuousMap.inner_toLp]
    simp only [conj_trivial,mul_comm]
  have hres : ‖f.toLp 2 μ ℝ‖ ≤ A * ‖u.toLp 2 μ ℝ‖ := by
    have hsq : ‖f.toLp 2 μ ℝ‖ ^ 2 ≤ A ^ 2 * ‖u.toLp 2 μ ℝ‖ ^ 2 := by
      rw [norm_toLp_sq_eq_integral,norm_toLp_sq_eq_integral,← integral_const_mul]
      apply integral_mono
      · exact (f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact (continuous_const.mul (u.continuous.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · intro x
        have hh := hresidual x
        have hh2 := mul_le_mul hh hh (abs_nonneg (f x)) (mul_nonneg hA (abs_nonneg (u x)))
        calc
          (f x) ^ 2 = |f x| * |f x| := by rw [← pow_two,sq_abs]
          _ ≤ A * |u x| * (A * |u x|) := hh2
          _ = A ^ 2 * (u x) ^ 2 := by nlinarith [sq_abs (u x)]
    have hnn : 0 ≤ A * ‖u.toLp 2 μ ℝ‖ := mul_nonneg hA (norm_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) hnn).mp
    simpa only [mul_pow] using hsq
  have hC : (∫ x, R x * (u x) ^ 2 ∂μ) ≤ K * energy t := by
    rw [henergy,← integral_const_mul]
    apply integral_mono
    · exact (R.continuous.mul (u.continuous.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.mul (u.continuous.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · intro x
      exact mul_le_mul_of_nonneg_right (hR x) (sq_nonneg _)
  apply hasDerivAt_dirichlet_quotient_le (u.toLp 2 μ ℝ) (z.toLp 2 μ ℝ) (f.toLp 2 μ ℝ)
    (henergy.trans (norm_toLp_sq_eq_integral μ u).symm) hpositive
    (hdirichlet.trans (hinner z u).symm) hDnonneg
  · simpa only [hinner] using hE
  · simpa only [norm_toLp_sq_eq_integral,hinner] using hD
  · exact hres
  · exact hC

end DifferentialGeometry.Analysis

noncomputable section
open MeasureTheory
namespace DifferentialGeometry.Analysis
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem heat_energy_derivative_lower_bound
    (u V R : C(X, ℝ)) {energy dirichlet energy' A K : ℝ}
    (henergy : energy = ∫ x, (u x) ^ 2 ∂μ) (hpositive : 0 < energy)
    (hderiv : energy' = -2 * dirichlet + ∫ x, (2 * V x - R x) * (u x) ^ 2 ∂μ)
    (hV : ∀ x, -A ≤ V x) (hR : ∀ x, R x ≤ K) :
    -(2 * (dirichlet / energy) + (2 * A + K)) * energy ≤ energy' := by
  have hIntegral : -(2 * A + K) * energy ≤
      ∫ x, (2 * V x - R x) * (u x) ^ 2 ∂μ := by
    rw [henergy,← integral_const_mul]
    apply integral_mono
    · exact (continuous_const.mul (u.continuous.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (((continuous_const.mul V.continuous).sub R.continuous).mul
        (u.continuous.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · intro x
      exact mul_le_mul_of_nonneg_right (by linarith [hV x,hR x]) (sq_nonneg _)
  rw [hderiv]
  have hquot : dirichlet / energy * energy = dirichlet := div_mul_cancel₀ _ hpositive.ne'
  nlinarith

end DifferentialGeometry.Analysis


noncomputable section
open MeasureTheory
namespace DifferentialGeometry.Analysis

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem integral_frequency_differential_bounds
    (u z V R : C(X, ℝ)) {energy dirichlet : ℝ → ℝ} {t A K : ℝ}
    (henergy : energy t = ∫ x, (u x) ^ 2 ∂μ) (hpositive : 0 < energy t)
    (hdirichlet : dirichlet t = ∫ x, z x * u x ∂μ) (hDnonneg : 0 ≤ dirichlet t)
    (hE : HasDerivAt energy (-2 * dirichlet t + ∫ x, (2 * V x - R x) * (u x) ^ 2 ∂μ) t)
    (hD : HasDerivAt dirichlet (-2 * (∫ x, (z x) ^ 2 ∂μ) +
      2 * (∫ x, z x * (V x * u x) ∂μ)) t)
    (hA : 0 ≤ A) (hV : ∀ x, |V x| ≤ A) (hR : ∀ x, R x ≤ K) :
    (deriv dirichlet t * energy t - dirichlet t * deriv energy t) / (energy t) ^ 2 ≤
      K * (dirichlet t / energy t) + A ^ 2 / 2 ∧
    -(2 * (dirichlet t / energy t) + (2 * A + K)) * energy t ≤ deriv energy t := by
  let f : C(X, ℝ) := V * u
  have hpotential : (∫ x, (2 * V x - R x) * (u x) ^ 2 ∂μ) =
      2 * (∫ x, u x * f x ∂μ) - ∫ x, R x * (u x) ^ 2 ∂μ := by
    have hfun : (fun x => (2 * V x - R x) * (u x) ^ 2) =
        (fun x => 2 * (u x * f x) - R x * (u x) ^ 2) := by
      funext x
      simp only [f,ContinuousMap.mul_apply]
      ring
    rw [hfun,integral_sub,integral_const_mul]
    · exact (continuous_const.mul (u.continuous.mul f.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (R.continuous.mul (u.continuous.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hE' : HasDerivAt energy (-2 * dirichlet t + 2 * (∫ x, u x * f x ∂μ) -
      ∫ x, R x * (u x) ^ 2 ∂μ) t := by
    rw [hpotential] at hE
    convert hE using 1
    ring
  obtain ⟨N',hN,hNbound⟩ := dirichlet_quotient_derivative_le_of_integrals μ u z f R
    henergy hpositive hdirichlet hDnonneg hE' hD hA
    (fun x => by
      change |V x * u x| ≤ A * |u x|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hV x) (abs_nonneg _)) hR
  have hquot := (hD.fun_div hE hpositive.ne').deriv
  rw [hN.deriv] at hquot
  constructor
  · rw [hE.deriv,hD.deriv]
    exact hquot ▸ hNbound
  · exact heat_energy_derivative_lower_bound μ u V R henergy hpositive hE.deriv
      (fun x => (abs_le.mp (hV x)).1) hR

end DifferentialGeometry.Analysis


open Set
namespace DifferentialGeometry.Analysis

theorem exists_first_zero_of_nonneg_on_interval
    {energy : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn energy (Icc a b))
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ energy t)
    (hpositive : 0 < energy a) (hzero : energy b = 0) :
    ∃ c ∈ Ioc a b, energy c = 0 ∧ ∀ t ∈ Ico a c, 0 < energy t := by
  let Z := {t ∈ Icc a b | energy t = 0}
  have hZ : IsCompact Z := by
    have hc := hcont.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
    convert hc using 1
    ext t
    simp only [Z,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_Iic]
    exact and_congr_right fun ht => ⟨fun h => h.le,fun h => le_antisymm h (hnonneg t ht)⟩
  have hZn : Z.Nonempty := ⟨b,⟨hab.le,le_rfl⟩,hzero⟩
  obtain ⟨c,hc,hmin⟩ := hZ.exists_isMinOn hZn continuousOn_id
  have hac : a < c := by
    have hh : a ≤ c := hc.1.1
    rcases hh.eq_or_lt with h | h
    · have hz : energy a = 0 := h ▸ hc.2
      linarith
    · exact h
  refine ⟨c,⟨hac,hc.1.2⟩,hc.2,?_⟩
  intro t ht
  have hti : t ∈ Icc a b := ⟨ht.1,ht.2.le.trans hc.1.2⟩
  have hnn := hnonneg t hti
  by_contra hnot
  have hz : energy t = 0 := le_antisymm (not_lt.mp hnot) hnn
  have hct : c ≤ t := hmin ⟨hti,hz⟩
  exact (not_le.mpr ht.2) hct

end DifferentialGeometry.Analysis


noncomputable section
open Set Filter
open scoped Topology
namespace DifferentialGeometry.Analysis

private theorem le_exp_mul_of_deriv_le_mul
    {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b, f' t ≤ C * f t) :
    f b ≤ Real.exp (C * (b - a)) * f a := by
  have h := DifferentialGeometry.exp_neg_intervalIntegral_mul_le_of_deriv_add_mul_nonneg hab
    hf.neg (a := fun _ => -C) continuousOn_const
    (fun t ht => (hd t ht).neg) (fun t ht => by have hh := hbound t ht; dsimp; linarith)
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_neg,neg_neg] at h
  simpa only [Pi.neg_apply,mul_neg,neg_mul,neg_le_neg_iff,mul_comm] using h

theorem terminal_positive_of_dirichlet_quotient_bounds
    {energy frequency energy' frequency' : ℝ → ℝ} {a b K B C : ℝ}
    (hab : a < b) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (henergy : ContinuousOn energy (Icc a b))
    (hfrequency : ContinuousOn frequency (Ico a b))
    (hpositive : ∀ t ∈ Ico a b, 0 < energy t)
    (hnonneg : ∀ t ∈ Ico a b, 0 ≤ frequency t)
    (hE : ∀ t ∈ Ioo a b, HasDerivAt energy (energy' t) t)
    (hN : ∀ t ∈ Ioo a b, HasDerivAt frequency (frequency' t) t)
    (hNbound : ∀ t ∈ Ioo a b, frequency' t ≤ K * frequency t + B)
    (hEbound : ∀ t ∈ Ioo a b, -(2 * frequency t + C) * energy t ≤ energy' t) :
    0 < energy b := by
  let bound := (frequency a + 1) * Real.exp ((K + B) * (b - a))
  have hfreqA : 0 ≤ frequency a := hnonneg a ⟨le_rfl,hab⟩
  have hfreq (t : ℝ) (ht : t ∈ Ico a b) : frequency t ≤ bound := by
    rcases ht.1.eq_or_lt with rfl | hat
    · have hExp : 1 ≤ Real.exp ((K + B) * (b - a)) :=
        Real.one_le_exp_iff.mpr (mul_nonneg (add_nonneg hK hB) (sub_pos.mpr hab).le)
      dsimp [bound]
      nlinarith
    · have hncont : ContinuousOn (fun s => frequency s + 1) (Icc a t) :=
        (hfrequency.mono (t := Icc a t) fun s hs => ⟨hs.1,hs.2.trans_lt ht.2⟩).add continuousOn_const
      have hfreq' := le_exp_mul_of_deriv_le_mul hat hncont
        (fun s hs => (hN s ⟨hs.1,hs.2.trans ht.2⟩).add_const 1)
        (C := K + B) (fun s hs => by
          have hn := hNbound s ⟨hs.1,hs.2.trans ht.2⟩
          have hnn := hnonneg s ⟨hs.1.le,hs.2.trans ht.2⟩
          nlinarith)
      have hExp : Real.exp ((K + B) * (t - a)) ≤ Real.exp ((K + B) * (b - a)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le a) (add_nonneg hK hB))
      have hh := mul_le_mul_of_nonneg_right hExp (by linarith : 0 ≤ frequency a + 1)
      dsimp [bound]
      nlinarith
  have hlower (t : ℝ) (ht : t ∈ Ioo a b) :
      Real.exp (-(2 * bound + C) * (t - a)) * energy a ≤ energy t := by
    have hh := DifferentialGeometry.exp_neg_intervalIntegral_mul_le_of_deriv_add_mul_nonneg ht.1
      (henergy.mono (Icc_subset_Icc_right ht.2.le))
      (a := fun _ => 2 * bound + C) continuousOn_const
      (fun s hs => hE s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun s hs => by
        have hne := hEbound s ⟨hs.1,hs.2.trans ht.2⟩
        have hf := hfreq s ⟨hs.1.le,hs.2.trans ht.2⟩
        have he := (hpositive s ⟨hs.1.le,hs.2.trans ht.2⟩).le
        nlinarith)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,neg_mul,mul_neg,mul_comm] using hh
  have hlim : Real.exp (-(2 * bound + C) * (b - a)) * energy a ≤ energy b := by
    apply le_of_tendsto_of_tendsto
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((henergy b ⟨hab.le,le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hab))
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact hlower t ht
  exact (mul_pos (Real.exp_pos _) (hpositive a ⟨le_rfl,hab⟩)).trans_le hlim

end DifferentialGeometry.Analysis


noncomputable section
open Set
namespace DifferentialGeometry.Analysis

theorem eq_zero_of_terminal_zero_of_dirichlet_quotient_bounds
    {energy dirichlet energy' dirichlet' : ℝ → ℝ} {a b K B C : ℝ}
    (hab : a < b) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (henergy : ContinuousOn energy (Icc a b))
    (hdirichlet : ContinuousOn dirichlet (Ioo a b))
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ energy t)
    (hdnonneg : ∀ t ∈ Icc a b, 0 ≤ dirichlet t)
    (hE : ∀ t ∈ Ioo a b, HasDerivAt energy (energy' t) t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt dirichlet (dirichlet' t) t)
    (hNbound : ∀ t ∈ Ioo a b, 0 < energy t →
      (dirichlet' t * energy t - dirichlet t * energy' t) / (energy t) ^ 2 ≤
        K * (dirichlet t / energy t) + B)
    (hEbound : ∀ t ∈ Ioo a b, 0 < energy t →
      -(2 * (dirichlet t / energy t) + C) * energy t ≤ energy' t)
    (hterminal : energy b = 0) :
    ∀ t ∈ Icc a b, energy t = 0 := by
  have hzero (t : ℝ) (ht : t ∈ Ioo a b) : energy t = 0 := by
    by_contra hne
    have hp : 0 < energy t := lt_of_le_of_ne (hnonneg t (Ioo_subset_Icc_self ht)) (Ne.symm hne)
    obtain ⟨c,hc,hcz,hpos⟩ := exists_first_zero_of_nonneg_on_interval ht.2
      (henergy.mono (Icc_subset_Icc_left ht.1.le))
      (fun s hs => hnonneg s ⟨ht.1.le.trans hs.1,hs.2⟩) hp hterminal
    let N := fun s => dirichlet s / energy s
    let N' := fun s => (dirichlet' s * energy s - dirichlet s * energy' s) / (energy s)^2
    have hsub : Icc t c ⊆ Icc a b := fun s hs => ⟨ht.1.le.trans hs.1,hs.2.trans hc.2⟩
    have hsubopen : Ioo t c ⊆ Ioo a b := fun s hs => ⟨ht.1.trans hs.1,hs.2.trans_le hc.2⟩
    have hNcont : ContinuousOn N (Ico t c) :=
      (hdirichlet.mono (t := Ico t c) (fun s hs => ⟨ht.1.trans_le hs.1,hs.2.trans_le hc.2⟩)).div
        ((henergy.mono hsub).mono Ico_subset_Icc_self) (fun s hs => (hpos s hs).ne')
    have hnpos : ∀ s ∈ Ico t c, 0 ≤ N s := fun s hs =>
      div_nonneg (hdnonneg s (hsub (Ico_subset_Icc_self hs))) (hpos s hs).le
    have hNd : ∀ s ∈ Ioo t c, HasDerivAt N (N' s) s := fun s hs =>
      (hD s (hsubopen hs)).fun_div (hE s (hsubopen hs)) (hpos s ⟨hs.1.le,hs.2⟩).ne'
    have hpositive := terminal_positive_of_dirichlet_quotient_bounds hc.1 hK hB
      (henergy.mono hsub) hNcont hpos hnpos
      (fun s hs => hE s (hsubopen hs)) hNd
      (fun s hs => hNbound s (hsubopen hs) (hpos s ⟨hs.1.le,hs.2⟩))
      (fun s hs => hEbound s (hsubopen hs) (hpos s ⟨hs.1.le,hs.2⟩))
    exact (ne_of_gt hpositive) hcz
  have hEq : Set.EqOn energy (fun _ => 0) (Ioo a b) := fun s hs => hzero s hs
  exact hEq.of_subset_closure henergy continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne])

end DifferentialGeometry.Analysis
end
end
end
end
end
end
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Energy/DirichletQuotient.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/HeatEnergy.lean ======
section



set_option autoImplicit false

noncomputable section

open Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
  (compact_ricciFlow_volumeVariation_on_regular)
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.SolutionOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

theorem hasDerivAt_integral_sq_of_heat_potential
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {V u : ℝ → M → ℝ} (hu : IsHeatPotOn D (flowG S) V u)
    {t : ℝ} (ht : t ∈ D.regular) (hV : Continuous (V t)) :
    HasDerivAt
      (fun s : ℝ => ∫ x, (u s x) ^ 2
        ∂riemannianVolumeMeasure I M (S.family.metric s))
      (-2 * (∫ x, normGradSqFun (S.family.metric t) (u t) x
          ∂riemannianVolumeMeasure I M (S.family.metric t)) +
        ∫ x, (2 * V t x - S.scalar t x) * (u t x) ^ 2
          ∂riemannianVolumeMeasure I M (S.family.metric t)) t := by
  let g := S.family.metric t
  let μ := riemannianVolumeMeasure I M g
  let volumeFinite : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hut := hu.sliceSmooth t (D.regular_subset ht)
  let U : C^∞⟮I, M; ℝ⟯ := ⟨u t, hut⟩
  have hRcont : Continuous (S.scalar t) := (metricScalar_smooth g).continuous
  have hULint : Integrable (fun x : M => u t x * ΔG g U x) μ :=
    (hut.continuous.mul (Δ_g_contMDiff g U).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpotentialInt : Integrable
      (fun x : M => (2 * V t x - S.scalar t x) * (u t x) ^ 2) μ :=
    (((continuous_const.mul hV).sub hRcont).mul
      (hut.continuous.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hGreen : (∫ x, u t x * ΔG g U x ∂μ) =
      -(∫ x, normGradSqFun g (u t) x ∂μ) := by
    have h := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
      g hut hut (HasCompactSupport.of_compactSpace _)
    change (∫ x, normGradSqFun g (u t) x ∂μ) =
      -(∫ x, u t x * ΔG g U x ∂μ) at h
    linarith
  have hpoint : ∀ x : M,
      deriv (fun s : ℝ => (u s x) ^ 2) t - S.scalar t x * (u t x) ^ 2 =
        2 * (u t x * ΔG g U x) + (2 * V t x - S.scalar t x) * (u t x) ^ 2 := by
    intro x
    have hd := (hu.equation t ht x).fun_pow 2
    rw [hd.deriv, laplacianAt_eq_delta (flowG S) t hut rfl x]
    change (2 : ℝ) * (u t x) ^ (2 - 1) *
        (ΔG g U x + V t x * u t x) - S.scalar t x * (u t x) ^ 2 = _
    ring
  have hv := compact_ricciFlow_volumeVariation_on_regular S hS
    (fun s x => (u s x) ^ 2) ((hu.jointSmooth.pow 2).of_le (by decide)) ht
  refine hv.congr_deriv ?_
  change (∫ x, deriv (fun s : ℝ => (u s x) ^ 2) t -
      S.scalar t x * (u t x) ^ 2 ∂μ) = _
  calc
    (∫ x, deriv (fun s : ℝ => (u s x) ^ 2) t -
        S.scalar t x * (u t x) ^ 2 ∂μ) =
        ∫ x, 2 * (u t x * ΔG g U x) +
          (2 * V t x - S.scalar t x) * (u t x) ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall hpoint)
    _ = _ := by
      rw [integral_add (hULint.const_mul 2) hpotentialInt, integral_const_mul, hGreen]
      ring

end DifferentialGeometry.PDE.RicciFlow.SolutionOn


noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem hasDerivAt_integral_normGradSqFun_of_finrank_eq_two
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 2)
    {u : ℝ → M → ℝ} {ut : M → ℝ} {t : ℝ} (ht : t ∈ D.regular)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hut : ContMDiff I 𝓘(ℝ, ℝ) ∞ ut)
    (htime : ∀ x, HasDerivAt (fun s => u s x) (ut x) t) :
    HasDerivAt
      (fun s => ∫ x, normGradSqFun (I := I) (S.family.metric s) (u s) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric s)))
      (-2 * ∫ x, ut x * laplacian (I := I)
          (LeviCivita (I := I) (S.family.metric t)) (S.family.metric t) (u t) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t))) t := by
  have hslice (s : ℝ) (hs : s ∈ D.regular) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) := by
    intro x
    exact (hu.contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩)).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)
  have hswap := DifferentialGeometry.fixedBaseOnRegularity_of_timeDerivWithin
    (I := I) (timeSet := D.regular) (regularSet := {t}) (u := (univ : Set M))
    (F := u) (Ft := fun _ => ut)
    (by intro s hs; rcases mem_singleton_iff.mp hs with rfl; exact ht)
    (by intro s hs; rcases mem_singleton_iff.mp hs with rfl
        exact D.regular_isOpen.mem_nhds ht)
    (by
      intro s hs x _
      rcases mem_singleton_iff.mp hs with rfl
      exact (hu.contMDiffAt
        ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun s hs x _ => (hslice s hs).mdifferentiable (by simp) x)
    (fun _ _ x _ => hut.mdifferentiable (by simp) x)
    (by intro s hs x; rcases mem_singleton_iff.mp hs with rfl
        exact (htime x).hasDerivWithinAt)
  have hgram := fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
    (Set.Subset.rfl) α i j
  have hgrad := gradSq_joint (I := I) S.family.metric D.regular_isOpen hgram u hu
  have hfirst := first_var_joint (I := I) (M := M)
    (f := fun s x => (S.family.metric s).inner x
      (gradientFun (I := I) (S.family.metric s) (u s) x)
      (gradientFun (I := I) (S.family.metric s) (u s) x))
    D.regular_isOpen ht hgram hgrad
  change HasDerivAt
    (fun s => ∫ x, normGradSqFun (I := I) (S.family.metric s) (u s) x
      ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric s))) _ t at hfirst
  have hpde (x : M) (v w : TangentSpace I x) :
      HasDerivAt (fun s => (S.family.metric s).inner x v w)
        (-2 * ricciTensor (I := I) (S.family.metric t) x v w) t := by
    have h := metricDerivAt S hS ⟨t, ht⟩ x v w
    change HasDerivAt _
      (-2 * metricRicciAt (I := I) (S.family.metric t) x (vec2 v w)) t at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using h
  have htrace := traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow
    (I := I) S.family.metric hpde
  refine hfirst.congr_deriv ?_
  calc
    _ = ∫ x, 2 * (S.family.metric t).inner x
        (gradientFun (I := I) (S.family.metric t) ut x)
        (gradientFun (I := I) (S.family.metric t) (u t) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      have hdf (v : TangentSpace I x) :
          HasDerivAt (fun s => mvfderiv (I := I) (u s) x v)
            (mvfderiv (I := I) ut x v) t :=
        (hswap t (mem_singleton t) x (mem_univ x) v).hasDerivAt
          (D.regular_isOpen.mem_nhds ht)
      have hnorm := normGradSq_time (I := I) S.family.metric u ut (S.ricciAt t x)
        (metricDerivAt S hS ⟨t, ht⟩ x) hdf
      rw [hnorm.deriv, htrace x]
      change 2 * metricRicciAt (I := I) (S.family.metric t) x
          (fun a : Fin 2 => if a = 0 then _ else _) + _ + _ = _
      rw [metricRicciAt_eq_half_metricScalarAt_smul_metric_of_finrank_eq_two
        (S.family.metric t) hdim x, Tensor0SSpace.smul_apply, metricTensor0S_apply]
      simp only [ite_self, smul_eq_mul]
      ring
    _ = 2 * ∫ x, (S.family.metric t).inner x
        (gradientFun (I := I) (S.family.metric t) ut x)
        (gradientFun (I := I) (S.family.metric t) (u t) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t)) :=
      integral_const_mul _ _
    _ = _ := by
      have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
        (I := I) (S.family.metric t) hut (hslice t ht) (HasCompactSupport.of_compactSpace _)
      change (∫ x, (S.family.metric t).inner x
          (gradientFun (I := I) (S.family.metric t) ut x)
          (gradientFun (I := I) (S.family.metric t) (u t) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t))) =
        -∫ x, ut x * ΔG (I := I) (S.family.metric t) ⟨u t, hslice t ht⟩ x
          ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t)) at hgreen
      rw [hgreen]
      simp_rw [laplacian_levi_eq (S.family.metric t) (hslice t ht)]
      ring

end DifferentialGeometry.PDE.RicciFlow


noncomputable section

open MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem hasDerivAt_integral_normGradSqFun_of_isHeatPotOn_of_finrank_eq_two
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 2)
    {V u : ℝ → M → ℝ} (hu : IsHeatPotOn D (flowG S) V u)
    {t : ℝ} (ht : t ∈ D.regular)
    (hV : ContMDiff I 𝓘(ℝ, ℝ) ∞ (V t)) :
    HasDerivAt
      (fun s => ∫ x, normGradSqFun (I := I) (S.family.metric s) (u s) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric s)))
      (-2 * (∫ x, (laplacian (I := I)
          (LeviCivita (I := I) (S.family.metric t)) (S.family.metric t) (u t) x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t))) -
        2 * ∫ x, V t x * u t x * laplacian (I := I)
          (LeviCivita (I := I) (S.family.metric t)) (S.family.metric t) (u t) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t))) t := by
  let L : M → ℝ := laplacian (I := I)
    (LeviCivita (I := I) (S.family.metric t)) (S.family.metric t) (u t)
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) (S.family.metric t)
  have husmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.sliceSmooth t (D.regular_subset ht)
  have hL : ContMDiff I 𝓘(ℝ, ℝ) ∞ L :=
    contMDiff_laplacian_leviCivita (S.family.metric t) husmooth
  have hut : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => L x + V t x * u t x) :=
    hL.add (hV.mul husmooth)
  have htime (x : M) :
      HasDerivAt (fun s => u s x) (L x + V t x * u t x) t :=
    hu.equation t ht x
  have hLL : Integrable (fun x => (L x) ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (S.family.metric t) (hL.continuous.pow 2) (HasCompactSupport.of_compactSpace _)
  have hVuL : Integrable (fun x => V t x * u t x * L x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (S.family.metric t) ((hV.continuous.mul husmooth.continuous).mul hL.continuous)
      (HasCompactSupport.of_compactSpace _)
  have hsplit : (∫ x, (L x + V t x * u t x) * L x ∂μ) =
      (∫ x, (L x) ^ 2 ∂μ) + ∫ x, V t x * u t x * L x ∂μ := by
    calc
      _ = ∫ x, (L x) ^ 2 + V t x * u t x * L x ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
      _ = _ := integral_add hLL hVuL
  refine (hasDerivAt_integral_normGradSqFun_of_finrank_eq_two S hS hdim ht
    hu.jointSmooth hut htime).congr_deriv ?_
  change -2 * (∫ x, (L x + V t x * u t x) * L x ∂μ) =
    -2 * (∫ x, (L x) ^ 2 ∂μ) - 2 * ∫ x, V t x * u t x * L x ∂μ
  rw [hsplit]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/HeatEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Backward/SurfaceHeat.lean ======
section


noncomputable section
open Set MeasureTheory Filter
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem heat_potential_eq_zero_of_terminal_eq_zero_on_surface
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 2) {V u : ℝ → M → ℝ}
    (hu : IsHeatPotOn D (flowG S) V u)
    {a b : ℝ} (hab : a < b) (hcar : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular)
    (hV : ContinuousOn (fun p : ℝ × M => V p.1 p.2) (Icc a b ×ˢ univ))
    (hVsmooth : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (V t))
    (hterminal : ∀ x, u b x = 0) : ∀ t ∈ Icc a b, ∀ x, u t x = 0 := by
  let μ := fun t => riemannianVolumeMeasure I M (S.family.metric t)
  let energy := fun t => ∫ x, (u t x) ^ 2 ∂μ t
  let dirichlet := fun t => ∫ x, normGradSqFun (S.family.metric t) (u t) x ∂μ t
  have hEcont : ContinuousOn energy (Icc a b) :=
    (hu.continuousOn_integral_sq hS.smoothMetric).mono hcar
  have hDcont : ContinuousOn dirichlet (Ioo a b) :=
    (hu.continuousOn_integral_normGradSqFun hS.smoothMetric).mono hreg
  obtain ⟨Av,hAv⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image hV.norm
  let A := max Av 0
  have hA : 0 ≤ A := le_max_right _ _
  have hAbound (t : ℝ) (ht : t ∈ Icc a b) (x : M) : |V t x| ≤ A := by
    exact (hAv ⟨(t,x),⟨ht,mem_univ x⟩,rfl⟩).trans (le_max_left _ _)
  have hscalarCont : ContinuousOn (fun p : ℝ × M => S.scalar p.1 p.2) (Icc a b ×ˢ univ) :=
    hS.scalarCont.mono (prod_mono hcar Subset.rfl)
  obtain ⟨Kr,hKr⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image hscalarCont
  let K := max Kr 0
  have hK : 0 ≤ K := le_max_right _ _
  have hKbound (t : ℝ) (ht : t ∈ Icc a b) (x : M) : S.scalar t x ≤ K :=
    (hKr ⟨(t,x),⟨ht,mem_univ x⟩,rfl⟩).trans (le_max_left _ _)
  have hEnonneg (t : ℝ) : 0 ≤ energy t := integral_nonneg fun _ => sq_nonneg _
  have hDnonneg (t : ℝ) : 0 ≤ dirichlet t := integral_nonneg fun x =>
    DifferentialGeometry.metric_inner_self_nonneg (S.family.metric t) x _
  have hEd (t : ℝ) (ht : t ∈ Ioo a b) :=
    S.hasDerivAt_integral_sq_of_heat_potential hS hu (hreg ht) (hVsmooth t ht).continuous
  have hDd (t : ℝ) (ht : t ∈ Ioo a b) :=
    hasDerivAt_integral_normGradSqFun_of_isHeatPotOn_of_finrank_eq_two S hS hdim hu
      (hreg ht) (hVsmooth t ht)
  have hbounds (t : ℝ) (ht : t ∈ Ioo a b) (hpos : 0 < energy t) :
      (deriv dirichlet t * energy t - dirichlet t * deriv energy t) / (energy t)^2 ≤
        K * (dirichlet t / energy t) + A^2/2 ∧
      -(2 * (dirichlet t / energy t) + (2*A+K)) * energy t ≤ deriv energy t := by
    let g := S.family.metric t
    let : IsFiniteMeasure (μ t) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
    have huSmooth := hu.sliceSmooth t (D.regular_subset (hreg ht))
    let lap := laplacian (LeviCivita g) g (u t)
    have hLap : ContMDiff I 𝓘(ℝ, ℝ) ∞ lap := contMDiff_laplacian_leviCivita g huSmooth
    let U : C(M, ℝ) := ⟨u t,huSmooth.continuous⟩
    let Z : C(M, ℝ) := ⟨fun x => -lap x,hLap.continuous.neg⟩
    let W : C(M, ℝ) := ⟨V t,(hVsmooth t ht).continuous⟩
    let R : C(M, ℝ) := ⟨S.scalar t,(metricScalar_smooth g).continuous⟩
    have hgreen : dirichlet t = ∫ x, Z x * U x ∂μ t :=
      integral_normGradSqFun_eq_integral_neg_laplacian_mul g huSmooth (HasCompactSupport.of_compactSpace _)
    have hD' : HasDerivAt dirichlet (-2 * (∫ x, (Z x)^2 ∂μ t) +
        2 * (∫ x, Z x * (W x * U x) ∂μ t)) t := by
      convert hDd t ht using 1
      dsimp only [Z,W,U,ContinuousMap.coe_mk]
      simp only [neg_sq,neg_mul,integral_neg]
      have heq : (∫ x, lap x * (V t x * u t x) ∂μ t) =
          ∫ x, V t x * u t x * lap x ∂μ t :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
      rw [heq]
      ring
    exact integral_frequency_differential_bounds (μ t) U Z W R rfl hpos hgreen (hDnonneg t)
      (hEd t ht) hD' hA (hAbound t (Ioo_subset_Icc_self ht)) (hKbound t (Ioo_subset_Icc_self ht))
  have hEzero : ∀ t ∈ Icc a b, energy t = 0 := by
    apply eq_zero_of_terminal_zero_of_dirichlet_quotient_bounds hab hK (div_nonneg (sq_nonneg A) (by norm_num))
      hEcont hDcont (fun t _ => hEnonneg t) (fun t _ => hDnonneg t)
      (fun t ht => (hEd t ht).differentiableAt.hasDerivAt)
      (fun t ht => (hDd t ht).differentiableAt.hasDerivAt)
      (fun t ht hp => (hbounds t ht hp).1) (fun t ht hp => (hbounds t ht hp).2)
    simp only [energy,hterminal,zero_pow (by decide : 2 ≠ 0),integral_zero]
  intro t ht x
  let : IsFiniteMeasure (μ t) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (S.family.metric t)
  let : (μ t).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (S.family.metric t)
  have huc := (hu.sliceSmooth t (hcar ht)).continuous
  have hint : Integrable (fun x => (u t x)^2) (μ t) :=
    (huc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u t x)) hint).mp (hEzero t ht)
  have hall := congrFun (MeasureTheory.Measure.eq_of_ae_eq hae (huc.pow 2) continuous_const) x
  exact sq_eq_zero_iff.mp hall

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Backward/SurfaceHeat.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionTwo/TerminalRound.lean ======
section


noncomputable section
open Set
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}

theorem surface_scalar_eq_profile_of_terminal_constant
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 2) {a b σ : ℝ} (hab : a < b) (hσ : 0 ≤ σ)
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hterminal : ∀ x, S.scalar b x = σ) :
    ∀ t ∈ Icc a b, ∀ x, S.scalar t x = σ / (1 + σ * (b - t)) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let U := S.timeRestrict (RealTimeInterval.closed a b hab.le)
  have hU : IsSolutionOn U := isSolutionOn_timeRestrict hS hcar hreg
  let r := fun t : ℝ => σ / (1 + σ * (b - t))
  have hden (t : ℝ) (ht : t ≤ b) : 0 < 1 + σ * (b - t) := by
    have hh : 0 ≤ σ * (b - t) := mul_nonneg hσ (sub_nonneg.mpr ht)
    linarith
  have hrderiv (t : ℝ) (ht : t ≤ b) : HasDerivAt r ((r t)^2) t := by
    have hd := (((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul σ).const_add 1
    have h := (hasDerivAt_const t σ).div hd (hden t ht).ne'
    have hv : (0 * (1 + σ * (b - t)) - σ * (σ * (0 - 1))) / (1 + σ * (b - t)) ^ 2 = (r t) ^ 2 := by
      dsimp only [r]
      rw [div_pow]
      ring
    exact h.congr_deriv hv
  have hrcont : ContinuousOn r (Icc a b) :=
    continuousOn_const.div (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))) (fun t ht => (hden t ht.2).ne')
  have hrjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => r p.1) (Ioo a b ×ˢ univ) := by
    dsimp only [r]
    have hd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => 1 + σ * (b - p.1)) (Ioo a b ×ˢ univ) :=
      contMDiffOn_const.add (contMDiffOn_const.mul (contMDiffOn_const.sub contMDiffOn_fst))
    exact ContMDiffOn.div₀ contMDiffOn_const hd (fun p hp => (hden p.1 hp.1.2.le).ne')
  let u := fun t x => U.scalar t x - r t
  let V := fun t x => U.scalar t x + r t
  have hu : IsHeatPotOn (RealTimeInterval.closed a b hab.le) (flowG U) V u := by
    refine ⟨(scalar_joint U hU).sub hrjoint,?_,?_,?_⟩
    · exact hU.scalarCont.sub (hrcont.comp continuousOn_fst (fun _ hp => hp.1))
    · intro t ht
      exact (scalarSmoothOfSolution U t).sub contMDiff_const
    · intro t ht x
      have hd := (Perelman.KappaSolutions.surfaceScalar_hasDerivAt U hU hdim ht x).sub
        (hrderiv t ht.2.le)
      have hlap : laplacianAt (flowG U) t (u t) x =
          ΔG (U.family.metric t) ⟨U.scalar t, scalarSmoothOfSolution U t⟩ x := by
        change laplacian (LeviCivita (U.family.metric t)) (U.family.metric t)
          (fun y => U.scalar t y - r t) x = _
        rw [laplacian_sub_const (LeviCivita (U.family.metric t)) (U.family.metric t)
          (r t) ((scalarSmoothOfSolution U t).mdifferentiable (by simp)) x]
        exact laplacian_levi_eq (U.family.metric t) (scalarSmoothOfSolution U t) x
      apply hd.congr_deriv
      rw [hlap]
      dsimp only [V,u]
      ring
  have hVcont : ContinuousOn (fun p : ℝ × M => V p.1 p.2) (Icc a b ×ˢ univ) :=
    hU.scalarCont.add (hrcont.comp continuousOn_fst (fun _ hp => hp.1))
  have hz := heat_potential_eq_zero_of_terminal_eq_zero_on_surface U hU hdim hu hab
    Subset.rfl Subset.rfl hVcont
    (fun t _ => (scalarSmoothOfSolution U t).add contMDiff_const)
    (fun x => by simp only [u,r,show U.scalar b x = S.scalar b x from rfl,hterminal,sub_self,mul_zero,add_zero,div_one])
  intro t ht x
  exact sub_eq_zero.mp (hz t ht x)

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}

theorem surface_metric_eq_scale_of_terminal_scalar_constant
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 2) {a b σ : ℝ} (hab : a < b) (hσ : 0 ≤ σ)
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hterminal : ∀ x, S.scalar b x = σ) :
    ∀ t ∈ Icc a b, ∀ x (v w : TangentSpace I x),
      (S.family.metric t).inner x v w =
        (1 + σ * (b - t)) * (S.family.metric b).inner x v w := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hR := surface_scalar_eq_profile_of_terminal_constant S hS hdim hab hσ hcar hreg hterminal
  intro t ht x v w
  let f := fun t => (S.family.metric t).inner x v w
  let den := fun t : ℝ => 1 + σ * (b - t)
  have hden (s : ℝ) (hs : s ≤ b) : 0 < den s := by
    dsimp only [den]
    have h := mul_nonneg hσ (sub_nonneg.mpr hs)
    linarith
  let ratio := fun s => f s / den s
  have hcont : ContinuousOn ratio (Icc a b) :=
    (hS.smoothMetric.coeff_cont x v w |>.mono hcar).div
      (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      (fun s hs => (hden s hs.2).ne')
  have hderiv (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt ratio 0 s := by
    have hd := Perelman.KappaSolutions.surfaceMetric_hasDerivAt S hS hdim (hreg hs) x v w
    rw [hR s (Ioo_subset_Icc_self hs) x] at hd
    have hden' := (((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul σ).const_add 1
    have hquot := hd.fun_div hden' (hden s hs.2.le).ne'
    apply hquot.congr_deriv
    simp only [Pi.sub_apply,id_eq]
    have hn : 1 + σ * (b - s) ≠ 0 := (hden s hs.2.le).ne'
    field_simp [hn]
    ring
  have hmono : MonotoneOn ratio (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
    (fun s hs => (hderiv s (by simpa only [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hderiv s (by simpa only [interior_Icc] using hs)).deriv])
  have hanti : AntitoneOn ratio (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
    (fun s hs => (hderiv s (by simpa only [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hderiv s (by simpa only [interior_Icc] using hs)).deriv])
  have heq : ratio t = ratio b := le_antisymm
    (hmono ht ⟨hab.le,le_rfl⟩ ht.2) (hanti ht ⟨hab.le,le_rfl⟩ ht.2)
  dsimp only [ratio,den] at heq
  simp only [sub_self,mul_zero,add_zero,div_one] at heq
  exact (div_eq_iff (hden t ht.2).ne').mp heq |>.trans (mul_comm _ _)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionTwo/TerminalRound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/TerminalProduct.lean ======
section


noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}

theorem product_flow_metric_eq_of_terminal_scalar_constant
    (S : SolutionOn (I := I.prod 𝓘(ℝ)) (M := M × ℝ) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 2) {a b σ : ℝ} (hab : a < b) (hσ : 0 ≤ σ)
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hprod : ∀ t ∈ Icc a b, S.family.metric t =
      ((S.family.metric t).sliceFst (0 : ℝ)).prod (euclideanMetric (E := ℝ)))
    (hterminal : ∀ x : M, S.scalar b (x,0) = σ) :
    ∀ t ∈ Icc a b, ∀ x : M, ∀ z : ℝ,
      ∀ (v w : TangentSpace I x) (c d : ℝ),
      (S.family.metric t).inner (x,z) (v,c) (w,d) =
        (1 + σ * (b - t)) * (S.family.metric b).inner (x,0) (v,0) (w,0) + c * d := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let U := S.timeRestrict (RealTimeInterval.closed a b hab.le)
  have hU : IsSolutionOn U := isSolutionOn_timeRestrict hS hcar hreg
  let T : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base.metric := fun t => (S.family.metric t).sliceFst (0 : ℝ) }
  have hT : IsSolutionOn T := isSolutionOn_sliceFst_of_prod_euclidean U hU hprod
  have hscalar (x : M) : T.scalar b x = σ := by
    have hh := hterminal x
    change metricScalarAt (S.family.metric b) (x,0) = σ at hh
    rw [hprod b ⟨hab.le,le_rfl⟩,metricScalarAt_productMetric,
      metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ))
        (by simp : Module.finrank ℝ ℝ ≤ 1),add_zero] at hh
    exact hh
  have hmetric := surface_metric_eq_scale_of_terminal_scalar_constant T hT hdim hab hσ
    Subset.rfl Subset.rfl hscalar
  intro t ht x z v w c d
  rw [hprod t ht]
  erw [SmoothRiemannianMetric.prod_inner]
  have hs := hmetric t ht x v w
  change ((S.family.metric t).sliceFst (0 : ℝ)).inner x v w =
    (1 + σ * (b-t)) * ((S.family.metric b).sliceFst (0 : ℝ)).inner x v w at hs
  rw [hs,SmoothRiemannianMetric.sliceFst_inner]
  congr 1
  exact (DifferentialGeometry.euclideanMetric_inner z c d).trans (by change d * c = c * d; exact mul_comm _ _)

end DifferentialGeometry.PDE.RicciFlow

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}

theorem product_flow_metric_inner_eq_affine_ricci_of_terminal_scalar_constant
    (S : SolutionOn (I := I.prod 𝓘(ℝ)) (M := M × ℝ) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 2) {a b σ : ℝ} (hab : a < b) (hσ : 0 ≤ σ)
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hprod : ∀ t ∈ Icc a b, S.family.metric t =
      ((S.family.metric t).sliceFst (0 : ℝ)).prod (euclideanMetric (E := ℝ)))
    (hterminal : ∀ x : M, S.scalar b (x, 0) = σ) :
    ∀ t ∈ Icc a b, ∀ x : M × ℝ, ∀ v w : TangentSpace (I.prod 𝓘(ℝ)) x,
      (S.family.metric t).inner x v w =
        (S.family.metric b).inner x v w +
          2 * (b - t) * ricciTensor (S.family.metric b) x v w := by
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hscalar (x : M) : metricScalarAt ((S.family.metric b).sliceFst (0 : ℝ)) x = σ := by
    have h := hterminal x
    change metricScalarAt (S.family.metric b) (x, 0) = σ at h
    rw [hprod b hb, metricScalarAt_productMetric,
      metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ))
        (by simp : Module.finrank ℝ ℝ ≤ 1), add_zero] at h
    exact h
  rintro t ht ⟨x, z⟩ ⟨v, c⟩ ⟨w, d⟩
  have hprofile := product_flow_metric_eq_of_terminal_scalar_constant S hS hdim hab hσ
    hcar hreg hprod hterminal t ht x z v w c d
  rw [hprofile]
  conv_rhs =>
    erw [hprod b hb, SmoothRiemannianMetric.prod_inner, ricciTensor_productMetric,
      ricciTensor_line_eq_zero,
      ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two _ hdim,
      hscalar]
  erw [SmoothRiemannianMetric.sliceFst_inner]
  change _ = _ + inner ℝ c d + _
  rw [Real.inner_apply]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/TerminalProduct.lean ======
