-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/CurvatureBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Source/BackwardCurvature.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Source/CylinderReset.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/TerminalRigidity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/TerminalCylinder.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/CylinderPinchingLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/Cylindrical.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/CylinderBackwardConvergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm
import Submission.DG.Geometry.Curvature.ScalarControlsRm
import Submission.DG.Analysis.ODE.QuadraticBackwardBound
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.LocalCompact
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ShrinkingCylinder
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.NormalizedConvergence
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.GlobalCurvatureProduct
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.TerminalProduct
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderModelEvolution
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import Submission.DG.Geometry.Curvature.DimensionThree.ScalarPositivity
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.TerminalRankOne
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
import Submission.DG.Geometry.Metric.ProductSlice
import Submission.DG.Geometry.Metric.CompletenessPullback
import Submission.DG.Geometry.Comparison.BonnetMyers.Compactness
import Submission.DG.Topology.Manifold.SmallDiffeomorph
import Submission.DG.Geometry.Curvature.Naturality.Pullback.CurvatureOperator
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperatorRankNaturality
import Submission.DG.Geometry.Curvature.DimensionThree.ExteriorRank
import Submission.DG.Geometry.Curvature.RoundCylinder
import Submission.DG.Topology.Covering.CylindricalModel
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Limits.OpenExhaustion
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MetricPinchingLimit
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RecenterAux
import Submission.DG.Geometry.Curvature.Bounds.RicciUpper
import Submission.DG.Geometry.Curvature.CurvatureOperator.Restriction
import Submission.DG.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ShrinkingCylinderIsometries
import Mathlib.Algebra.Order.Floor.Semiring
import Submission.DG.Geometry.Metric.Convergence.Restriction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/CurvatureBound.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem normSq_rm_le_of_metricCP_of_curvatureOperator_nonnegative
    (gSeq : ℕ → SmoothRiemannianMetric I M) (g r : SmoothRiemannianMetric I M)
    (x : M) (hconv : MetricCPConvergenceOn {x} 2 gSeq g r) (hdim : Module.finrank ℝ E = 3)
    (hnonneg : metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I)) {C : ℝ}
    (hbound : ∀ᶠ i in atTop, normSq0S (gSeq i) x 4 (metricRm04At (gSeq i) x) ≤ C) :
    normSq0S g x 4 (metricRm04At g x) ≤ 100 ^ 2 * (9 * Real.sqrt C) ^ 2 := by
  have hscal :=
    (hconv.tendstoUniformlyOn_metricScalarAt isCompact_singleton).tendsto_at (mem_singleton x)
  have hscalar : |metricScalarAt g x| ≤ 9 * Real.sqrt C := by
    apply le_of_tendsto hscal.abs
    filter_upwards [hbound] with i hi
    have hh := (scalar_abs_le_rm (gSeq i) x).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) (sq_nonneg _))
    change |metricScalarAt (gSeq i) x| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt C at hh
    simpa only [hdim, Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] using hh
  have hR := normSq_metricRm04_le_scalar_sq_of_curvatureOperator_nonnegative g x hdim hnonneg
  have hsq : (metricScalarAt g x) ^ 2 ≤ (9 * Real.sqrt C) ^ 2 := by
    have hB : 0 ≤ 9 * Real.sqrt C := by positivity
    nlinarith [sq_abs (metricScalarAt g x), abs_nonneg (metricScalarAt g x)]
  exact hR.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/Metric/CurvatureBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Source/BackwardCurvature.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2

theorem eventually_scalar_le_on_backward_interval_of_tendstoUniformlyOn
    {ι X : Type*} {l : Filter ι} {K : Set X}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (F : ι → PointedFlowData.{u, uE, uH} (I := I) D)
    (f : ∀ i, X → (F i).M) {q : ι → ℝ} {σ b : ℝ} {C : ℝ≥0}
    (hC : 0 < C)
    (hslab : Icc (b - (6 * C * max σ 1)⁻¹) b ⊆ D.carrier)
    (hconv : TendstoUniformlyOn (fun i x => (F i).S.scalar b (f i x)) (fun _ => σ) l K)
    (hq : ∀ᶠ i in l, q i ≤ max σ 1)
    (hb : ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Ioo (b - (6 * C * max σ 1)⁻¹) b,
      q i < (F i).S.scalar t (f i x) →
      |derivWithin (fun s => (F i).S.scalar s (f i x)) (Iic t) t| ≤
        C * (F i).S.scalar t (f i x) ^ 2) :
    0 < (6 * C * max σ 1)⁻¹ ∧
      ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Icc (b - (6 * C * max σ 1)⁻¹) b,
        (F i).S.scalar t (f i x) ≤ 2 * max σ 1 := by
  apply DifferentialGeometry.Analysis.ODE.eventually_le_two_mul_on_backward_interval_of_tendstoUniformlyOn
    (r' := fun i t x => derivWithin (fun s => (F i).S.scalar s (f i x)) (Iic t) t)
    hC hconv hq _ _ hb
  · exact Filter.Eventually.of_forall fun i x hx => fun t ht =>
      ((F i).isSolution.scalarTime ht hslab (f i x)).continuousWithinAt
  · apply Filter.Eventually.of_forall
    intro i x hx t ht hqt
    have hderiv := ((F i).isSolution.scalarTime (K := Ioo (b - (6 * C * max σ 1)⁻¹) b)
      ht (Ioo_subset_Icc_self.trans hslab) (f i x)).differentiableAt (Ioo_mem_nhds ht.1 ht.2)
    have hwithin := hderiv.hasDerivAt.hasDerivWithinAt (s := Iic t)
    rw [hwithin.derivWithin (uniqueDiffWithinAt_Iic t)]
    exact hderiv.hasDerivAt

theorem eventually_riemannNorm_le_on_backward_interval_of_tendstoUniformlyOn_scalar
    {ι X : Type*} {l : Filter ι} {K : Set X}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (F : ι → PointedFlowData.{u, uE, uH} (I := I) D)
    (f : ∀ i, X → (F i).M) {q : ι → ℝ} {σ b : ℝ} {C : ℝ≥0}
    (hC : 0 < C) (hdim : Module.finrank ℝ E = 3)
    (hslab : Icc (b - (6 * C * max σ 1)⁻¹) b ⊆ D.carrier)
    (hconv : TendstoUniformlyOn (fun i x => (F i).S.scalar b (f i x)) (fun _ => σ) l K)
    (hq : ∀ᶠ i in l, q i ≤ max σ 1)
    (hb : ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Ioo (b - (6 * C * max σ 1)⁻¹) b,
      q i < (F i).S.scalar t (f i x) →
      |derivWithin (fun s => (F i).S.scalar s (f i x)) (Iic t) t| ≤
        C * (F i).S.scalar t (f i x) ^ 2)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ᶠ i in l,
      PhiAlmostNonnegative (F i).S (Icc (b - (6 * C * max σ 1)⁻¹) b) Phi) :
    0 < (6 * C * max σ 1)⁻¹ ∧
      ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Icc (b - (6 * C * max σ 1)⁻¹) b,
        Real.sqrt ((F i).rmNormSq t (f i x)) ≤
          4 * Real.sqrt 3 * (max σ 1 / 2 + Phi (2 * max σ 1) + Phi 0) := by
  obtain ⟨heps, hscalar⟩ :=
    eventually_scalar_le_on_backward_interval_of_tendstoUniformlyOn F f hC hslab hconv hq hb
  refine ⟨heps, ?_⟩
  filter_upwards [hscalar, hpinch] with i hi hpi
  intro x hx t ht
  have hQ : 0 < max σ 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hbridge : RmNormBoundOn (F i).S (2 * Real.sqrt 3) :=
    fun t y basis horth _ ha =>
      sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le (F i).S t y basis horth ha
  have hs : (F i).S.scalar t (f i x) ≤ 4 * (max σ 1 / 2) := by
    have hh := hi x hx t ht
    linarith
  have hn := sqrt_rmNormSq_le_of_scalar_le (by positivity : 0 ≤ 2 * Real.sqrt 3)
    hbridge hPhi hpi hdim ht (f i x) (by positivity : 0 < max σ 1 / 2) hs
  have heq : 4 * (max σ 1 / 2) = 2 * max σ 1 := by ring
  rw [heq] at hn
  exact hn.trans_eq (by ring)

theorem eventually_riemannNorm_le_on_backward_interval_of_rescaled_pinching
    {ι X : Type*} {l : Filter ι} {K : Set X}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (F : ι → PointedFlowData.{u, uE, uH} (I := I) D)
    (f : ∀ i, X → (F i).M) {q scale : ι → ℝ} {σ b : ℝ} {C : ℝ≥0}
    (hC : 0 < C) (hdim : Module.finrank ℝ E = 3)
    (hslab : Icc (b - (6 * C * max σ 1)⁻¹) b ⊆ D.carrier)
    (hconv : TendstoUniformlyOn (fun i x => (F i).S.scalar b (f i x)) (fun _ => σ) l K)
    (hq : ∀ᶠ i in l, q i ≤ max σ 1)
    (hb : ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Ioo (b - (6 * C * max σ 1)⁻¹) b,
      q i < (F i).S.scalar t (f i x) →
      |derivWithin (fun s => (F i).S.scalar s (f i x)) (Iic t) t| ≤
        C * (F i).S.scalar t (f i x) ^ 2)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hscale : ∀ᶠ i in l, 1 ≤ scale i)
    (hpinch : ∀ᶠ i in l,
      PhiAlmostNonnegative (F i).S (Icc (b - (6 * C * max σ 1)⁻¹) b)
        (rescalePinchingFunction (scale i) Phi)) :
    0 < (6 * C * max σ 1)⁻¹ ∧
      ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Icc (b - (6 * C * max σ 1)⁻¹) b,
        Real.sqrt ((F i).rmNormSq t (f i x)) ≤
          4 * Real.sqrt 3 * (max σ 1 / 2 + Phi (2 * max σ 1) + Phi 0) := by
  apply eventually_riemannNorm_le_on_backward_interval_of_tendstoUniformlyOn_scalar
    F f hC hdim hslab hconv hq hb hPhi
  filter_upwards [hscale, hpinch] with i his hip
  apply (phiAlmostNonnegative_iff_neg_le_leastCurvatureOperatorEigenvalueAt
    (F i).S _ Phi hdim).mpr
  have heigen := (phiAlmostNonnegative_iff_neg_le_leastCurvatureOperatorEigenvalueAt
    (F i).S _ (rescalePinchingFunction (scale i) Phi) hdim).mp hip
  intro t ht x
  exact (neg_le_neg (hPhi.rescale_le his ((F i).S.scalar t x))).trans (heigen t ht x)

theorem eventually_riemannNorm_le_on_backward_interval_of_rescaling_tendsto_atTop
    {ι X : Type*} {l : Filter ι} {K : Set X}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (F : ι → PointedFlowData.{u, uE, uH} (I := I) D)
    (f : ∀ i, X → (F i).M) {q scale : ι → ℝ} {σ b : ℝ} {C : ℝ≥0}
    (hσ : σ ≤ 1) (hdim : Module.finrank ℝ E = 3)
    (hslab : Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b ⊆ D.carrier)
    (hconv : TendstoUniformlyOn (fun i x => (F i).S.scalar b (f i x)) (fun _ => σ) l K)
    (hq : ∀ᶠ i in l, q i ≤ 1)
    (hb : ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Ioo (b - (12 * ((C : ℝ) + 1))⁻¹) b,
      q i < (F i).S.scalar t (f i x) →
      |derivWithin (fun s => (F i).S.scalar s (f i x)) (Iic t) t| ≤
        C * (F i).S.scalar t (f i x) ^ 2)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hscale : Tendsto scale l atTop)
    (hpinch : ∀ᶠ i in l,
      PhiAlmostNonnegative (F i).S (Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b)
        (rescalePinchingFunction (scale i) Phi)) :
    0 < (12 * ((C : ℝ) + 1))⁻¹ ∧
      ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b,
        Real.sqrt ((F i).rmNormSq t (f i x)) ≤ 12 * Real.sqrt 3 := by
  have hden : 0 < 12 * ((C : ℝ) + 1) := by positivity
  refine ⟨inv_pos.mpr hden, ?_⟩
  have htime : 6 * (C : ℝ) * (12 * ((C : ℝ) + 1))⁻¹ * max (1 : ℝ) 1 ≤ 1 := by
    rw [max_self, mul_one, ← div_eq_mul_inv]
    apply (div_le_one hden).mpr
    linarith [C.coe_nonneg]
  have hscalar : ∀ᶠ i in l, ∀ x ∈ K,
      ∀ t ∈ Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b, (F i).S.scalar t (f i x) ≤ 2 := by
    have hr := DifferentialGeometry.Analysis.ODE.eventually_le_two_mul_of_tendstoUniformlyOn_of_quadratic_deriv_bound
      (r' := fun i t x => derivWithin (fun s => (F i).S.scalar s (f i x)) (Iic t) t)
      htime hconv (fun _ _ => hσ) (by simpa only [max_self] using hq) ?_ ?_ hb
    · simpa only [max_self, mul_one] using hr
    · exact Filter.Eventually.of_forall fun i x hx => fun t ht =>
        ((F i).isSolution.scalarTime ht hslab (f i x)).continuousWithinAt
    · apply Filter.Eventually.of_forall
      intro i x hx t ht hqt
      have hderiv := ((F i).isSolution.scalarTime
        (K := Ioo (b - (12 * ((C : ℝ) + 1))⁻¹) b)
        ht (Ioo_subset_Icc_self.trans hslab) (f i x)).differentiableAt (Ioo_mem_nhds ht.1 ht.2)
      have hwithin := hderiv.hasDerivAt.hasDerivWithinAt (s := Iic t)
      rw [hwithin.derivWithin (uniqueDiffWithinAt_Iic t)]
      exact hderiv.hasDerivAt
  obtain ⟨Q0, hQ0, hsmall⟩ := exists_forall_rescalePinchingFunction_le hPhi
    (B := 2) (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hscalar, hpinch, hscale.eventually (eventually_ge_atTop Q0)] with i hsi hpi hQi
  intro x hx t ht
  have hQipos : 0 < scale i := hQ0.trans_le hQi
  have hbridge : RmNormBoundOn (F i).S (2 * Real.sqrt 3) :=
    fun t y basis horth _ ha =>
      sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le (F i).S t y basis horth ha
  have hs : (F i).S.scalar t (f i x) ≤ 4 * (1 / 2 : ℝ) := by
    have hh := hsi x hx t ht
    linarith
  have hn := sqrt_rmNormSq_le_of_scalar_le (by positivity : 0 ≤ 2 * Real.sqrt 3)
    hbridge (hPhi.rescale hQipos) hpi hdim ht (f i x) (by norm_num : 0 < (1 / 2 : ℝ)) hs
  have hzero := hsmall (scale i) hQi 0 (by constructor <;> norm_num)
  have htwo := hsmall (scale i) hQi 2 (by constructor <;> norm_num)
  norm_num only [show (4 : ℝ) * (1 / 2) = 2 by norm_num] at hn
  apply hn.trans
  nlinarith [Real.sqrt_nonneg (3 : ℝ)]

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Source/BackwardCurvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Source/CylinderReset.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp⟩

theorem exists_curvature_derivative_bounds_before_time_of_cylinder_convergence
    {δ b : ℝ} (hδ : 0 < δ) (hb : b ≤ 0) {D : RealTimeInterval}
    (S : ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer δ) D)
    (hS : ∀ n, IsSolutionOn (S n)) (C : ℝ≥0)
    (hslab : Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b ⊆ D.carrier)
    (hreg : Ioo (b - (12 * ((C : ℝ) + 1))⁻¹) b ⊆ D.regular)
    (hconv : ∀ K : Set (neckBuffer δ), IsCompact K → MetricCPConvergenceOn K 2
      (fun n => (S n).base.metric b)
      ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) b).restrictOpen (neckBuffer δ))
      (roundCylinderMetric.restrictOpen (neckBuffer δ)))
    (q Q : ℕ → ℝ) (hq : ∀ᶠ n in atTop, q n ≤ 1) (hQ : Tendsto Q atTop atTop)
    (hderiv : ∀ K : Set (neckBuffer δ), IsCompact K → ∀ᶠ n in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (b - (12 * ((C : ℝ) + 1))⁻¹) b,
        q n < (S n).scalar t x →
        |derivWithin (fun s => (S n).scalar s x) (Iic t) t| ≤ C * (S n).scalar t x ^ 2)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ᶠ n in atTop, PhiAlmostNonnegative (S n)
      (Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b) (rescalePinchingFunction (Q n) Phi)) :
    (∀ K : Set (neckBuffer δ), IsCompact K → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b, ∀ x ∈ K,
        curvDerivNormSq 0 ((S n).base.metric t) x ≤ (12 * Real.sqrt 3) ^ 2) ∧
    ∀ K : Set (neckBuffer δ), IsCompact K → ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ᶠ n in atTop, ∀ m : ℕ, ∀ t ∈ Icc (b - (12 * ((C : ℝ) + 1))⁻¹ / 2) b,
        ∀ x ∈ K, curvDerivNorm m ((S n).base.metric t) x ≤ B m := by
  let _ : SigmaCompactSpace (neckBuffer δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen NeckCylinderModel (neckBuffer δ).isOpen)
  let R := (PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) b).restrictOpen (neckBuffer δ)
  let p : neckBuffer δ := ⟨(Geometry.Neck.spherePoint, 0), by
    have := inv_pos.mpr hδ
    constructor <;> linarith⟩
  let F : ℕ → PointedFlowData NeckCylinderModel D := fun n => {
    M := neckBuffer δ
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := p
    S := S n
    isSolution := hS n }
  have hzero : ∀ K : Set (neckBuffer δ), IsCompact K → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b, ∀ x ∈ K,
        curvDerivNormSq 0 ((S n).base.metric t) x ≤ (12 * Real.sqrt 3) ^ 2 := by
    intro K hK
    have hscalarConv : TendstoUniformlyOn (fun n x => (F n).S.scalar b x)
        (fun _ => (1 - b)⁻¹) atTop K := by
      have hc := (hconv K hK).tendstoUniformlyOn_metricScalarAt hK
      have hmodel : (fun x : neckBuffer δ => metricScalarAt R x) = fun _ => (1-b)⁻¹ := by
        funext x
        rw [metricScalarAt_restrictOpen, PDE.RicciFlow.shrinkingCylinderMetric_scalar (hb.trans_lt zero_lt_one)]
      rw [hmodel] at hc
      exact hc
    have hbound := (eventually_riemannNorm_le_on_backward_interval_of_rescaling_tendsto_atTop
      F (fun _ => id) (C := C) (inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 - b))
      (by simp [Module.finrank_prod]) hslab hscalarConv hq (hderiv K hK) hPhi hQ hpinch).2
    filter_upwards [hbound] with n hn t ht x hx
    have hb := hn x hx t ht
    have hnonneg : 0 ≤ curvDerivNormSq 0 ((S n).base.metric t) x :=
      normSq0S_nonneg _ _ _ _
    have hs := Real.sq_sqrt hnonneg
    change Real.sqrt (curvDerivNormSq 0 ((S n).base.metric t) x) ≤ 12 * Real.sqrt 3 at hb
    nlinarith [Real.sqrt_nonneg (curvDerivNormSq 0 ((S n).base.metric t) x)]
  refine ⟨hzero, ?_⟩
  intro K hK
  have ha : b - (12 * ((C : ℝ) + 1))⁻¹ < b :=
    sub_lt_self _ (by positivity)
  have hterminal : ∀ A : Set (neckBuffer δ), IsCompact A → MetricCPConvergenceOn A 0
      (fun n => (S n).base.metric b) R R := by
    intro A hA ε hε
    obtain ⟨L, hL, hnorm⟩ := exists_metric_deriv_norm_reference_bound hA
      (roundCylinderMetric.restrictOpen (neckBuffer δ)) R 0
    let η := ε / (2 * (L + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨j, hj⟩ := hconv A hA η hη
    refine ⟨j, fun n hn => ?_⟩
    apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall A 0 _ _ _
      (ε / 2) (by positivity) ?_) (by linarith)
    intro m hm x hx
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    have hsource : metricDerivNorm 0 ((S n).base.metric b) R
        (roundCylinderMetric.restrictOpen (neckBuffer δ)) x ≤ η :=
      (derivNorm_le_sup hA (by omega : 0 ≤ 2) _ _ _ hx).trans (hj n hn).le
    have htarget := hnorm ((S n).base.metric b) R 0 le_rfl x hx
    simp only [Nat.zero_add, Finset.sum_range_one] at htarget
    have hscaled : L * η ≤ ε / 2 := by
      have hcancel : (L + 1) * η = ε / 2 := by
        dsimp only [η]
        field_simp
      rw [← hcancel]
      exact mul_le_mul_of_nonneg_right (by linarith) hη.le
    exact htarget.trans ((mul_le_mul_of_nonneg_left hsource hL).trans hscaled)
  have hc := exists_eventually_curvDerivNorm_on_compact_of_terminal_convergence S hS R ha
    hslab hreg hterminal
    (fun A hA => ⟨(12 * Real.sqrt 3) ^ 2, hzero A hA⟩) K hK
  have heq : (b - (12 * ((C : ℝ) + 1))⁻¹ + b) / 2 =
      b - (12 * ((C : ℝ) + 1))⁻¹ / 2 := by ring
  rwa [heq] at hc

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Source/CylinderReset.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/TerminalRigidity.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

section Model

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [SimplyConnectedSpace M]

private theorem metric_inner_eq_affine_ricci_model
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b σ : ℝ} (hab : a < b)
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hR : ∀ t ∈ Icc a b, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.family.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hcomplete_terminal : RiemannianMetricComplete (S.base.metric b))
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (x₀ : M) (hrank : Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric b) x₀
      (metricAlgebraicCurvatureTensorAt (S.family.metric b) x₀)) = 1)
    (hterminal : ∀ x : M, S.scalar b x = σ) :
    ∀ t ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      (S.family.metric t).inner x v w =
        (S.family.metric b).inner x v w +
          2 * (b - t) * ricciTensor (S.family.metric b) x v w := by
  have hdim : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hσ : 0 < σ := by
    have hp := DimensionThree.metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
      hdim (S.family.metric b) x₀ (hR b hb x₀) hrank
    change 0 < S.scalar b x₀ at hp
    simpa only [hterminal x₀] using hp
  have hcomplete (t : ℝ) (ht : t ∈ Ioc a b) :
      RiemannianMetricComplete (S.base.metric t) := by
    obtain ⟨K, _, hK⟩ := hbound
    exact complete_of_curvature_bound S hS hcar hreg hK ⟨ht.1.le, ht.2⟩ hb
      hcomplete_terminal
  have hmid : (a+b)/2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hr := curvatureOperatorImageAt_finrank_eq_one_of_terminal_rank_one S hS hdim
    hcar hreg hR (fun t ht => hcomplete t ⟨ht.1,ht.2.le⟩) hbound x₀ hrank
  obtain ⟨N, htop, hcs, hman, ht2, hSigma, h, Phi, hconn, hsimply, hp⟩ :=
    exists_global_product_on_Icc_of_curvatureOperatorImage_rank_eq_one S hS hcar hreg
      hmid (hcomplete _ ⟨hmid.1,hmid.2.le⟩)
      (fun t ht => hR t (Ioo_subset_Icc_self ht))
      (fun t ht => hr t ⟨ht.1,ht.2.le⟩)
  let _ := htop
  let _ := hcs
  let _ := hman
  let _ := ht2
  let _ := hSigma
  let _ : ConnectedSpace N := hconn
  let P := S.pullback Phi
  have hP : IsSolutionOn P := hS.pullback S Phi
  let k := fun t => (P.family.metric t).sliceFst (0 : ℝ)
  have hprod (t : ℝ) (ht : t ∈ Icc a b) :
      P.family.metric t = (k t).prod (euclideanMetric (E := ℝ)) := by
    have hpt : P.family.metric t = (h t).prod (euclideanMetric (E := ℝ)) := hp t ht
    have hs : k t = h t := by
      apply SmoothRiemannianMetric.ext_inner
      intro y v w
      dsimp only [k]
      erw [SmoothRiemannianMetric.sliceFst_inner, hpt, SmoothRiemannianMetric.prod_inner]
      change (h t).inner y v w + inner ℝ (0 : ℝ) 0 = (h t).inner y v w
      rw [inner_zero_left, add_zero]
    rw [hs]
    exact hpt
  have hscalar (y : N) : P.scalar b (y,0) = σ := by
    change (S.pullback Phi).scalar b (y,0) = σ
    rw [SolutionOn.pullback_scalar]
    exact hterminal _
  have hfactor (y : N) : metricScalarAt (k b) y = σ := by
    have hh := hscalar y
    change metricScalarAt (P.family.metric b) (y,0) = σ at hh
    rw [hprod b hb, metricScalarAt_productMetric,
      metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ))
        (by simp : Module.finrank ℝ ℝ ≤ 1), add_zero] at hh
    exact hh
  have hc : RiemannianMetricComplete (k b) :=
    RiemannianMetricComplete.sliceFst (P.family.metric b) (0 : ℝ)
      (RiemannianMetricComplete.pullbackCross (S.family.metric b) Phi
        (hcomplete b ⟨hab,le_rfl⟩))
  have hdim₂ : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 2) = 2 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hRic : BonnetMyers.RicciBoundedBelow (k b)
      (((Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 2) : ℝ)-1)*(σ/2)) := by
    intro y v
    rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two (k b) hdim₂,
      hfactor, hdim₂]
    norm_num
  let _ : NeZero (Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 2)) :=
    ⟨by rw [hdim₂]; norm_num⟩
  let _ : CompactSpace N := BonnetMyers.bonnet_myers_compactSpace_of_complete_metric
    (k b) hc (by omega) (half_pos hσ) hRic
  apply metric_inner_eq_affine_ricci_of_pullback S.family.metric Phi
  exact product_flow_metric_inner_eq_affine_ricci_of_terminal_scalar_constant P hP hdim₂
    hab hσ.le hcar hreg hprod hscalar

end Model

open DifferentialGeometry.Topology.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [SimplyConnectedSpace M]

theorem metric_inner_eq_affine_ricci_of_terminal_rank_one_and_scalar_constant_of_simplyConnected
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {a b σ : ℝ} (hab : a < b)
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hR : ∀ t ∈ Icc a b, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.family.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hcomplete : RiemannianMetricComplete (S.base.metric b))
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (x₀ : M) (hrank : Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric b) x₀
      (metricAlgebraicCurvatureTensorAt (S.family.metric b) x₀)) = 1)
    (hterminal : ∀ x : M, S.scalar b x = σ) :
    ∀ t ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      (S.family.metric t).inner x v w =
        (S.family.metric b).inner x v w +
          2 * (b - t) * ricciTensor (S.family.metric b) x v w := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : E ≃L[ℝ] MorseModel 3 := ContinuousLinearEquiv.ofFinrankEq (by
    simpa only [MorseModel, Module.finrank_fin_fun] using hdim)
  obtain ⟨P, htopP, hcsP, hmanP, ⟨e⟩⟩ :=
    DifferentialGeometry.Manifold.exists_small_diffeomorph (M := M) (I := I) L
  let _ := htopP
  let _ := hcsP
  let _ := hmanP
  let _ : T2Space P := e.toHomeomorph.isEmbedding.t2Space
  let _ : SigmaCompactSpace P := e.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let _ : SimplyConnectedSpace P := e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  let U := S.pullback e
  have hU : IsSolutionOn U := hS.pullback S e
  have hRU : ∀ t ∈ Icc a b, ∀ x,
      metricAlgebraicCurvatureTensorAt (U.family.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone := by
    intro t ht x
    exact (metricAlgebraicCurvatureTensorAt_pullbackMetricCross_mem_nonnegativeCone_iff
      (S.family.metric t) e x).mpr (hR t ht (e x))
  have hcU : RiemannianMetricComplete (U.base.metric b) :=
    RiemannianMetricComplete.pullbackCross (S.family.metric b) e hcomplete
  have hbU : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x,
      normSq0S (U.base.metric t) x 4 (U.base.rm04 t x) ≤ K := by
    obtain ⟨K, hK, hbound⟩ := hbound
    refine ⟨K, hK, ?_⟩
    intro t ht x
    change normSq0S (Diffeomorph.pullbackMetricCross (S.family.metric t) e) x 4
      (metricRm04At (Diffeomorph.pullbackMetricCross (S.family.metric t) e) x) ≤ K
    rw [DifferentialGeometry.CheegerGromovCompactness.riemannNormSq_cross]
    exact hbound t ht (e x)
  have hrU : Module.finrank ℝ (curvatureOperatorImageAt (U.family.metric b) (e.symm x₀)
      (metricAlgebraicCurvatureTensorAt (U.family.metric b) (e.symm x₀))) = 1 := by
    have hdimP : Module.finrank ℝ
        (TangentSpace 𝓘(ℝ, MorseModel 3) (e.symm x₀)) = 3 := by
      change Module.finrank ℝ (MorseModel 3) = 3
      simp [MorseModel]
    unfold metricAlgebraicCurvatureTensorAt
    rw [← metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank _ _ hdimP]
    change DimensionThree.metricCurvatureOperatorRankAt
      (Diffeomorph.pullbackMetricCross (S.family.metric b) e) (e.symm x₀) hdimP = 1
    rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric]
    have hdimN : Module.finrank ℝ (TangentSpace I (e (e.symm x₀))) = 3 := hdim
    have hnat := DimensionThree.metricCurvatureOperatorRankAt_localPull
      (S.family.metric b) e e.isLocalDiffeomorph (e.symm x₀) hdimP hdimN
    apply hnat.trans
    apply (metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank
      (S.family.metric b) (e (e.symm x₀)) hdimN).trans
    change Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric b)
      (e (e.symm x₀)) (metricAlgebraicCurvatureTensorAt (S.family.metric b) (e (e.symm x₀)))) = 1
    rw [e.apply_symm_apply]
    exact hrank
  have htU (x : P) : U.scalar b x = σ := by
    change (S.pullback e).scalar b x = σ
    rw [SolutionOn.pullback_scalar]
    exact hterminal (e x)
  apply metric_inner_eq_affine_ricci_of_pullback S.family.metric e
  exact metric_inner_eq_affine_ricci_model U hU hab
    hcar hreg hRU hcU hbU (e.symm x₀) hrU htU

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/TerminalRigidity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/TerminalCylinder.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set
open Perelman.KappaSolutions
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

private local instance sphereTwoDimensionRigidity :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

theorem metric_eq_scalarOneShrinkingCylinderMetric_of_terminal_roundCylinderMetric
    {D : RealTimeInterval}
    (S : SolutionOn (I := SpatialNeckCylinderModel) (M := SpatialNeckCylinder) D)
    (hS : IsSolutionOn S) {a : ℝ} (ha : a < 0)
    (hcar : Icc a 0 ⊆ D.carrier) (hreg : Ioo a 0 ⊆ D.regular)
    (hR : ∀ t ∈ Icc a 0, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.family.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a 0, ∀ x,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (hzero : S.family.metric 0 = Geometry.Metric.roundCylinderMetric
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) :
    ∀ t, ∀ ht : t ∈ Icc a 0, S.family.metric t =
      scalarOneShrinkingCylinderMetric t (ht.2.trans_lt zero_lt_one) := by
  let _ : SimplyConnectedSpace SpatialNeckCylinder :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphereTwo_prod_real
  have hcomplete : RiemannianMetricComplete (S.base.metric 0) := by
    change RiemannianMetricComplete (S.family.metric 0)
    rw [hzero, ← doubleSphereCylinderMetric_eq_roundCylinderMetric,
      doubleSphereCylinderMetric_eq_roundThreeCylinderShrinkerMetric]
    exact roundThreeCylinderShrinkerMetric_complete
  let x₀ : SpatialNeckCylinder := Classical.choice inferInstance
  have hrank : Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric 0) x₀
      (metricAlgebraicCurvatureTensorAt (S.family.metric 0) x₀)) = 1 := by
    rw [hzero]
    exact DimensionThree.curvatureOperatorImageAt_finrank_roundCylinder x₀
  have hscalar (x : SpatialNeckCylinder) : S.scalar 0 x = 1 := by
    change metricScalarAt (S.family.metric 0) x = 1
    rw [hzero, metricScalarAt_roundCylinder]
    norm_num
  have haffine := metric_inner_eq_affine_ricci_of_terminal_rank_one_and_scalar_constant_of_simplyConnected
    S hS (by simp [Module.finrank_prod]) ha hcar hreg hR
    hcomplete hbound x₀ hrank hscalar
  intro t ht
  apply eq_shrinkingCylinderMetric_of_inner_eq_sub_two_mul_ricci_of_roundCylinderMetric
  intro x v w
  have hh := haffine t ht x v w
  rw [hzero] at hh
  convert hh using 1
  ring

theorem metric_eq_shrinkingCylinderMetric_of_terminal_roundCylinderMetric
    {D : RealTimeInterval}
    (S : SolutionOn (I := SpatialNeckCylinderModel) (M := SpatialNeckCylinder) D)
    (hS : IsSolutionOn S) {a : ℝ} (ha : a < 0)
    (hcar : Icc a 0 ⊆ D.carrier) (hreg : Ioo a 0 ⊆ D.regular)
    (hR : ∀ t ∈ Icc a 0, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.family.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a 0, ∀ x,
      normSq0S (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K)
    (hzero : S.family.metric 0 = Geometry.Metric.roundCylinderMetric
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) :
    ∀ t ∈ Icc a 0, S.family.metric t =
      DifferentialGeometry.PDE.RicciFlow.shrinkingCylinderMetric
        (E := EuclideanSpace ℝ (Fin 3)) t := by
  intro t ht
  rw [metric_eq_scalarOneShrinkingCylinderMetric_of_terminal_roundCylinderMetric
    S hS ha hcar hreg hR hbound hzero t ht]
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y,z⟩ ⟨v,c⟩ ⟨w,d⟩
  erw [scalarOneShrinkingCylinderMetric_inner,
    DifferentialGeometry.PDE.RicciFlow.shrinkingCylinderMetric_inner
      (ht.2.trans_lt zero_lt_one)]

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/TerminalCylinder.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/CylinderPinchingLimit.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open Set Filter Bundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp⟩
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) := ⟨by simp⟩

variable {δ : ℕ → ℝ}

private theorem curvatureOperator_nonnegative_of_neck_metric_limits
    (hcover : ∀ x : NeckCylinder, ∃ n, x ∈ (neckBuffer (δ n) : Set NeckCylinder))
    {D : RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer (δ n)) D)
    {a b : ℝ} (N rho : ℕ → ℕ) (hrho : StrictMono rho)
    (G : ℝ → SmoothRiemannianMetric NeckCylinderModel NeckCylinder)
    (hconv : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
          ((G t).restrictOpen (neckBuffer (δ n)))
          (roundCylinderMetric.restrictOpen (neckBuffer (δ n))) < η)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ n, ∀ t ∈ Icc a b, ∀ᶠ i in atTop, ∀ x : neckBuffer (δ n),
      curvatureOperatorLowerBoundAt ((S n i).base.metric t) x
        (metricAlgebraicCurvatureTensorAt ((S n i).base.metric t) x)
        (rescalePinchingFunction (Q (i + N n)) Phi
          (metricScalarAt ((S n i).base.metric t) x))) :
    ∀ t ∈ Icc a b, ∀ x : NeckCylinder,
      metricAlgebraicCurvatureTensorAt (G t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := NeckCylinderModel) := by
  intro t ht x
  obtain ⟨n, hxn⟩ := hcover x
  let U := neckBuffer (δ n)
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen NeckCylinderModel U.isOpen)
  let j : ℕ → ℕ := fun i => rho i - N n
  have hj : Tendsto j atTop atTop :=
    (Filter.tendsto_sub_atTop_nat (N n)).comp hrho.tendsto_atTop
  have hjq : Tendsto (fun i => Q (j i + N n)) atTop atTop :=
    hQ.comp ((tendsto_add_atTop_nat (N n)).comp hj)
  have hqj : ∀ i, 0 < Q (j i + N n) := fun i => hQpos _
  have hpinchj : ∀ᶠ i in atTop, ∀ y : U, curvatureOperatorLowerBoundAt
      ((S n (j i)).base.metric t) y
      (metricAlgebraicCurvatureTensorAt ((S n (j i)).base.metric t) y)
      (rescalePinchingFunction (Q (j i + N n)) Phi
        (metricScalarAt ((S n (j i)).base.metric t) y)) := by
    exact hj.eventually (hpinching n t ht)
  have hconvU : MetricCInfConvergenceOnCompacts
      (fun i => (S n (j i)).base.metric t)
      ((G t).restrictOpen U)
      (roundCylinderMetric.restrictOpen U) := by
    intro K hK p η hη
    obtain ⟨k, hk⟩ := hconv n K hK p η hη
    exact ⟨k, fun i hi => hk i hi t ht⟩
  have hconeU :=
    FiniteHorn.curvatureOperator_nonnegative_of_metricCInf_admissible_pinching
      (fun i => (S n (j i)).base.metric t)
      ((G t).restrictOpen U) (roundCylinderMetric.restrictOpen U)
      hconvU hPhi (fun i => Q (j i + N n)) hqj hjq hpinchj ⟨x, hxn⟩
  exact (metricAlgebraicCurvatureTensorAt_restrictOpen_mem_curvatureOperatorNonnegativeCone_iff
    (G t) U ⟨x, hxn⟩).mp hconeU

private theorem ricci_nonnegative_and_complete_of_terminal_roundCylinder
    {a b : ℝ} (hab : a < b)
    (G : ℝ → SmoothRiemannianMetric NeckCylinderModel NeckCylinder)
    (hGb : G b = roundCylinderMetric)
    (hGsol : IsSolutionOn ({ base.metric := G } : SolutionOn (I := NeckCylinderModel)
      (M := NeckCylinder) (RealTimeInterval.closed a b hab.le)))
    (hnonneg : ∀ t ∈ Icc a b, ∀ x : NeckCylinder,
      metricAlgebraicCurvatureTensorAt (G t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := NeckCylinderModel)) :
    (∀ t ∈ Icc a b, ∀ x : NeckCylinder, ∀ v : TangentSpace NeckCylinderModel x,
      0 ≤ ricciTensor (G t) x v v) ∧
    (∀ t ∈ Icc a b, RiemannianMetricComplete (G t)) := by
  have hcompleteR : RiemannianMetricComplete roundCylinderMetric := by
    rw [roundCylinderMetric_eq_geometry]
    simpa only [PDE.RicciFlow.shrinkingCylinderMetric_zero] using
      (PDE.RicciFlow.shrinkingCylinderMetric_complete (E := ThreeSpace) 0)
  have hRic : ∀ t ∈ Icc a b, ∀ x : NeckCylinder,
      ∀ v : TangentSpace NeckCylinderModel x, 0 ≤ ricciTensor (G t) x v v := by
    intro t ht x v
    have h := metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (G t) x (hnonneg t ht x) v
    rwa [metricRicciAt_apply_eq_ricciTensor] at h
  let L : SolutionOn (I := NeckCylinderModel) (M := NeckCylinder)
      (RealTimeInterval.closed a b hab.le) := { base.metric := G }
  have hRicAt : ∀ s ∈ Ioo a b, ∀ x : NeckCylinder,
      ∀ v : TangentSpace NeckCylinderModel x, 0 ≤ L.ricciAt s x (vec2 v v) := by
    intro s hs x v
    change 0 ≤ metricRicciAt (G s) x (vec2 v v)
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact hRic s ⟨hs.1.le, hs.2.le⟩ x v
  have hcompleteb : RiemannianMetricComplete (L.base.metric b) := by
    change RiemannianMetricComplete (G b)
    rwa [hGb]
  have hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (G t) := by
    intro t ht
    exact complete_at_earlier_time_of_ricci_nonnegative L hGsol
      (Subset.rfl : Icc a b ⊆ (RealTimeInterval.closed a b hab.le).carrier)
      (Subset.rfl : Ioo a b ⊆ (RealTimeInterval.closed a b hab.le).regular)
      hRicAt hcompleteb ht
  exact ⟨hRic, hcomplete⟩

theorem exists_global_complete_nonnegative_neck_limit
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {D : RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer (δ n)) D)
    (hS : ∀ n i, IsSolutionOn (S n i))
    {a b : ℝ} (hab : a < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ico a b ⊆ D.regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).base.metric b)
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n)))
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n))))
    (hcurv : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc a b, ∀ x ∈ K, curvDerivNorm q ((S n i).base.metric t) x ≤ C)
    (N : ℕ → ℕ)
    (hcompat : ∀ n m t, t ∈ Icc a b →
      (fun i => ((S n (i - N n)).base.metric t).restrictOpenOfSubset
        (inf_le_left : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m (i - N m)).base.metric t).restrictOpenOfSubset
        (inf_le_right : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ m))))
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ n, ∀ t ∈ Icc a b, ∀ᶠ i in atTop, ∀ x : neckBuffer (δ n),
      curvatureOperatorLowerBoundAt ((S n i).base.metric t) x
        (metricAlgebraicCurvatureTensorAt ((S n i).base.metric t) x)
        (rescalePinchingFunction (Q (i + N n)) Phi
          (metricScalarAt ((S n i).base.metric t) x))) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∃ G : ℝ → SmoothRiemannianMetric NeckCylinderModel NeckCylinder,
        G b = roundCylinderMetric ∧
        IsSolutionOn ({ base.metric := G } : SolutionOn (I := NeckCylinderModel)
          (M := NeckCylinder) (RealTimeInterval.closed a b hab.le)) ∧
        (∀ t ∈ Icc a b, ∀ x : NeckCylinder,
          metricAlgebraicCurvatureTensorAt (G t) x ∈
            algebraicCurvatureOperatorNonnegativeCone (I := NeckCylinderModel)) ∧
        (∀ t ∈ Icc a b, ∀ x : NeckCylinder, ∀ v : TangentSpace NeckCylinderModel x,
          0 ≤ ricciTensor (G t) x v v) ∧
        (∀ t ∈ Icc a b, RiemannianMetricComplete (G t)) ∧
        ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
          ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc a b,
            metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
              ((G t).restrictOpen (neckBuffer (δ n)))
              (roundCylinderMetric.restrictOpen (neckBuffer (δ n))) < η := by
  have hcover : ∀ x : NeckCylinder, ∃ n, x ∈ (neckBuffer (δ n) : Set NeckCylinder) := by
    intro x
    apply mem_iUnion.mp
    rw [iUnion_neckBuffer_eq_univ_of_tendsto_zero hδ hδlim]
    exact mem_univ x
  obtain ⟨rho, hrho, G, hGb, hGsol, hconv⟩ :=
    exists_global_solution_subsequence_of_terminal_convergence_on_open_cover
      (fun n => neckBuffer (δ n)) hcover S hS roundCylinderMetric hab hslab hreg
      hterminal hcurv N hcompat
  have hnonneg := curvatureOperator_nonnegative_of_neck_metric_limits hcover S N rho hrho G
    hconv hPhi Q hQpos hQ hpinching
  obtain ⟨hRic, hcomplete⟩ :=
    ricci_nonnegative_and_complete_of_terminal_roundCylinder hab G hGb hGsol hnonneg
  exact ⟨rho, hrho, G, hGb, hGsol, hnonneg, hRic, hcomplete, hconv⟩

theorem normSq_rm_le_of_neck_metric_limits
    {δ : ℕ → ℝ}
    (hcover : ∀ x : NeckCylinder, ∃ n, x ∈ (neckBuffer (δ n) : Set NeckCylinder))
    {D : RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer (δ n)) D)
    {a b : ℝ} (N rho : ℕ → ℕ) (hrho : StrictMono rho)
    (G : ℝ → SmoothRiemannianMetric NeckCylinderModel NeckCylinder)
    (hconv : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
          ((G t).restrictOpen (neckBuffer (δ n)))
          (roundCylinderMetric.restrictOpen (neckBuffer (δ n))) < η)
    (hnonneg : ∀ t ∈ Icc a b, ∀ x : NeckCylinder,
      metricAlgebraicCurvatureTensorAt (G t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := NeckCylinderModel))
    {C : ℝ}
    (hbound : ∀ n, ∀ t ∈ Icc a b, ∀ x : neckBuffer (δ n), ∀ᶠ i in atTop,
      normSq0S ((S n i).base.metric t) x 4 (metricRm04At ((S n i).base.metric t) x) ≤ C) :
    ∀ t ∈ Icc a b, ∀ x : NeckCylinder,
      normSq0S (G t) x 4 (metricRm04At (G t) x) ≤ 100 ^ 2 * (9 * Real.sqrt C) ^ 2 := by
  intro t ht x
  obtain ⟨n, hxn⟩ := hcover x
  let U := neckBuffer (δ n)
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen NeckCylinderModel U.isOpen)
  let y : U := ⟨x, hxn⟩
  have hj : Tendsto (fun i => rho i - N n) atTop atTop :=
    (tendsto_sub_atTop_nat (N n)).comp hrho.tendsto_atTop
  have hconvU : MetricCInfConvergenceOnCompacts
      (fun i => (S n (rho i - N n)).base.metric t)
      ((G t).restrictOpen U) (roundCylinderMetric.restrictOpen U) := by
    intro K hK p η hη
    obtain ⟨k, hk⟩ := hconv n K hK p η hη
    exact ⟨k, fun i hi => hk i hi t ht⟩
  have hconeU :=
    (metricAlgebraicCurvatureTensorAt_restrictOpen_mem_curvatureOperatorNonnegativeCone_iff
      (G t) U y).mpr (hnonneg t ht x)
  have hR := normSq_rm_le_of_metricCP_of_curvatureOperator_nonnegative
    (fun i => (S n (rho i - N n)).base.metric t)
    ((G t).restrictOpen U) (roundCylinderMetric.restrictOpen U) y
    (hconvU {y} isCompact_singleton 2)
    (by simp [Module.finrank_prod]) hconeU
    (hj.eventually (hbound n t ht y))
  have hrm : metricRm04At ((G t).restrictOpen U) y = metricRm04At (G t) x := by
    ext slots
    exact curvCovDeriv_restrictOpen (G t) U 0 y slots
  rw [normSq0S_restrictOpen_apply, hrm] at hR
  exact hR


theorem exists_global_complete_nonnegative_neck_limit_of_curvature_bound
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {D : RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer (δ n)) D)
    (hS : ∀ n i, IsSolutionOn (S n i))
    {a b : ℝ} (hab : a < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ico a b ⊆ D.regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).base.metric b)
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n)))
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n))))
    (hcurv : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc a b, ∀ x ∈ K, curvDerivNorm q ((S n i).base.metric t) x ≤ C)
    (N : ℕ → ℕ)
    (hcompat : ∀ n m t, t ∈ Icc a b →
      (fun i => ((S n (i - N n)).base.metric t).restrictOpenOfSubset
        (inf_le_left : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m (i - N m)).base.metric t).restrictOpenOfSubset
        (inf_le_right : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ m))))
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ n, ∀ t ∈ Icc a b, ∀ᶠ i in atTop, ∀ x : neckBuffer (δ n),
      curvatureOperatorLowerBoundAt ((S n i).base.metric t) x
        (metricAlgebraicCurvatureTensorAt ((S n i).base.metric t) x)
        (rescalePinchingFunction (Q (i + N n)) Phi
          (metricScalarAt ((S n i).base.metric t) x)))
    {C : ℝ}
    (hbound : ∀ n, ∀ t ∈ Icc a b, ∀ x : neckBuffer (δ n), ∀ᶠ i in atTop,
      normSq0S ((S n i).base.metric t) x 4 (metricRm04At ((S n i).base.metric t) x) ≤ C) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∃ G : ℝ → SmoothRiemannianMetric NeckCylinderModel NeckCylinder,
        G b = roundCylinderMetric ∧
        IsSolutionOn ({ base.metric := G } : SolutionOn (I := NeckCylinderModel)
          (M := NeckCylinder) (RealTimeInterval.closed a b hab.le)) ∧
        (∀ t ∈ Icc a b, ∀ x : NeckCylinder,
          metricAlgebraicCurvatureTensorAt (G t) x ∈
            algebraicCurvatureOperatorNonnegativeCone (I := NeckCylinderModel)) ∧
        (∀ t ∈ Icc a b, ∀ x : NeckCylinder, ∀ v : TangentSpace NeckCylinderModel x,
          0 ≤ ricciTensor (G t) x v v) ∧
        (∀ t ∈ Icc a b, RiemannianMetricComplete (G t)) ∧
        (∀ t ∈ Icc a b, ∀ x : NeckCylinder,
          normSq0S (G t) x 4 (metricRm04At (G t) x) ≤ 100 ^ 2 * (9 * Real.sqrt C) ^ 2) ∧
        ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
          ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc a b,
            metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
              ((G t).restrictOpen (neckBuffer (δ n)))
              (roundCylinderMetric.restrictOpen (neckBuffer (δ n))) < η := by
  obtain ⟨rho, hrho, G, hGb, hGsol, hnonneg, hRic, hcomplete, hconv⟩ :=
    exists_global_complete_nonnegative_neck_limit hδ hδlim S hS hab hslab hreg
      hterminal hcurv N hcompat hPhi Q hQpos hQ hpinching
  have hcover : ∀ x : NeckCylinder, ∃ n, x ∈ (neckBuffer (δ n) : Set NeckCylinder) := by
    intro x
    apply mem_iUnion.mp
    rw [iUnion_neckBuffer_eq_univ_of_tendsto_zero hδ hδlim]
    exact mem_univ x
  refine ⟨rho, hrho, G, hGb, hGsol, hnonneg, hRic, hcomplete, ?_, hconv⟩
  exact normSq_rm_le_of_neck_metric_limits hcover S N rho hrho G hconv hnonneg hbound


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/CylinderPinchingLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/Cylindrical.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open Set Filter Bundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology

private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp⟩

variable {δ : ℕ → ℝ}

theorem exists_subsequence_converges_to_shrinkingCylinder_of_neck_terminal_convergence
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {D : RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer (δ n)) D)
    (hS : ∀ n i, IsSolutionOn (S n i))
    {a : ℝ} (ha : a < 0)
    (hslab : Icc a 0 ⊆ D.carrier) (hreg : Ico a 0 ⊆ D.regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).base.metric 0)
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n)))
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n))))
    (hcurv : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc a 0, ∀ x ∈ K, curvDerivNorm q ((S n i).base.metric t) x ≤ C)
    (N : ℕ → ℕ)
    (hcompat : ∀ n m t, t ∈ Icc a 0 →
      (fun i => ((S n (i - N n)).base.metric t).restrictOpenOfSubset
        (inf_le_left : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m (i - N m)).base.metric t).restrictOpenOfSubset
        (inf_le_right : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ m))))
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ n, ∀ t ∈ Icc a 0, ∀ᶠ i in atTop, ∀ x : neckBuffer (δ n),
      curvatureOperatorLowerBoundAt ((S n i).base.metric t) x
        (metricAlgebraicCurvatureTensorAt ((S n i).base.metric t) x)
        (rescalePinchingFunction (Q (i + N n)) Phi
          (metricScalarAt ((S n i).base.metric t) x)))
    {C : ℝ}
    (hbound : ∀ n, ∀ t ∈ Icc a 0, ∀ x : neckBuffer (δ n), ∀ᶠ i in atTop,
      normSq0S ((S n i).base.metric t) x 4 (metricRm04At ((S n i).base.metric t) x) ≤ C) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc a 0,
          metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
            ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen (neckBuffer (δ n)))
            (roundCylinderMetric.restrictOpen (neckBuffer (δ n))) < η := by
  obtain ⟨rho, hrho, G, hGzero, hGsol, hcone, _, _, hRm, hconv⟩ :=
    exists_global_complete_nonnegative_neck_limit_of_curvature_bound
      hδ hδlim S hS ha hslab hreg hterminal hcurv N hcompat hPhi Q hQpos hQ hpinching hbound
  let T : SolutionOn (I := NeckCylinderModel) (M := NeckCylinder)
      (RealTimeInterval.closed a 0 ha.le) := { base.metric := G }
  have hzero : T.family.metric 0 = Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2) :=
    hGzero.trans roundCylinderMetric_eq_geometry
  have hmodel := metric_eq_shrinkingCylinderMetric_of_terminal_roundCylinderMetric
    T hGsol ha Subset.rfl Subset.rfl hcone
    ⟨100 ^ 2 * (9 * Real.sqrt C) ^ 2, by positivity, hRm⟩ hzero
  refine ⟨rho, hrho, ?_⟩
  intro n K hK p η hη
  obtain ⟨j, hj⟩ := hconv n K hK p η hη
  refine ⟨j, fun i hi t ht => ?_⟩
  have h := hj i hi t ht
  have heq : G t = PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t := hmodel t ht
  rwa [heq] at h

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/Cylindrical.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/CylinderBackwardConvergence.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp⟩

private theorem exists_nat_mul_bounds_of_pos {h a b : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a + 2 * h ≤ b) :
    ∃ N : ℕ, 0 < N ∧ a ≤ (N : ℝ) * h ∧ ((N : ℝ) + 1) * h < b := by
  refine ⟨⌈a / h⌉₊, Nat.ceil_pos.mpr (div_pos ha hh), ?_, ?_⟩
  · exact (div_le_iff₀ hh).mp (Nat.le_ceil (a / h))
  · have hc := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ha.le hh.le)) hh
    have hcancel : a / h * h = a := div_mul_cancel₀ a hh.ne'
    nlinarith

private theorem exists_nat_mul_step_bounds_of_lt (C : ℝ≥0) {L T : ℝ}
    (hL : 0 < L) (hLT : L < T) :
    ∃ C' : ℝ≥0, C ≤ C' ∧
      let h : ℝ := (12 * ((C' : ℝ) + 1))⁻¹ / 2
      ∃ N : ℕ, 0 < N ∧ L ≤ (N : ℝ) * h ∧ ((N : ℝ) + 1) * h < T ∧
        ∀ n : ℕ, n < N → -T ≤ -((n : ℝ) * h) - 2 * h := by
  have hgap : 0 < T - L := sub_pos.mpr hLT
  let C' : ℝ≥0 := C + ⟨(T - L)⁻¹, (inv_pos.mpr hgap).le⟩
  have hCC' : C ≤ C' := le_add_of_nonneg_right zero_le
  have hC' : (T - L)⁻¹ ≤ (C' : ℝ) := by
    change (T - L)⁻¹ ≤ (C : ℝ) + (T - L)⁻¹
    exact le_add_of_nonneg_left C.coe_nonneg
  let h : ℝ := (12 * ((C' : ℝ) + 1))⁻¹ / 2
  have hh : 0 < h := by dsimp only [h]; positivity
  have hwidth : 2 * h ≤ T - L := by
    have hi : (12 * ((C' : ℝ) + 1))⁻¹ ≤ ((T - L)⁻¹)⁻¹ :=
      inv_anti₀ (inv_pos.mpr hgap) (by nlinarith [C'.coe_nonneg])
    simp only [inv_inv] at hi
    dsimp only [h]
    linarith
  obtain ⟨N, hN, hlower, hupper⟩ :=
    exists_nat_mul_bounds_of_pos hh hL (show L + 2 * h ≤ T by linarith)
  refine ⟨C', hCC', N, hN, hlower, hupper, ?_⟩
  intro n hn
  have hn' : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  have hmul := mul_le_mul_of_nonneg_right hn' hh.le
  change -T ≤ -((n : ℝ) * h) - 2 * h
  nlinarith

private theorem cylinder_reset_bounds_on_subinterval
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) {D : RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer (δ n)) D)
    (hS : ∀ n i, IsSolutionOn (S n i))
    {T : ℝ} (hslab : Icc (-T) 0 ⊆ D.carrier) (hreg : Ioo (-T) 0 ⊆ D.regular)
    (C : ℝ≥0) (q Q : ℕ → ℝ) (hq : ∀ᶠ i in atTop, q i ≤ 1)
    (hQ : Tendsto Q atTop atTop)
    (hderiv : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-T) 0,
        q i < (S n i).scalar t x →
        |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
          C * (S n i).scalar t x ^ 2)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ i in atTop, PhiAlmostNonnegative (S n i)
      (Icc (-T) 0) (rescalePinchingFunction (Q i) Phi))
    {h : ℝ} (he : (12 * ((C : ℝ) + 1))⁻¹ = 2 * h)
    (rho : ℕ → ℕ) (hrho : StrictMono rho) (b : ℝ) (hb : b ≤ 0)
    (hbT : -T ≤ b - 2 * h)
    (hc : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → MetricCPConvergenceOn K 2
      (fun i => (S n (rho i)).base.metric b)
      ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) b).restrictOpen
        (neckBuffer (δ n))) (roundCylinderMetric.restrictOpen (neckBuffer (δ n)))) :
    ∀ n,
      (∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
        ∀ t ∈ Icc (b - 2 * h) b, ∀ x ∈ K,
          curvDerivNormSq 0 ((S n (rho i)).base.metric t) x ≤ (12 * Real.sqrt 3) ^ 2) ∧
      (∀ K : Set (neckBuffer (δ n)), IsCompact K → ∃ B : ℕ → ℝ, (∀ p, 0 ≤ B p) ∧
        ∀ᶠ i in atTop, ∀ p : ℕ, ∀ t ∈ Icc (b - h) b,
          ∀ x ∈ K, curvDerivNorm p ((S n (rho i)).base.metric t) x ≤ B p) := by
  intro n
  have ht : Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b ⊆ Icc (-T) 0 := by
    rw [he]
    intro t ht
    exact ⟨hbT.trans ht.1, ht.2.trans hb⟩
  have htreg : Ioo (b - (12 * ((C : ℝ) + 1))⁻¹) b ⊆ Ioo (-T) 0 := by
    rw [he]
    intro t ht
    exact ⟨hbT.trans_lt ht.1, ht.2.trans_le hb⟩
  have hd : ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (b - (12 * ((C : ℝ) + 1))⁻¹) b,
        q (rho i) < (S n (rho i)).scalar t x →
        |derivWithin (fun s => (S n (rho i)).scalar s x) (Iic t) t| ≤
          C * (S n (rho i)).scalar t x ^ 2 := by
    intro K hK
    exact (hrho.tendsto_atTop.eventually (hderiv n K hK)).mono
      fun i hi x hx t ht hq => hi x hx t (htreg ht) hq
  have hp : ∀ᶠ i in atTop, PhiAlmostNonnegative (S n (rho i))
      (Icc (b - (12 * ((C : ℝ) + 1))⁻¹) b) (rescalePinchingFunction (Q (rho i)) Phi) :=
    (hrho.tendsto_atTop.eventually (hpinch n)).mono fun i hi t htt x => hi t (ht htt) x
  have hr := exists_curvature_derivative_bounds_before_time_of_cylinder_convergence
    (hδ n) hb (fun i => S n (rho i)) (fun i => hS n (rho i)) C
    (ht.trans hslab) (fun t hti => hreg (htreg hti))
    (hc n) (fun i => q (rho i)) (fun i => Q (rho i))
    (hrho.tendsto_atTop.eventually hq) (hQ.comp hrho.tendsto_atTop) hd hPhi hp
  simpa only [he, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hr

private theorem exists_subsequence_cylinder_convergence_on_finite_steps
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {D : RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer (δ n)) D)
    (hS : ∀ n i, IsSolutionOn (S n i))
    {T : ℝ} (hslab : Icc (-T) 0 ⊆ D.carrier) (hreg : Ioo (-T) 0 ⊆ D.regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).base.metric 0)
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n)))
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n))))
    (hcompat : ∀ n m t, t ∈ Icc (-T) 0 →
      (fun i => ((S n i).base.metric t).restrictOpenOfSubset
        (inf_le_left : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m i).base.metric t).restrictOpenOfSubset
        (inf_le_right : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ m))))
    (C : ℝ≥0) (q Q : ℕ → ℝ) (hq : ∀ᶠ i in atTop, q i ≤ 1)
    (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hderiv : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-T) 0,
        q i < (S n i).scalar t x →
        |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
          C * (S n i).scalar t x ^ 2)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ i in atTop, PhiAlmostNonnegative (S n i)
      (Icc (-T) 0) (rescalePinchingFunction (Q i) Phi))
    {h : ℝ} (hh : h = (12 * ((C : ℝ) + 1))⁻¹ / 2)
    {N : ℕ} (hNpos : 0 < N) (hN : ((N : ℝ) + 1) * h ≤ T) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-(N : ℝ) * h) 0,
          metricDerivNormSupOn K p ((S n (rho i)).base.metric t)
            ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen
              (neckBuffer (δ n)))
            (roundCylinderMetric.restrictOpen (neckBuffer (δ n))) < η := by
  have hhpos : 0 < h := by rw [hh]; positivity
  have he : (12 * ((C : ℝ) + 1))⁻¹ = 2 * h := by rw [hh]; ring
  have hsource : 2 * h ≤ T := by
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
    nlinarith
  let Conv := fun (rho : ℕ → ℕ) (a : ℝ) =>
    ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc a 0,
        metricDerivNormSupOn K p ((S n (rho i)).base.metric t)
          ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen
            (neckBuffer (δ n)))
          (roundCylinderMetric.restrictOpen (neckBuffer (δ n))) < η
  let Curv := fun (rho : ℕ → ℕ) (a : ℝ) =>
    ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ p : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc a 0, ∀ x ∈ K, curvDerivNorm p ((S n (rho i)).base.metric t) x ≤ B
  let Bound := fun (rho : ℕ → ℕ) (a : ℝ) =>
    ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ t ∈ Icc a 0, ∀ x ∈ K,
        curvDerivNormSq 0 ((S n (rho i)).base.metric t) x ≤ (12 * Real.sqrt 3) ^ 2
  have hreset := cylinder_reset_bounds_on_subinterval hδ S hS hslab hreg C q Q hq hQ
    hderiv hPhi hpinch he
  have hind : ∀ k : ℕ, k ≤ N → ∃ rho : ℕ → ℕ, StrictMono rho ∧
      Conv rho (-(k : ℝ) * h) ∧ Curv rho (-(k : ℝ) * h) ∧ Bound rho (-(k : ℝ) * h) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hc : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → MetricCPConvergenceOn K 2
          (fun i => (S n i).base.metric 0)
          ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) 0).restrictOpen
            (neckBuffer (δ n))) (roundCylinderMetric.restrictOpen (neckBuffer (δ n))) := by
        intro n K hK
        simpa only [PDE.RicciFlow.shrinkingCylinderMetric_zero,
          ← roundCylinderMetric_eq_geometry] using hterminal n K hK 2
      have hr := hreset id strictMono_id 0 le_rfl (by linarith) hc
      refine ⟨id, strictMono_id, ?_, ?_, ?_⟩
      · intro n K hK p η hη
        obtain ⟨j, hj⟩ := hterminal n K hK p η hη
        refine ⟨j, fun i hi t ht => ?_⟩
        have ht0 : t = 0 := by simpa using ht
        subst t
        simpa only [PDE.RicciFlow.shrinkingCylinderMetric_zero,
          ← roundCylinderMetric_eq_geometry, id_eq] using hj i hi
      · intro n K hK p
        obtain ⟨B, hB, hbound⟩ := (hr n).2 K hK
        refine ⟨B p, hB p, hbound.mono ?_⟩
        intro i hi t ht x hx
        have ht0 : t = 0 := by simpa using ht
        subst t
        exact hi p 0 ⟨by linarith, le_rfl⟩ x hx
      · intro n K hK
        apply ((hr n).1 K hK).mono
        intro i hi t ht x hx
        have ht0 : t = 0 := by simpa using ht
        subst t
        exact hi 0 ⟨by linarith, le_rfl⟩ x hx
    | succ k ih =>
      intro hk
      obtain ⟨rho, hrho, hconv, hcurv, hbound⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
      have hkreal : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hb : -(k : ℝ) * h ≤ 0 := by nlinarith
      have hbT : -T ≤ -(k : ℝ) * h - 2 * h := by nlinarith
      have hc : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → MetricCPConvergenceOn K 2
          (fun i => (S n (rho i)).base.metric (-(k : ℝ) * h))
          ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) (-(k : ℝ) * h)).restrictOpen
            (neckBuffer (δ n))) (roundCylinderMetric.restrictOpen (neckBuffer (δ n))) := by
        intro n K hK η hη
        obtain ⟨j, hj⟩ := hconv n K hK 2 η hη
        exact ⟨j, fun i hi => hj i hi _ ⟨le_rfl, hb⟩⟩
      have hr := hreset rho hrho _ hb hbT hc
      have hnew : -(k + 1 : ℝ) * h < 0 := by nlinarith
      have hnewT : -T < -(k + 1 : ℝ) * h := by nlinarith
      have hcurv' : Curv rho (-(k + 1 : ℝ) * h) := by
        intro n K hK p
        obtain ⟨B, hB, hBbound⟩ := (hr n).2 K hK
        obtain ⟨A, hA, hAbound⟩ := hcurv n K hK p
        refine ⟨max A (B p), le_max_of_le_left hA, ?_⟩
        filter_upwards [hAbound, hBbound] with i hiA hiB t ht x hx
        by_cases htk : t ≤ -(k : ℝ) * h
        · exact (hiB p t ⟨by linarith [ht.1], htk⟩ x hx).trans (le_max_right _ _)
        · exact (hiA t ⟨(lt_of_not_ge htk).le, ht.2⟩ x hx).trans (le_max_left _ _)
      have hbound' : Bound rho (-(k + 1 : ℝ) * h) := by
        intro n K hK
        filter_upwards [hbound n K hK, (hr n).1 K hK] with i hiA hiB t ht x hx
        by_cases htk : t ≤ -(k : ℝ) * h
        · exact hiB t ⟨by linarith [ht.1], htk⟩ x hx
        · exact hiA t ⟨(lt_of_not_ge htk).le, ht.2⟩ x hx
      have hcompat' : ∀ n m t, t ∈ Icc (-(k + 1 : ℝ) * h) 0 →
          (fun i => ((S n (rho (i - 0))).base.metric t).restrictOpenOfSubset
            (inf_le_left : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ n))) =ᶠ[atTop]
          (fun i => ((S m (rho (i - 0))).base.metric t).restrictOpenOfSubset
            (inf_le_right : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ m))) := by
        intro n m t ht
        filter_upwards [hrho.tendsto_atTop.eventually
          (hcompat n m t ⟨hnewT.le.trans ht.1, ht.2⟩)] with i hi
        exact hi
      have hpinch' : ∀ n, ∀ t ∈ Icc (-(k + 1 : ℝ) * h) 0, ∀ᶠ i in atTop,
          ∀ x : neckBuffer (δ n), curvatureOperatorLowerBoundAt ((S n (rho i)).base.metric t) x
            (metricAlgebraicCurvatureTensorAt ((S n (rho i)).base.metric t) x)
            (rescalePinchingFunction (Q (rho (i + 0))) Phi
              (metricScalarAt ((S n (rho i)).base.metric t) x)) := by
        intro n t ht
        exact (hrho.tendsto_atTop.eventually (hpinch n)).mono
          fun i hi x => hi t ⟨hnewT.le.trans ht.1, ht.2⟩ x
      have hbound'' : ∀ n, ∀ t ∈ Icc (-(k + 1 : ℝ) * h) 0,
          ∀ x : neckBuffer (δ n), ∀ᶠ i in atTop,
            normSq0S ((S n (rho i)).base.metric t) x 4
              (metricRm04At ((S n (rho i)).base.metric t) x) ≤ (12 * Real.sqrt 3) ^ 2 := by
        intro n t ht x
        exact (hbound' n {x} isCompact_singleton).mono
          fun i hi => hi t ht x (mem_singleton x)
      obtain ⟨psi, hpsi, hpsiConv⟩ :=
        exists_subsequence_converges_to_shrinkingCylinder_of_neck_terminal_convergence
          hδ hδlim (fun n i => S n (rho i)) (fun n i => hS n (rho i)) hnew
          (fun t ht => hslab ⟨hnewT.le.trans ht.1, ht.2⟩)
          (fun t ht => hreg ⟨hnewT.trans_le ht.1, ht.2⟩)
          (fun n => (hterminal n).comp_subseq hrho) hcurv' (fun _ => 0) hcompat'
          hPhi (fun i => Q (rho i)) (fun i => hQpos (rho i))
          (hQ.comp hrho.tendsto_atTop) hpinch' hbound''
      refine ⟨rho ∘ psi, hrho.comp hpsi, ?_, ?_, ?_⟩
      · dsimp only [Conv]
        simpa only [Nat.cast_succ, Nat.sub_zero, Function.comp_apply] using hpsiConv
      · intro n K hK p
        obtain ⟨B, hB, hBb⟩ := hcurv' n K hK p
        refine ⟨B, hB, ?_⟩
        simpa only [Nat.cast_succ, Function.comp_apply] using hpsi.tendsto_atTop.eventually hBb
      · intro n K hK
        simpa only [Nat.cast_succ, Function.comp_apply] using
          hpsi.tendsto_atTop.eventually (hbound' n K hK)
  obtain ⟨rho, hrho, hconv, _, _⟩ := hind N le_rfl
  exact ⟨rho, hrho, hconv⟩

private theorem exists_subsequence_cylinder_convergence_on_subinterval_of_aligned_sources
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {D : RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer (δ n)) D)
    (hS : ∀ n i, IsSolutionOn (S n i))
    {L T : ℝ} (hL : 0 < L) (hLT : L < T)
    (hslab : Icc (-T) 0 ⊆ D.carrier) (hreg : Ioo (-T) 0 ⊆ D.regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).base.metric 0)
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n)))
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n))))
    (hcompat : ∀ n m t, t ∈ Icc (-T) 0 →
      (fun i => ((S n i).base.metric t).restrictOpenOfSubset
        (inf_le_left : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m i).base.metric t).restrictOpenOfSubset
        (inf_le_right : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ m))))
    (C : ℝ≥0) (q Q : ℕ → ℝ) (hq : ∀ᶠ i in atTop, q i ≤ 1)
    (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hderiv : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-T) 0,
        q i < (S n i).scalar t x →
        |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
          C * (S n i).scalar t x ^ 2)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ i in atTop, PhiAlmostNonnegative (S n i)
      (Icc (-T) 0) (rescalePinchingFunction (Q i) Phi)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-L) 0,
          metricDerivNormSupOn K p ((S n (rho i)).base.metric t)
            ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen
              (neckBuffer (δ n)))
            (roundCylinderMetric.restrictOpen (neckBuffer (δ n))) < η := by
  obtain ⟨C', hCC', N, hNpos, hNL, hNT, _⟩ := exists_nat_mul_step_bounds_of_lt C hL hLT
  let h : ℝ := (12 * ((C' : ℝ) + 1))⁻¹ / 2
  have hderiv' : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-T) 0,
        q i < (S n i).scalar t x →
        |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
          C' * (S n i).scalar t x ^ 2 := by
    intro n K hK
    apply (hderiv n K hK).mono
    intro i hi x hx t ht hqi
    exact (hi x hx t ht hqi).trans
      (mul_le_mul_of_nonneg_right (show (C : ℝ) ≤ C' from hCC') (sq_nonneg _))
  obtain ⟨rho, hrho, hconv⟩ := exists_subsequence_cylinder_convergence_on_finite_steps
    hδ hδlim S hS hslab hreg hterminal hcompat C' q Q hq hQpos hQ hderiv' hPhi hpinch
    (h := h) rfl hNpos hNT.le
  refine ⟨rho, hrho, ?_⟩
  intro n K hK p η hη
  obtain ⟨j, hj⟩ := hconv n K hK p η hη
  refine ⟨j, fun i hi t ht => hj i hi t ⟨?_, ht.2⟩⟩
  change -(N : ℝ) * h ≤ t
  change L ≤ (N : ℝ) * h at hNL
  linarith [ht.1]

theorem exists_subsequence_converges_to_shrinkingCylinder_on_subinterval_of_scalar_deriv_bound
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {D : RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer (δ n)) D)
    (hS : ∀ n i, IsSolutionOn (S n i))
    {L T : ℝ} (hL : 0 < L) (hLT : L < T)
    (hslab : Icc (-T) 0 ⊆ D.carrier) (hreg : Ioo (-T) 0 ⊆ D.regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).base.metric 0)
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n)))
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n))))
    (N : ℕ → ℕ)
    (hcompat : ∀ n m t, t ∈ Icc (-T) 0 →
      (fun i => ((S n (i - N n)).base.metric t).restrictOpenOfSubset
        (inf_le_left : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m (i - N m)).base.metric t).restrictOpenOfSubset
        (inf_le_right : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ m))))
    (C : ℝ≥0) (q Q : ℕ → ℝ) (hq : ∀ᶠ i in atTop, q i ≤ 1)
    (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hderiv : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-T) 0,
        q (i + N n) < (S n i).scalar t x →
        |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
          C * (S n i).scalar t x ^ 2)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ i in atTop, PhiAlmostNonnegative (S n i)
      (Icc (-T) 0) (rescalePinchingFunction (Q (i + N n)) Phi)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-L) 0,
          metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
            ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen
              (neckBuffer (δ n)))
            (roundCylinderMetric.restrictOpen (neckBuffer (δ n))) < η := by
  let S' := fun n i => S n (i - N n)
  have hterminal' : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S' n i).base.metric 0)
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n)))
      (roundCylinderMetric.restrictOpen (neckBuffer (δ n))) := by
    intro n K hK p η hη
    obtain ⟨j, hj⟩ := hterminal n K hK p η hη
    exact ⟨j + N n, fun i hi => hj (i - N n) (by omega)⟩
  have hderiv' : ∀ n, ∀ K : Set (neckBuffer (δ n)), IsCompact K → ∀ᶠ i in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-T) 0,
        q i < (S' n i).scalar t x →
        |derivWithin (fun s => (S' n i).scalar s x) (Iic t) t| ≤
          C * (S' n i).scalar t x ^ 2 := by
    intro n K hK
    filter_upwards [(tendsto_sub_atTop_nat (N n)).eventually (hderiv n K hK),
      eventually_ge_atTop (N n)] with i hi hNi
    rwa [Nat.sub_add_cancel hNi] at hi
  have hpinch' : ∀ n, ∀ᶠ i in atTop, PhiAlmostNonnegative (S' n i)
      (Icc (-T) 0) (rescalePinchingFunction (Q i) Phi) := by
    intro n
    filter_upwards [(tendsto_sub_atTop_nat (N n)).eventually (hpinch n),
      eventually_ge_atTop (N n)] with i hi hNi
    rwa [Nat.sub_add_cancel hNi] at hi
  exact exists_subsequence_cylinder_convergence_on_subinterval_of_aligned_sources
    hδ hδlim S' (fun n i => hS n (i - N n)) hL hLT hslab hreg hterminal'
    hcompat C q Q hq hQpos hQ hderiv' hPhi hpinch'

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/CylinderBackwardConvergence.lean ======
