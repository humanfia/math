-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/MetricExtension/GramDensity.lean, DifferentialGeometry/Tensor/LinearAlgebra/Matrix/ScalarInverse.lean, DifferentialGeometry/Analysis/Matrix/SqrtDeterminantScaling.lean, DifferentialGeometry/Geometry/Metric/Pullback/AffineCoefficients.lean, DifferentialGeometry/Topology/Manifold/ClosedCellChart.lean, DifferentialGeometry/Geometry/Metric/Family/ClosedCellPullback.lean, DifferentialGeometry/Topology/Handle/ClosedCell/InteriorCoordinates.lean, DifferentialGeometry/Analysis/Elliptic/MetricExtension/ClosedCellCoefficients.lean, DifferentialGeometry/Analysis/Elliptic/MetricExtension/ClosedCellDensity.lean, DifferentialGeometry/Analysis/Elliptic/MetricExtension/ClosedCellAffineDensity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.MetricExtension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Add
import Submission.DG.Geometry.Metric.Pullback.Coefficients
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Submission.DG.Topology.Manifold.ClosedBall
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Geometry.Metric.Family.Pullback
import Submission.DG.Geometry.Metric.Pullback.Immersion
import Submission.DG.Geometry.Connection.LeviCivita.Koszul.Formula
import Submission.DG.Topology.Handle.Manifold
import Submission.DG.Analysis.Elliptic.MetricExtension.PullbackGram
import Mathlib.Tactic.Abel

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/MetricExtension/GramDensity.lean ======
section


noncomputable section

open Manifold
open scoped ContDiff Matrix

namespace DifferentialGeometry.Analysis.Laplacian.MetricExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem densityOnEuclid_eq_sqrt_det
    (g : SmoothRiemannianMetric I M) (α : M) (y : EuclN) :
    densityOnEuclid g α y = Real.sqrt (Matrix.of (fun i j => gramOnEuclid g α i j y)).det := rfl

theorem invGramOnEuclid_eq_matrix_inv
    (g : SmoothRiemannianMetric I M) (α : M) (i j : Fin (Module.finrank ℝ E))
    (y : EuclN) :
    invGramOnEuclid g α i j y = (Matrix.of (fun k l => gramOnEuclid g α k l y))⁻¹ i j := rfl

theorem weightedInvGramOnEuclid_eq_sqrt_det_mul_inv
    (g : SmoothRiemannianMetric I M) (α : M) (i j : Fin (Module.finrank ℝ E))
    (y : EuclN) :
    weightedInvGramOnEuclid g α i j y =
      Real.sqrt (Matrix.of (fun k l => gramOnEuclid g α k l y)).det *
        (Matrix.of (fun k l => gramOnEuclid g α k l y))⁻¹ i j := rfl

end DifferentialGeometry.Analysis.Laplacian.MetricExtension
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/MetricExtension/GramDensity.lean ======

-- ====== begin DifferentialGeometry/Tensor/LinearAlgebra/Matrix/ScalarInverse.lean ======
section


noncomputable section

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]

theorem inv_smul_field (G : Matrix ι ι 𝕜) (c : 𝕜) :
    (c • G)⁻¹ = c⁻¹ • G⁻¹ := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  by_cases hG : IsUnit G.det
  · let : Invertible c := invertibleOfNonzero hc
    simpa only [invOf_eq_inv] using Matrix.inv_smul G c hG
  · have hscaled : ¬IsUnit (c • G).det := by
      intro hs
      apply hG
      rw [Matrix.det_smul] at hs
      exact isUnit_of_mul_isUnit_right hs
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hscaled,
      Matrix.nonsing_inv_apply_not_isUnit _ hG, smul_zero]

end Matrix
end
end
-- ====== end DifferentialGeometry/Tensor/LinearAlgebra/Matrix/ScalarInverse.lean ======

-- ====== begin DifferentialGeometry/Analysis/Matrix/SqrtDeterminantScaling.lean ======
section


noncomputable section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sqrt_det_sq_smul (G : Matrix ι ι ℝ) (r : ℝ) :
    Real.sqrt ((r ^ 2 • G).det) =
      |r| ^ Fintype.card ι * Real.sqrt G.det := by
  have hpow : (r ^ 2) ^ Fintype.card ι = (r ^ Fintype.card ι) ^ 2 := by
    simp only [← pow_mul, Nat.mul_comm]
  rw [Matrix.det_smul, hpow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_pow]

theorem sqrt_det_sq_smul_of_nonneg (G : Matrix ι ι ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt ((r ^ 2 • G).det) =
      r ^ Fintype.card ι * Real.sqrt G.det := by
  rw [sqrt_det_sq_smul, abs_of_nonneg hr]

theorem sqrt_det_mul_inv_sq_smul (G : Matrix ι ι ℝ) (r : ℝ) (i j : ι) :
    Real.sqrt ((r ^ 2 • G).det) * ((r ^ 2 • G)⁻¹) i j =
      (|r| ^ Fintype.card ι / r ^ 2) * (Real.sqrt G.det * G⁻¹ i j) := by
  rw [sqrt_det_sq_smul, inv_smul_field]
  change (|r| ^ Fintype.card ι * Real.sqrt G.det) * ((r ^ 2)⁻¹ * G⁻¹ i j) = _
  simp only [div_eq_mul_inv]
  ring

theorem sqrt_det_mul_inv_sq_smul_of_nonneg (G : Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r) (i j : ι) :
    Real.sqrt ((r ^ 2 • G).det) * ((r ^ 2 • G)⁻¹) i j =
      (r ^ Fintype.card ι / r ^ 2) * (Real.sqrt G.det * G⁻¹ i j) := by
  rw [sqrt_det_mul_inv_sq_smul, abs_of_nonneg hr]

end Matrix
end
end
-- ====== end DifferentialGeometry/Analysis/Matrix/SqrtDeterminantScaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Pullback/AffineCoefficients.lean ======
section


noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {V E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem pullbackMetricCoefficients_comp_add_smul
    (g : SmoothRiemannianMetric I M) {f : V → M} (b : V) (r : ℝ) {y : V}
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f (b + r • y)) (v w : V) :
    pullbackMetricCoefficients g (fun z => f (b + r • z)) y v w =
      r ^ 2 * pullbackMetricCoefficients g f (b + r • y) v w := by
  let S : V → V := fun z => b + r • z
  have hS : HasFDerivAt S (r • ContinuousLinearMap.id ℝ V) y :=
    ((hasFDerivAt_id y).const_smul r).const_add b
  have hchain :
      (mfderiv 𝓘(ℝ, V) I (fun z => f (b + r • z)) y : V →L[ℝ] E) =
        (mfderiv 𝓘(ℝ, V) I f (b + r • y) : V →L[ℝ] E).comp
          (r • ContinuousLinearMap.id ℝ V) := by
    have hc := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := I)
      y hf hS.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hS.fderiv] at hc
    exact hc
  have hderiv (u : V) :
      (mfderiv 𝓘(ℝ, V) I (fun z => f (b + r • z)) y : V →L[ℝ] E) u =
        r • (mfderiv 𝓘(ℝ, V) I f (b + r • y) : V →L[ℝ] E) u := by
    calc
      (mfderiv 𝓘(ℝ, V) I (fun z => f (b + r • z)) y : V →L[ℝ] E) u =
          (mfderiv 𝓘(ℝ, V) I f (b + r • y) : V →L[ℝ] E) (r • u) :=
        congrArg (fun L : V →L[ℝ] E => L u) hchain
      _ = r • (mfderiv 𝓘(ℝ, V) I f (b + r • y) : V →L[ℝ] E) u :=
        map_smul _ _ _
  simp only [pullbackMetricCoefficients_apply]
  change (g.inner (f (b + r • y)) : E →L[ℝ] E →L[ℝ] ℝ)
      ((mfderiv 𝓘(ℝ, V) I (fun z => f (b + r • z)) y : V →L[ℝ] E) v)
      ((mfderiv 𝓘(ℝ, V) I (fun z => f (b + r • z)) y : V →L[ℝ] E) w) =
    r ^ 2 * (g.inner (f (b + r • y)) : E →L[ℝ] E →L[ℝ] ℝ)
      ((mfderiv 𝓘(ℝ, V) I f (b + r • y) : V →L[ℝ] E) v)
      ((mfderiv 𝓘(ℝ, V) I f (b + r • y) : V →L[ℝ] E) w)
  rw [hderiv v, hderiv w]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Pullback/AffineCoefficients.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ClosedCellChart.lean ======
section



noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  Handle.closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  Handle.closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def closedCellChartMap
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I
      (EuclideanSpace ℝ (Fin (m + 1))) M ∞)
    (c : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) : ClosedCell (m + 1) → M :=
  fun x => Φ (c + r • x.val)

@[simp]
theorem closedCellChartMap_apply
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I
      (EuclideanSpace ℝ (Fin (m + 1))) M ∞)
    (c : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) (x : ClosedCell (m + 1)) :
    closedCellChartMap Φ c r x = Φ (c + r • x.val) := rfl

private theorem closedCellChartMap_argument_mem_source
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I
      (EuclideanSpace ℝ (Fin (m + 1))) M ∞)
    (c : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : 0 ≤ r)
    (hsource : Metric.closedBall c r ⊆ Φ.source) (x : ClosedCell (m + 1)) :
    c + r • x.val ∈ Φ.source := by
  apply hsource
  change dist (c + r • x.val) c ≤ r
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left x.property hr).trans_eq (mul_one r)

theorem contMDiff_closedCellChartMap
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I
      (EuclideanSpace ℝ (Fin (m + 1))) M ∞)
    (c : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : 0 ≤ r)
    (hsource : Metric.closedBall c r ⊆ Φ.source) :
    ContMDiff (𝓡∂ (m + 1)) I ∞ (closedCellChartMap Φ c r) := by
  have hinc := (isSmoothEmbedding_closedCell_inclusion m).contMDiff
  have haff : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) => c + r • z) :=
    (by fun_prop : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) => c + r • z)).contMDiff
  have hmap := haff.comp hinc
  intro x
  exact (Φ.contMDiffOn_toFun.contMDiffAt
    (Φ.open_source.mem_nhds (closedCellChartMap_argument_mem_source Φ c hr hsource x))).comp x
    (hmap x)

theorem injective_mfderiv_closedCellChartMap
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I
      (EuclideanSpace ℝ (Fin (m + 1))) M ∞)
    (c : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source) :
    ∀ x : ClosedCell (m + 1),
      Function.Injective
        (mfderiv (𝓡∂ (m + 1)) I (closedCellChartMap Φ c r) x) := by
  let A : Diffeomorph (𝓡 (m + 1)) (𝓡 (m + 1))
      (EuclideanSpace ℝ (Fin (m + 1))) (EuclideanSpace ℝ (Fin (m + 1))) ∞ :=
    { toEquiv :=
        { toFun := fun y => c + r • y
          invFun := fun y => r⁻¹ • (y - c)
          left_inv := fun y => by
            simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
          right_inv := fun y => by
            simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
            abel }
      contMDiff_toFun :=
        (by fun_prop : ContDiff ℝ ∞
          (fun y : EuclideanSpace ℝ (Fin (m + 1)) => c + r • y)).contMDiff
      contMDiff_invFun :=
        (by fun_prop : ContDiff ℝ ∞
          (fun y : EuclideanSpace ℝ (Fin (m + 1)) => r⁻¹ • (y - c))).contMDiff }
  let ι : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := Subtype.val
  have hι : IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ ι :=
    isSmoothEmbedding_closedCell_inclusion m
  have hAι : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ (A ∘ ι) :=
    A.contMDiff.comp hι.contMDiff
  have hmem (x : ClosedCell (m + 1)) : A (ι x) ∈ Φ.source :=
    closedCellChartMap_argument_mem_source Φ c hr.le hsource x
  have hΦ (x : ClosedCell (m + 1)) :
      ContMDiffAt (𝓡 (m + 1)) I ∞ Φ (A (ι x)) :=
    Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hmem x))
  intro x
  have hιd : MDifferentiableAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ι x :=
    (hι.contMDiff x).mdifferentiableAt (by simp)
  have hAd : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) A (ι x) :=
    (A.contMDiff (ι x)).mdifferentiableAt (by simp)
  have hAinj : Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) A (ι x)) :=
    (A.mfderivToContinuousLinearEquiv (by simp) (ι x)).injective
  have hιinj : Function.Injective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) ι x) :=
    (hι.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
  have hAιinj : Function.Injective
      (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) (A ∘ ι) x) := by
    rw [mfderiv_comp x hAd hιd]
    exact hAinj.comp hιinj
  have hΦinj : Function.Injective
      (mfderiv (𝓡 (m + 1)) I Φ (A (ι x))) :=
    ((Φ.isLocalDiffeomorphAt (𝓡 (m + 1)) I ∞ (hmem x)).mfderivToContinuousLinearEquiv
      (by simp)).injective
  change Function.Injective
    (mfderiv (𝓡∂ (m + 1)) I (Φ ∘ (A ∘ ι)) x)
  rw [mfderiv_comp x ((hΦ x).mdifferentiableAt (by simp))
    ((hAι x).mdifferentiableAt (by simp))]
  exact hΦinj.comp hAιinj

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ClosedCellChart.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/ClosedCellPullback.lean ======
section


noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Connection

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  Handle.closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  Handle.closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
  (Φ : PartialDiffeomorph (𝓡 (m + 1)) I
    (EuclideanSpace ℝ (Fin (m + 1))) M ∞)
  (c : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : 0 < r)
  (hsource : Metric.closedBall c r ⊆ Φ.source)

def closedCellPullbackMetricFamily :
    MetricConnectionFamilyOn (I := 𝓡∂ (m + 1)) (M := ClosedCell (m + 1)) D where
  metric t := (g t).pullback (closedCellChartMap Φ c r)
    (contMDiff_closedCellChartMap Φ c hr.le hsource)
    (injective_mfderiv_closedCellChartMap Φ c hr hsource)
  connection t := leviCivitaConnectionOfMetric
    ((g t).pullback (closedCellChartMap Φ c r)
      (contMDiff_closedCellChartMap Φ c hr.le hsource)
      (injective_mfderiv_closedCellChartMap Φ c hr hsource))
  metricCompatible _ := leviCivitaConnectionOfMetric_isMetricCompatible _

omit [FiniteDimensional ℝ E] in
@[simp]
theorem closedCellPullbackMetricFamily_inner (t : ℝ) (x : ClosedCell (m + 1))
    (v w : TangentSpace (𝓡∂ (m + 1)) x) :
    ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t).inner x v w =
      (g t).inner (Φ (c + r • x.val))
        (mfderiv (𝓡∂ (m + 1)) I (closedCellChartMap Φ c r) x v)
        (mfderiv (𝓡∂ (m + 1)) I (closedCellChartMap Φ c r) x w) := rfl

theorem metricFamilySmoothOn_closedCellPullbackMetricFamily
    (hg : MetricFamilySmoothOn D g) :
    MetricFamilySmoothOn D (closedCellPullbackMetricFamily D g Φ c hr hsource).metric :=
  hg.of_pullback (closedCellPullbackMetricFamily D g Φ c hr hsource).metric
    (closedCellChartMap Φ c r) (contMDiff_closedCellChartMap Φ c hr.le hsource)
    (fun _ _ _ _ => rfl)

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/ClosedCellPullback.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/ClosedCell/InteriorCoordinates.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold

namespace DifferentialGeometry.Topology.Handle

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

theorem closedCell_chartAt_of_norm_lt_one {m : ℕ}
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1) :
    chartAt (EuclideanHalfSpace (m + 1)) α = closedCellInteriorChart m := by
  change closedCellChartAt α = _
  rw [closedCellChartAt, dite_eq_left hα]

theorem closedCell_extChartAt_apply_of_norm_lt_one {m : ℕ}
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1)
    (x : ClosedCell (m + 1)) :
    extChartAt (𝓡∂ (m + 1)) α x = closedCellShiftSucc m 1 x.val := by
  change (closedCellChartAt α x).val = _
  rw [closedCellChartAt, dite_eq_left hα]
  rfl

theorem closedCell_extChartAt_source_of_norm_lt_one {m : ℕ}
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1) :
    (extChartAt (𝓡∂ (m + 1)) α).source =
      {x : ClosedCell (m + 1) | ‖x.val‖ < 1} := by
  rw [extChartAt_source,
    closedCell_chartAt_of_norm_lt_one α hα]
  rfl

theorem closedCell_extChartAt_symm_val_of_norm_lt_one {m : ℕ}
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1)
    (z : EuclideanSpace ℝ (Fin (m + 1)))
    (hz : z ∈ (extChartAt (𝓡∂ (m + 1)) α).target) :
    ((extChartAt (𝓡∂ (m + 1)) α).symm z).val =
      closedCellShiftSucc m (-1) z := by
  have he := (extChartAt (𝓡∂ (m + 1)) α).right_inv hz
  rw [closedCell_extChartAt_apply_of_norm_lt_one α hα] at he
  calc
    ((extChartAt (𝓡∂ (m + 1)) α).symm z).val =
        closedCellShiftSucc m (-1)
          (closedCellShiftSucc m 1
            ((extChartAt (𝓡∂ (m + 1)) α).symm z).val) :=
      (closedCellShiftSucc_neg_left_inv m 1 _).symm
    _ = closedCellShiftSucc m (-1) z :=
      congrArg (closedCellShiftSucc m (-1)) he

theorem mem_closedCell_extChartAt_target_iff_of_norm_lt_one {m : ℕ}
    (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1)
    (z : EuclideanSpace ℝ (Fin (m + 1))) :
    z ∈ (extChartAt (𝓡∂ (m + 1)) α).target ↔
      ‖closedCellShiftSucc m (-1) z‖ < 1 := by
  constructor
  · intro hz
    have hs := (extChartAt (𝓡∂ (m + 1)) α).map_target hz
    rw [closedCell_extChartAt_source_of_norm_lt_one α hα] at hs
    change ‖((extChartAt (𝓡∂ (m + 1)) α).symm z).val‖ < 1 at hs
    rwa [closedCell_extChartAt_symm_val_of_norm_lt_one α hα z hz] at hs
  · intro hz
    let x : ClosedCell (m + 1) :=
      ⟨closedCellShiftSucc m (-1) z, hz.le⟩
    have hx : x ∈ (extChartAt (𝓡∂ (m + 1)) α).source := by
      rw [closedCell_extChartAt_source_of_norm_lt_one α hα]
      exact hz
    have ht := (extChartAt (𝓡∂ (m + 1)) α).map_source hx
    rw [closedCell_extChartAt_apply_of_norm_lt_one α hα] at ht
    change closedCellShiftSucc m 1 (closedCellShiftSucc m (-1) z) ∈
      (extChartAt (𝓡∂ (m + 1)) α).target at ht
    rwa [closedCellShiftSucc_neg_right_inv m 1 z] at ht

end DifferentialGeometry.Topology.Handle
end
end
-- ====== end DifferentialGeometry/Topology/Handle/ClosedCell/InteriorCoordinates.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/MetricExtension/ClosedCellCoefficients.lean ======
section


noncomputable section

open Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis.Laplacian.MetricExtension

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Manifold

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin (m + 1))
local notation "W" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

private local instance : T2Space V := inferInstance

theorem gramOnEuclid_closedCellPullbackMetricFamily
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (t : ℝ) (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1) {y : W}
    (hy : y ∈ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target)
    (i j : Fin (Module.finrank ℝ V)) :
    gramOnEuclid
        ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α i j y =
      pullbackMetricCoefficients (g t)
        (fun z => Φ (c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm z))) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let A : W → M := fun z => closedCellChartMap Φ c r
    ((extChartAt (𝓡∂ (m + 1)) α).symm ((toEuclidean (E := V)).symm z))
  let B : W → M := fun z =>
    Φ (c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm z))
  have heq : A =ᶠ[𝓝 y] B := by
    have hO : IsOpen (toEuclidean (E := V) ''
        interior (extChartAt (𝓡∂ (m + 1)) α).target) :=
      (toEuclidean (E := V)).toHomeomorph.isOpenMap _ isOpen_interior
    filter_upwards [hO.mem_nhds hy] with z hz
    have htarget : (toEuclidean (E := V)).symm z ∈
        (extChartAt (𝓡∂ (m + 1)) α).target :=
      toEuclidean_symm_mem_target ((image_mono interior_subset) hz)
    dsimp only [A, B, closedCellChartMap]
    rw [closedCell_extChartAt_symm_val_of_norm_lt_one α hα _ htarget]
  have hvalue := heq.eq_of_nhds
  have hderiv := heq.mfderiv_eq (I := 𝓘(ℝ, W)) (I' := I)
  have hgram := gramOnEuclid_pullback (g t) (closedCellChartMap Φ c r)
    (contMDiff_closedCellChartMap Φ c hr.le hsource)
    (injective_mfderiv_closedCellChartMap Φ c hr hsource) α hy i j
  change gramOnEuclid ((g t).pullback (closedCellChartMap Φ c r)
    (contMDiff_closedCellChartMap Φ c hr.le hsource)
    (injective_mfderiv_closedCellChartMap Φ c hr hsource)) α i j y = _
  rw [hgram]
  change pullbackMetricCoefficients (g t) A y _ _ = pullbackMetricCoefficients (g t) B y _ _
  simp only [pullbackMetricCoefficients_apply]
  rw [hderiv, hvalue]
  rfl

end DifferentialGeometry.Analysis.Laplacian.MetricExtension
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/MetricExtension/ClosedCellCoefficients.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/MetricExtension/ClosedCellDensity.lean ======
section


noncomputable section

open Manifold Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry.Analysis.Laplacian.MetricExtension

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Manifold

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin (m + 1))
local notation "W" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

private local instance : T2Space V := inferInstance

theorem densityOnEuclid_closedCellPullbackMetricFamily
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (t : ℝ) (α : ClosedCell (m + 1)) {y : W}
    (hα : ‖α.val‖ < 1)
    (hy : y ∈ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target) :
    densityOnEuclid
        ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α y =
      Real.sqrt (Matrix.of (fun k l => pullbackMetricCoefficients (g t)
        (fun z => Φ (c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm z))) y
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))).det := by
  have hgram :
      (Matrix.of (fun k l => gramOnEuclid
        ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α k l y)) =
      (Matrix.of (fun k l => pullbackMetricCoefficients (g t)
        (fun z => Φ (c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm z))) y
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))) := by
    funext k l
    exact gramOnEuclid_closedCellPullbackMetricFamily D g Φ c hr hsource t α hα hy k l
  rw [densityOnEuclid_eq_sqrt_det, hgram]

theorem invGramOnEuclid_closedCellPullbackMetricFamily
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (t : ℝ) (α : ClosedCell (m + 1)) {y : W}
    (hα : ‖α.val‖ < 1)
    (hy : y ∈ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target)
    (i j : Fin (Module.finrank ℝ V)) :
    invGramOnEuclid
        ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α i j y =
      (Matrix.of (fun k l => pullbackMetricCoefficients (g t)
        (fun z => Φ (c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm z))) y
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)))⁻¹ i j := by
  have hgram :
      (Matrix.of (fun k l => gramOnEuclid
        ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α k l y)) =
      (Matrix.of (fun k l => pullbackMetricCoefficients (g t)
        (fun z => Φ (c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm z))) y
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))) := by
    funext k l
    exact gramOnEuclid_closedCellPullbackMetricFamily D g Φ c hr hsource t α hα hy k l
  rw [invGramOnEuclid_eq_matrix_inv, hgram]

theorem weightedInvGramOnEuclid_closedCellPullbackMetricFamily
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (t : ℝ) (α : ClosedCell (m + 1)) {y : W}
    (hα : ‖α.val‖ < 1)
    (hy : y ∈ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target)
    (i j : Fin (Module.finrank ℝ V)) :
    weightedInvGramOnEuclid
        ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α i j y =
      Real.sqrt (Matrix.of (fun k l => pullbackMetricCoefficients (g t)
        (fun z => Φ (c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm z))) y
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))).det *
        (Matrix.of (fun k l => pullbackMetricCoefficients (g t)
        (fun z => Φ (c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm z))) y
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)))⁻¹ i j := by
  have hgram :
      (Matrix.of (fun k l => gramOnEuclid
        ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α k l y)) =
      (Matrix.of (fun k l => pullbackMetricCoefficients (g t)
        (fun z => Φ (c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm z))) y
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))) := by
    funext k l
    exact gramOnEuclid_closedCellPullbackMetricFamily D g Φ c hr hsource t α hα hy k l
  rw [weightedInvGramOnEuclid_eq_sqrt_det_mul_inv, hgram]

end DifferentialGeometry.Analysis.Laplacian.MetricExtension
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/MetricExtension/ClosedCellDensity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/MetricExtension/ClosedCellAffineDensity.lean ======
section


noncomputable section

open Manifold Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry.Analysis.Laplacian.MetricExtension

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  closedCellIsManifold m

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin (m + 1))
local notation "W" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

private local instance : T2Space V := inferInstance

private theorem closedCell_affine_argument_eq (c : V) (r : ℝ) (y : W) :
    (toEuclidean (E := V)).symm
        ((toEuclidean (E := V)) c -
          r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0) +
          r • y) =
      c + r • closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm y) := by
  simp only [map_add, map_sub, map_smul, (toEuclidean (E := V)).symm_apply_apply,
    closedCellShiftSucc_eq_add, neg_one_smul, smul_add, smul_neg]
  abel

theorem gramOnEuclid_closedCellPullbackMetricFamily_affine
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (t : ℝ) (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1) {y : W}
    (hy : y ∈ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target) :
    let b : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun z => Φ ((toEuclidean (E := V)).symm z)
    Matrix.of (fun i j => gramOnEuclid
        ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α i j y) =
      r ^ 2 • Matrix.of (fun i j => pullbackMetricCoefficients (g t) Ψ (b + r • y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  intro b Ψ
  have htarget : (toEuclidean (E := V)).symm y ∈
      (extChartAt (𝓡∂ (m + 1)) α).target :=
    toEuclidean_symm_mem_target ((image_mono interior_subset) hy)
  have hnorm : ‖closedCellShiftSucc m (-1) ((toEuclidean (E := V)).symm y)‖ ≤ 1 :=
    ((mem_closedCell_extChartAt_target_iff_of_norm_lt_one α hα
      ((toEuclidean (E := V)).symm y)).mp htarget).le
  have hmem : (toEuclidean (E := V)).symm (b + r • y) ∈ Φ.source := by
    change (toEuclidean (E := V)).symm
      ((toEuclidean (E := V)) c -
        r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0) +
        r • y) ∈ Φ.source
    rw [closedCell_affine_argument_eq]
    apply hsource
    change dist (c + r • closedCellShiftSucc m (-1)
      ((toEuclidean (E := V)).symm y)) c ≤ r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hnorm hr.le).trans_eq (mul_one r)
  have hΦ : MDifferentiableAt (𝓡 (m + 1)) I Φ
      ((toEuclidean (E := V)).symm (b + r • y)) :=
    (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hmem)).mdifferentiableAt
      (by simp)
  have hP : MDifferentiableAt 𝓘(ℝ, W) (𝓡 (m + 1))
      (toEuclidean (E := V)).symm (b + r • y) :=
    mdifferentiableAt_iff_differentiableAt.mpr (toEuclidean (E := V)).symm.differentiableAt
  have hΨ : MDifferentiableAt 𝓘(ℝ, W) I Ψ (b + r • y) :=
    hΦ.comp (b + r • y) hP
  have hfun :
      (fun z : W => Φ (c + r • closedCellShiftSucc m (-1)
        ((toEuclidean (E := V)).symm z))) = (fun z => Ψ (b + r • z)) := by
    funext z
    exact congrArg Φ (closedCell_affine_argument_eq c r z).symm
  funext i j
  change gramOnEuclid
      ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α i j y =
    r ^ 2 * pullbackMetricCoefficients (g t) Ψ (b + r • y)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [gramOnEuclid_closedCellPullbackMetricFamily D g Φ c hr hsource t α hα hy i j,
    hfun]
  exact pullbackMetricCoefficients_comp_add_smul (g t) b r hΨ
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem densityOnEuclid_closedCellPullbackMetricFamily_affine
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (t : ℝ) (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1) {y : W}
    (hy : y ∈ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target) :
    let b : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun z => Φ ((toEuclidean (E := V)).symm z)
    let G : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      Matrix.of (fun i j => pullbackMetricCoefficients (g t) Ψ (b + r • y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    densityOnEuclid
        ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α y =
      r ^ Module.finrank ℝ V * Real.sqrt G.det := by
  intro b Ψ G
  have hgram := gramOnEuclid_closedCellPullbackMetricFamily_affine
    D g Φ c hr hsource t α hα hy
  change Matrix.of (fun i j => gramOnEuclid
    ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α i j y) = r ^ 2 • G
    at hgram
  rw [densityOnEuclid_eq_sqrt_det, hgram]
  simpa only [Fintype.card_fin] using Matrix.sqrt_det_sq_smul_of_nonneg G hr.le

theorem weightedInvGramOnEuclid_closedCellPullbackMetricFamily_affine
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓡 (m + 1)) I V M ∞)
    (c : V) {r : ℝ} (hr : 0 < r)
    (hsource : Metric.closedBall c r ⊆ Φ.source)
    (t : ℝ) (α : ClosedCell (m + 1)) (hα : ‖α.val‖ < 1) {y : W}
    (hy : y ∈ toEuclidean (E := V) '' interior (extChartAt (𝓡∂ (m + 1)) α).target)
    (i j : Fin (Module.finrank ℝ V)) :
    let b : W := (toEuclidean (E := V)) c -
      r • (toEuclidean (E := V)) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0)
    let Ψ : W → M := fun z => Φ ((toEuclidean (E := V)).symm z)
    let G : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
      Matrix.of (fun k l => pullbackMetricCoefficients (g t) Ψ (b + r • y)
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))
    weightedInvGramOnEuclid
        ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α i j y =
      (r ^ Module.finrank ℝ V / r ^ 2) * (Real.sqrt G.det * G⁻¹ i j) := by
  intro b Ψ G
  have hgram := gramOnEuclid_closedCellPullbackMetricFamily_affine
    D g Φ c hr hsource t α hα hy
  change Matrix.of (fun k l => gramOnEuclid
    ((closedCellPullbackMetricFamily D g Φ c hr hsource).metric t) α k l y) = r ^ 2 • G
    at hgram
  rw [weightedInvGramOnEuclid_eq_sqrt_det_mul_inv, hgram]
  simpa only [Fintype.card_fin] using
    Matrix.sqrt_det_mul_inv_sq_smul_of_nonneg G hr.le i j

end DifferentialGeometry.Analysis.Laplacian.MetricExtension
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/MetricExtension/ClosedCellAffineDensity.lean ======
