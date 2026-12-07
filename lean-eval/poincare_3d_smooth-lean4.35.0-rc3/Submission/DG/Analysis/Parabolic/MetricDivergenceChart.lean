-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Coordinates/Frame/ClosedBall.lean, DifferentialGeometry/Topology/Manifold/ClosedBall/ChartMap.lean, DifferentialGeometry/Analysis/Elliptic/MetricExtension/ClosedBall.lean, DifferentialGeometry/Analysis/Sobolev/WeakDerivativeClassical.lean, DifferentialGeometry/Analysis/Parabolic/WeakEquationClassical.lean, DifferentialGeometry/Analysis/Parabolic/WeakEquationAffine.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/MixedWeakPartial.lean, DifferentialGeometry/Analysis/Parabolic/SecondOrderWeakRegularity.lean, DifferentialGeometry/Analysis/Parabolic/MetricDivergenceRegularity.lean, DifferentialGeometry/Analysis/Parabolic/MetricDivergenceGradient.lean, DifferentialGeometry/Analysis/Parabolic/MetricDivergenceHigherRegularity.lean, DifferentialGeometry/Analysis/Parabolic/MetricDivergenceMixedRegularity.lean, DifferentialGeometry/Analysis/Parabolic/MetricDivergenceClosedBall.lean, DifferentialGeometry/Analysis/Parabolic/MetricDivergenceChart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.ClosedBall.Coordinates
import Submission.DG.Geometry.Coordinates.Frame.Chart
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Submission.DG.Analysis.Elliptic.MetricExtension
import Submission.DG.Geometry.Metric.Pullback.Immersion
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Submission.DG.Analysis.Integration.Integral.LocalIntegrationByParts
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivativeProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Determinant
import Submission.DG.Analysis.Sobolev.WeakDerivativeAffine
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.Iterated
import Submission.DG.Analysis.Sobolev.Euclidean.SliceWkp
import Submission.DG.Analysis.Sobolev.Euclidean.FiniteWeakPartialSource
import Submission.DG.Analysis.Sobolev.Euclidean.WeightedDivergence
import Submission.DG.Analysis.Parabolic.Dirichlet.CutoffMetricEquation
import Submission.DG.Analysis.Parabolic.Dirichlet.CutoffTimeEquation
import Submission.DG.Analysis.Parabolic.Dirichlet.CutoffScalarSource
import Submission.DG.Analysis.Parabolic.Dirichlet.LocalSecondDerivative
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletWeakChartFlux
import Submission.DG.Analysis.Sobolev.WeakDerivativeCommutation
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Submission.DG.Analysis.Integration.Integral.CompactSupport
import Submission.DG.Analysis.Integration.Lp.Product
import Submission.DG.Analysis.Integration.Lp.Lipschitz
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Affine
import Submission.DG.Analysis.Sobolev.Euclidean.LipschitzW1
import Submission.DG.Geometry.Metric.Family.Pullback

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Coordinates/Frame/ClosedBall.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Tensor.Coordinates

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle

variable {m : ℕ}
local notation "EuN" => EuclideanSpace ℝ (Fin (m + 1))
local instance : ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m
local instance : IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) := closedCellIsManifold m

private theorem closedCell_chart_eq {x y : ClosedCell (m + 1)}
    (hx : ‖x.val‖ < 1) (hy : ‖y.val‖ < 1) :
    chartAt (EuclideanHalfSpace (m + 1)) x = chartAt (EuclideanHalfSpace (m + 1)) y := by
  change closedCellChartAt x = closedCellChartAt y
  rw [closedCellChartAt, dite_eq_left hx, closedCellChartAt, dite_eq_left hy]

theorem chartBasisVecFiber_closedCell_of_norm_lt_one
    {α x : ClosedCell (m + 1)} (hα : ‖α.val‖ < 1) (hx : ‖x.val‖ < 1)
    (i : Fin (Module.finrank ℝ EuN)) :
    chartBasisVecFiber (I := 𝓡∂ (m + 1)) α i x =
      chartModelBasis EuN i := by
  have ha : achart (EuclideanHalfSpace (m + 1)) α = achart (EuclideanHalfSpace (m + 1)) x :=
    Subtype.ext (closedCell_chart_eq hα hx)
  have hm : x ∈ (chartAt (EuclideanHalfSpace (m + 1)) α).source := by
    rw [closedCell_chart_eq hα hx]
    exact mem_chart_source _ x
  rw [chartBasisVecFiber,
    TangentBundle.symmL_trivializationAt_eq_core hm, ha]
  exact (tangentBundleCore (𝓡∂ (m + 1)) (ClosedCell (m + 1))).coordChange_self
    (achart (EuclideanHalfSpace (m + 1)) x) x
    (by rw [tangentBundleCore_baseSet, coe_achart]; exact mem_chart_source _ x) _

end DifferentialGeometry.Tensor.Coordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/Frame/ClosedBall.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ClosedBall/ChartMap.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Topology.Handle

variable {m : ℕ}
local notation "EuN" => EuclideanSpace ℝ (Fin (m + 1))
local instance : ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m
local instance : IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) := closedCellIsManifold m

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiff_extChartAt_symm_comp_affine_closedCell
    {k : ℕ∞} [IsManifold I k M] (α : M) (e : EuN ≃ᴬ[ℝ] E)
    (he : ∀ x : ClosedCell (m + 1), e x.val ∈ interior (extChartAt I α).target) :
    ContMDiff (𝓡∂ (m + 1)) I k
      (fun x : ClosedCell (m + 1) => (extChartAt I α).symm (e x.val)) := by
  have hi : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) k
      (Subtype.val : ClosedCell (m + 1) → EuN) :=
    (closedCellInclusion_contMDiff m).of_le (WithTop.coe_le_coe.mpr le_top)
  have ha : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, E) k e := e.toContinuousAffineMap.contDiff.contMDiff
  intro x
  have hc := (contMDiffWithinAt_extChartAt_symm_target (I := I) (n := (k : ℕ∞ω)) α
    (interior_subset (he x))).contMDiffAt (mem_interior_iff_mem_nhds.mp (he x))
  exact hc.comp x (ha.comp hi x)

theorem injective_mfderiv_extChartAt_symm_comp_affine_closedCell
    [IsManifold I 1 M] (α : M) (e : EuN ≃ᴬ[ℝ] E)
    {x : ClosedCell (m + 1)} (he : e x.val ∈ interior (extChartAt I α).target) :
    Function.Injective (mfderiv (𝓡∂ (m + 1)) I
      (fun y : ClosedCell (m + 1) => (extChartAt I α).symm (e y.val)) x) := by
  have hrange : range I ∈ 𝓝 (e x.val) := Filter.mem_of_superset
    (mem_interior_iff_mem_nhds.mp he) (extChartAt_target_subset_range α)
  have hc := (mdifferentiableWithinAt_extChartAt_symm (I := I)
    (interior_subset he)).mdifferentiableAt hrange
  have ha : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ, E) e x.val :=
    e.toContinuousAffineMap.differentiableAt.mdifferentiableAt
  have hi := (closedCellInclusion_contMDiff m).mdifferentiableAt (by simp) (x := x)
  have hchain := mfderiv_comp x hc (ha.comp x hi)
  have hinner := mfderiv_comp x ha hi
  change Function.Injective (mfderiv (𝓡∂ (m + 1)) I
    ((extChartAt I α).symm ∘ e ∘ Subtype.val) x)
  rw [hchain, hinner]
  have hccomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) (interior_subset he)
  rw [mfderivWithin_of_mem_nhds hrange] at hccomp
  have hci : Function.Injective (mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm (e x.val)) := by
    apply Function.LeftInverse.injective (g := mfderiv I 𝓘(ℝ, E)
      (extChartAt I α) ((extChartAt I α).symm (e x.val)))
    intro v
    exact congrArg (fun L => L v) hccomp
  have hai : Function.Injective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, E) e x.val) := by
    rw [mfderiv_eq_fderiv]
    have hd : fderiv ℝ (e : EuN → E) x.val = e.toContinuousAffineMap.contLinear :=
      e.toContinuousAffineMap.fderiv
    rw [hd]
    exact e.toAffineEquiv.linear.injective
  exact hci.comp (hai.comp (injective_mfderiv_closedCell_inclusion x))

theorem mfderiv_extChartAt_symm_comp_affine_closedCell_of_norm_lt_one
    [IsManifold I 1 M] (α : M) (e : EuN ≃ᴬ[ℝ] E)
    {x : ClosedCell (m + 1)} (he : e x.val ∈ interior (extChartAt I α).target)
    (hx : ‖x.val‖ < 1) :
    mfderiv (𝓡∂ (m + 1)) I
      (fun y : ClosedCell (m + 1) => (extChartAt I α).symm (e y.val)) x =
      (mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm (e x.val)).comp
        e.toContinuousAffineMap.contLinear := by
  have hrange : range I ∈ 𝓝 (e x.val) := Filter.mem_of_superset
    (mem_interior_iff_mem_nhds.mp he) (extChartAt_target_subset_range α)
  have hc := (mdifferentiableWithinAt_extChartAt_symm (I := I)
    (interior_subset he)).mdifferentiableAt hrange
  have ha : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ, E) e x.val :=
    e.toContinuousAffineMap.differentiableAt.mdifferentiableAt
  have hi := (closedCellInclusion_contMDiff m).mdifferentiableAt (by simp) (x := x)
  have hchain := mfderiv_comp x hc (ha.comp x hi)
  have hinner := mfderiv_comp x ha hi
  change mfderiv (𝓡∂ (m + 1)) I ((extChartAt I α).symm ∘ e ∘ Subtype.val) x = _
  rw [hchain, hinner, mfderiv_closedCell_inclusion_of_norm_lt_one hx]
  ext v
  change mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm (e x.val)
    (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, E) e x.val v) = _
  rw [mfderiv_eq_fderiv]
  have hd : fderiv ℝ (e : EuN → E) x.val = e.toContinuousAffineMap.contLinear :=
    e.toContinuousAffineMap.fderiv
  rw [hd]
  rfl

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ClosedBall/ChartMap.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/MetricExtension/ClosedBall.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Laplacian.MetricExtension

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure

variable {m : ℕ}
local notation "EuN" => EuclideanSpace ℝ (Fin (m + 1))
local instance : ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m
local instance : IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) := closedCellIsManifold m

theorem gramOnEuclid_closedCell_pullback
    (g : SmoothRiemannianMetric (𝓡 (m + 1)) EuN)
    {α : ClosedCell (m + 1)} (hα : ‖α.val‖ < 1)
    {y : EuN}
    (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) α).target)
    (i j : Fin (Module.finrank ℝ EuN)) :
    gramOnEuclid (g.pullback (I := 𝓡∂ (m + 1)) (Subtype.val : ClosedCell (m + 1) → EuN)
      (closedCellInclusion_contMDiff m) (injective_mfderiv_closedCell_inclusion (m := m))) α i j (toEuclidean y) =
      g.inner (closedCellShiftSucc m (-1) y)
        (chartModelBasis EuN i) (chartModelBasis EuN j) := by
  let x := (extChartAt (𝓡∂ (m + 1)) α).symm y
  have hxval : x.val = closedCellShiftSucc m (-1) y :=
    extChartAt_closedCell_symm_val hα hy
  have hx : ‖x.val‖ < 1 := by
    rw [hxval]
    rwa [extChartAt_closedCell_target hα] at hy
  unfold gramOnEuclid
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [chartGramMatrix_apply, SmoothRiemannianMetric.pullback_inner]
  change g.inner x.val (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) Subtype.val x
    (chartBasisVecFiber (I := 𝓡∂ (m + 1)) α i x))
    (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) Subtype.val x
      (chartBasisVecFiber (I := 𝓡∂ (m + 1)) α j x)) = _
  rw [mfderiv_closedCell_inclusion_of_norm_lt_one hx]
  change g.inner x.val (chartBasisVecFiber (I := 𝓡∂ (m + 1)) α i x)
    (chartBasisVecFiber (I := 𝓡∂ (m + 1)) α j x) = _
  rw [chartBasisVecFiber_closedCell_of_norm_lt_one hα hx,
    chartBasisVecFiber_closedCell_of_norm_lt_one hα hx, hxval]

theorem densityOnEuclid_closedCell_pullback
    (g : SmoothRiemannianMetric (𝓡 (m + 1)) EuN)
    {α : ClosedCell (m + 1)} (hα : ‖α.val‖ < 1)
    {y : EuN} (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) α).target) :
    densityOnEuclid (g.pullback (I := 𝓡∂ (m + 1)) (Subtype.val : ClosedCell (m + 1) → EuN)
      (closedCellInclusion_contMDiff m) (injective_mfderiv_closedCell_inclusion (m := m))) α
        (toEuclidean y) =
      Real.sqrt (Matrix.det (Matrix.of fun i j => g.inner (closedCellShiftSucc m (-1) y)
        (chartModelBasis EuN i) (chartModelBasis EuN j))) := by
  rw [densityOnEuclid, chartDensity]
  apply congrArg Real.sqrt
  apply congrArg Matrix.det
  ext i j
  exact gramOnEuclid_closedCell_pullback g hα hy i j

theorem invGramOnEuclid_closedCell_pullback
    (g : SmoothRiemannianMetric (𝓡 (m + 1)) EuN)
    {α : ClosedCell (m + 1)} (hα : ‖α.val‖ < 1)
    {y : EuN} (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) α).target)
    (i j : Fin (Module.finrank ℝ EuN)) :
    invGramOnEuclid (g.pullback (I := 𝓡∂ (m + 1)) (Subtype.val : ClosedCell (m + 1) → EuN)
      (closedCellInclusion_contMDiff m) (injective_mfderiv_closedCell_inclusion (m := m))) α i j
        (toEuclidean y) =
      (Matrix.of fun k l => g.inner (closedCellShiftSucc m (-1) y)
        (chartModelBasis EuN k) (chartModelBasis EuN l))⁻¹ i j := by
  have hgram : (Matrix.of fun k l => gramOnEuclid
      (g.pullback (I := 𝓡∂ (m + 1)) (Subtype.val : ClosedCell (m + 1) → EuN)
        (closedCellInclusion_contMDiff m) (injective_mfderiv_closedCell_inclusion (m := m))) α k l
          (toEuclidean y)) =
      Matrix.of (fun k l => g.inner (closedCellShiftSucc m (-1) y)
        (chartModelBasis EuN k) (chartModelBasis EuN l)) := by
    ext k l
    exact gramOnEuclid_closedCell_pullback g hα hy k l
  exact congrArg (fun B : Matrix (Fin (Module.finrank ℝ EuN)) (Fin (Module.finrank ℝ EuN)) ℝ =>
    B⁻¹ i j) hgram

theorem weightedInvGramOnEuclid_closedCell_pullback
    (g : SmoothRiemannianMetric (𝓡 (m + 1)) EuN)
    {α : ClosedCell (m + 1)} (hα : ‖α.val‖ < 1)
    {y : EuN} (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) α).target)
    (i j : Fin (Module.finrank ℝ EuN)) :
    weightedInvGramOnEuclid
      (g.pullback (I := 𝓡∂ (m + 1)) (Subtype.val : ClosedCell (m + 1) → EuN)
        (closedCellInclusion_contMDiff m) (injective_mfderiv_closedCell_inclusion (m := m))) α i j
          (toEuclidean y) =
      let B := Matrix.of fun k l => g.inner (closedCellShiftSucc m (-1) y)
        (chartModelBasis EuN k) (chartModelBasis EuN l)
      Real.sqrt B.det * B⁻¹ i j := by
  rw [weightedInvGramOnEuclid, densityOnEuclid_closedCell_pullback g hα hy,
    invGramOnEuclid_closedCell_pullback g hα hy]

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem gramOnEuclid_closedCell_chart_pullback
    (g : SmoothRiemannianMetric I M) (α : M) (e : EuN ≃ᴬ[ℝ] E)
    (he : ∀ x : ClosedCell (m + 1), e x.val ∈ interior (extChartAt I α).target)
    {β : ClosedCell (m + 1)} (hβ : ‖β.val‖ < 1)
    {y : EuN} (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) β).target)
    (i j : Fin (Module.finrank ℝ EuN)) :
    let h := g.pullback (I := 𝓡∂ (m + 1))
      (fun x : ClosedCell (m + 1) => (extChartAt I α).symm (e x.val))
      (contMDiff_extChartAt_symm_comp_affine_closedCell α e he)
      (fun x => injective_mfderiv_extChartAt_symm_comp_affine_closedCell α e (he x))
    let C := LinearMap.toMatrix (chartModelBasis EuN) (chartModelBasis E)
      e.toAffineEquiv.linear.toLinearMap
    gramOnEuclid h β i j (toEuclidean y) =
      (C.transpose * Matrix.of (fun k l => gramOnEuclid g α k l
        (toEuclidean (e (closedCellShiftSucc m (-1) y)))) * C) i j := by
  intro h C
  let x := (extChartAt (𝓡∂ (m + 1)) β).symm y
  have hxval : x.val = closedCellShiftSucc m (-1) y := extChartAt_closedCell_symm_val hβ hy
  have hx : ‖x.val‖ < 1 := by
    rw [hxval]
    rwa [extChartAt_closedCell_target hβ] at hy
  have hp : (extChartAt I α).symm (e x.val) ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target (interior_subset (he x))
  have hrange : range I ∈ 𝓝 (e x.val) := Filter.mem_of_superset
    (mem_interior_iff_mem_nhds.mp (he x)) (extChartAt_target_subset_range α)
  have hsymm := TangentBundle.symmL_trivializationAt (I := I) hp
  rw [(extChartAt I α).right_inv (interior_subset (he x)),
    mfderivWithin_of_mem_nhds hrange] at hsymm
  have hvec (r : Fin (Module.finrank ℝ EuN)) :
      mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm (e x.val)
        (e.toContinuousAffineMap.contLinear (chartModelBasis EuN r)) =
      ∑ k, C k r • chartBasisVecFiber (I := I) α k ((extChartAt I α).symm (e x.val)) := by
    rw [← hsymm]
    simp only [chartBasisVecFiber, ← map_smul, ← map_sum]
    apply congrArg
    change e.toAffineEquiv.linear (chartModelBasis EuN r) = ∑ k, C k r • chartModelBasis E k
    simpa only [C, LinearMap.toMatrix_apply, LinearEquiv.coe_coe] using
      ((chartModelBasis E).sum_repr (e.toAffineEquiv.linear (chartModelBasis EuN r))).symm
  unfold gramOnEuclid
  rw [ContinuousLinearEquiv.symm_apply_apply, chartGramMatrix_apply,
    SmoothRiemannianMetric.pullback_inner]
  change g.inner ((extChartAt I α).symm (e x.val))
    (mfderiv (𝓡∂ (m + 1)) I
      (fun z : ClosedCell (m + 1) => (extChartAt I α).symm (e z.val)) x
        (chartBasisVecFiber (I := 𝓡∂ (m + 1)) β i x))
    (mfderiv (𝓡∂ (m + 1)) I
      (fun z : ClosedCell (m + 1) => (extChartAt I α).symm (e z.val)) x
        (chartBasisVecFiber (I := 𝓡∂ (m + 1)) β j x)) = _
  rw [mfderiv_extChartAt_symm_comp_affine_closedCell_of_norm_lt_one α e (he x) hx,
    chartBasisVecFiber_closedCell_of_norm_lt_one hβ hx,
    chartBasisVecFiber_closedCell_of_norm_lt_one hβ hx]
  change g.inner ((extChartAt I α).symm (e x.val))
    (mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm (e x.val)
      (e.toContinuousAffineMap.contLinear (chartModelBasis EuN i)))
    (mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm (e x.val)
      (e.toContinuousAffineMap.contLinear (chartModelBasis EuN j))) = _
  rw [hvec i, hvec j]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  rw [hxval]
  simp only [ContinuousLinearEquiv.symm_apply_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, chartGramMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem densityOnEuclid_closedCell_chart_pullback
    (g : SmoothRiemannianMetric I M) (α : M) (e : EuN ≃ᴬ[ℝ] E)
    (he : ∀ x : ClosedCell (m + 1), e x.val ∈ interior (extChartAt I α).target)
    {β : ClosedCell (m + 1)} (hβ : ‖β.val‖ < 1)
    {y : EuN} (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) β).target) :
    let h := g.pullback (I := 𝓡∂ (m + 1))
      (fun x : ClosedCell (m + 1) => (extChartAt I α).symm (e x.val))
      (contMDiff_extChartAt_symm_comp_affine_closedCell α e he)
      (fun x => injective_mfderiv_extChartAt_symm_comp_affine_closedCell α e (he x))
    let C := LinearMap.toMatrix (chartModelBasis EuN) (chartModelBasis E)
      e.toAffineEquiv.linear.toLinearMap
    let B := C.transpose * Matrix.of (fun k l => gramOnEuclid g α k l
      (toEuclidean (e (closedCellShiftSucc m (-1) y)))) * C
    densityOnEuclid h β (toEuclidean y) = Real.sqrt B.det := by
  intro h C B
  rw [densityOnEuclid, DifferentialGeometry.Integral.Measure.chartDensity]
  apply congrArg Real.sqrt
  apply congrArg Matrix.det
  ext i j
  exact gramOnEuclid_closedCell_chart_pullback g α e he hβ hy i j

theorem invGramOnEuclid_closedCell_chart_pullback
    (g : SmoothRiemannianMetric I M) (α : M) (e : EuN ≃ᴬ[ℝ] E)
    (he : ∀ x : ClosedCell (m + 1), e x.val ∈ interior (extChartAt I α).target)
    {β : ClosedCell (m + 1)} (hβ : ‖β.val‖ < 1)
    {y : EuN} (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) β).target)
    (i j : Fin (Module.finrank ℝ EuN)) :
    let h := g.pullback (I := 𝓡∂ (m + 1))
      (fun x : ClosedCell (m + 1) => (extChartAt I α).symm (e x.val))
      (contMDiff_extChartAt_symm_comp_affine_closedCell α e he)
      (fun x => injective_mfderiv_extChartAt_symm_comp_affine_closedCell α e (he x))
    let C := LinearMap.toMatrix (chartModelBasis EuN) (chartModelBasis E)
      e.toAffineEquiv.linear.toLinearMap
    let B := C.transpose * Matrix.of (fun k l => gramOnEuclid g α k l
      (toEuclidean (e (closedCellShiftSucc m (-1) y)))) * C
    invGramOnEuclid h β i j (toEuclidean y) = B⁻¹ i j := by
  intro h C B
  have hgram : Matrix.of (fun k l => gramOnEuclid h β k l (toEuclidean y)) = B := by
    ext k l
    exact gramOnEuclid_closedCell_chart_pullback g α e he hβ hy k l
  exact congrArg (fun A : Matrix (Fin (Module.finrank ℝ EuN)) (Fin (Module.finrank ℝ EuN)) ℝ =>
    A⁻¹ i j) hgram

theorem weightedInvGramOnEuclid_closedCell_chart_pullback
    (g : SmoothRiemannianMetric I M) (α : M) (e : EuN ≃ᴬ[ℝ] E)
    (he : ∀ x : ClosedCell (m + 1), e x.val ∈ interior (extChartAt I α).target)
    {β : ClosedCell (m + 1)} (hβ : ‖β.val‖ < 1)
    {y : EuN} (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) β).target)
    (i j : Fin (Module.finrank ℝ EuN)) :
    let h := g.pullback (I := 𝓡∂ (m + 1))
      (fun x : ClosedCell (m + 1) => (extChartAt I α).symm (e x.val))
      (contMDiff_extChartAt_symm_comp_affine_closedCell α e he)
      (fun x => injective_mfderiv_extChartAt_symm_comp_affine_closedCell α e (he x))
    let C := LinearMap.toMatrix (chartModelBasis EuN) (chartModelBasis E)
      e.toAffineEquiv.linear.toLinearMap
    let B := C.transpose * Matrix.of (fun k l => gramOnEuclid g α k l
      (toEuclidean (e (closedCellShiftSucc m (-1) y)))) * C
    weightedInvGramOnEuclid h β i j (toEuclidean y) = Real.sqrt B.det * B⁻¹ i j := by
  intro h C B
  rw [weightedInvGramOnEuclid, densityOnEuclid_closedCell_chart_pullback g α e he hβ hy,
    invGramOnEuclid_closedCell_chart_pullback g α e he hβ hy]

end

section

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m + 1))) H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem densityOnEuclid_closedCell_chart_pullback_eq_abs_det_mul
    (g : SmoothRiemannianMetric I M) (α : M) (e : EuN ≃ᴬ[ℝ] EuN)
    (he : ∀ x : ClosedCell (m + 1), e x.val ∈ interior (extChartAt I α).target)
    {β : ClosedCell (m + 1)} (hβ : ‖β.val‖ < 1)
    {y : EuN} (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) β).target) :
    let h := g.pullback (I := 𝓡∂ (m + 1)) (J := I)
      (fun x : ClosedCell (m + 1) => (extChartAt I α).symm (e x.val))
      (contMDiff_extChartAt_symm_comp_affine_closedCell α e he)
      (fun x => injective_mfderiv_extChartAt_symm_comp_affine_closedCell α e (he x))
    densityOnEuclid h β (toEuclidean y) =
      |e.toAffineEquiv.linear.toLinearMap.det| *
        densityOnEuclid g α (toEuclidean (e (closedCellShiftSucc m (-1) y))) := by
  intro h
  rw [densityOnEuclid_closedCell_chart_pullback g α e he hβ hy]
  let C := LinearMap.toMatrix (chartModelBasis EuN) (chartModelBasis EuN)
    e.toAffineEquiv.linear.toLinearMap
  let G := Matrix.of fun i j => gramOnEuclid g α i j
    (toEuclidean (e (closedCellShiftSucc m (-1) y)))
  have hdet : (C.transpose * G * C).det = C.det ^ 2 * G.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  change Real.sqrt (C.transpose * G * C).det = _
  rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [show C.det = e.toAffineEquiv.linear.toLinearMap.det from LinearMap.det_toMatrix _ _]
  rfl

theorem weightedInvGramOnEuclid_closedCell_chart_pullback_eq_congruence
    (g : SmoothRiemannianMetric I M) (α : M) (e : EuN ≃ᴬ[ℝ] EuN)
    (he : ∀ x : ClosedCell (m + 1), e x.val ∈ interior (extChartAt I α).target)
    {β : ClosedCell (m + 1)} (hβ : ‖β.val‖ < 1)
    {y : EuN} (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) β).target)
    (i j : Fin (Module.finrank ℝ EuN)) :
    let h := g.pullback (I := 𝓡∂ (m + 1)) (J := I)
      (fun x : ClosedCell (m + 1) => (extChartAt I α).symm (e x.val))
      (contMDiff_extChartAt_symm_comp_affine_closedCell α e he)
      (fun x => injective_mfderiv_extChartAt_symm_comp_affine_closedCell α e (he x))
    let C := LinearMap.toMatrix (chartModelBasis EuN) (chartModelBasis EuN)
      e.toAffineEquiv.linear.toLinearMap
    weightedInvGramOnEuclid h β i j (toEuclidean y) =
      |e.toAffineEquiv.linear.toLinearMap.det| *
        (C⁻¹ * Matrix.of (fun k l => weightedInvGramOnEuclid g α k l
          (toEuclidean (e (closedCellShiftSucc m (-1) y)))) * C⁻¹.transpose) i j := by
  intro h C
  rw [weightedInvGramOnEuclid,
    densityOnEuclid_closedCell_chart_pullback_eq_abs_det_mul g α e he hβ hy,
    invGramOnEuclid_closedCell_chart_pullback g α e he hβ hy]
  simp only [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, ← Matrix.mul_assoc]
  let z := toEuclidean (e (closedCellShiftSucc m (-1) y))
  have hA : Matrix.of (fun k l => weightedInvGramOnEuclid g α k l z) =
      densityOnEuclid g α z • Matrix.of (fun k l => invGramOnEuclid g α k l z) := by
    ext k l
    rfl
  change |e.toAffineEquiv.linear.toLinearMap.det| * densityOnEuclid g α z *
    (C⁻¹ * (Matrix.of fun k l => gramOnEuclid g α k l z)⁻¹ * C⁻¹.transpose) i j = _
  rw [hA, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  rw [mul_assoc]
  rfl

end

end DifferentialGeometry.Analysis.Laplacian.MetricExtension
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/MetricExtension/ClosedBall.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/WeakDerivativeClassical.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

theorem fderiv_eq_sum_fderiv_add_of_weak_divergence
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {Ω : Set E} (hΩ : IsOpen Ω) (s : Finset ι) (v : E) (w : ι → E)
    {U F : E → ℝ} {V : ι → E → ℝ}
    (hU : ContDiffOn ℝ 1 U Ω) (hV : ∀ i ∈ s, ContDiffOn ℝ 1 (V i) Ω)
    (hF : ContinuousOn F Ω)
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, U x * fderiv ℝ φ x v ∂μ) =
        (∑ i ∈ s, ∫ x in Ω, V i x * fderiv ℝ φ x (w i) ∂μ) - ∫ x in Ω, F x * φ x ∂μ) :
    ∀ x ∈ Ω, fderiv ℝ U x v = (∑ i ∈ s, fderiv ℝ (V i) x (w i)) + F x := by
  let DU := fun x => fderiv ℝ U x v
  let DV := fun i x => fderiv ℝ (V i) x (w i)
  let B := fun x => (∑ i ∈ s, DV i x) + F x
  have hDU : ContinuousOn DU Ω :=
    (hU.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hDV (i) (hi : i ∈ s) : ContinuousOn (DV i) Ω :=
    ((hV i hi).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hB : ContinuousOn B Ω := (continuousOn_finsetSum s hDV).add hF
  have hzero : ∀ᵐ x ∂μ.restrict Ω, x ∈ Ω → (DU - B) x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hDU.sub hB).locallyIntegrableOn hΩ.measurableSet)
    intro φ hφ hφc hφs
    have hint {A : E → ℝ} (hA : ContinuousOn A Ω) : Integrable (fun x => A x * φ x) (μ.restrict Ω) :=
      (((hA.mul hφ.continuous.continuousOn).continuous_of_tsupport_subset hΩ
        (tsupport_mul_subset_right.trans hφs)).integrable_of_hasCompactSupport hφc.mul_left).mono_measure
          Measure.restrict_le_self
    have h := hweak φ hφ hφc hφs
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn hΩ hU
      (hφ.of_le (by simp)) hφc hφs v] at h
    have hVi (i) (hi : i ∈ s) : (∫ x in Ω, V i x * fderiv ℝ φ x (w i) ∂μ) =
        -∫ x in Ω, DV i x * φ x ∂μ :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn hΩ (hV i hi)
        (hφ.of_le (by simp)) hφc hφs (w i)
    have hsum := Finset.sum_congr rfl hVi
    rw [hsum, Finset.sum_neg_distrib] at h
    have hBI : (∫ x in Ω, B x * φ x ∂μ) =
        (∑ i ∈ s, ∫ x in Ω, DV i x * φ x ∂μ) + ∫ x in Ω, F x * φ x ∂μ := by
      simp only [B, add_mul, Finset.sum_mul]
      rw [integral_add (integrable_finsetSum s (fun i hi => hint (hDV i hi))) (hint hF),
        integral_finsetSum s (fun i hi => hint (hDV i hi))]
    simp only [Pi.sub_apply, smul_eq_mul]
    simp_rw [mul_comm (φ _), sub_mul]
    rw [integral_sub (hint hDU) (hint hB), hBI]
    change -(∫ x in Ω, DU x * φ x ∂μ) = _ at h
    linarith
  have hae : DU =ᵐ[μ.restrict Ω] B := by
    filter_upwards [hzero, ae_restrict_mem hΩ.measurableSet] with x hx hxs
    exact sub_eq_zero.mp (hx hxs)
  exact Measure.eqOn_open_of_ae_eq hae hΩ hDU hB

theorem ae_eq_fderiv_of_weak_deriv_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {Ω : Set E} (hΩ : IsOpen Ω) (v : E) {U R : E → ℝ}
    (hU : ContDiffOn ℝ 1 U Ω) (hR : LocallyIntegrableOn R Ω μ)
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, U x * fderiv ℝ φ x v ∂μ) = -∫ x in Ω, R x * φ x ∂μ) :
    R =ᵐ[μ.restrict Ω] fun x => fderiv ℝ U x v := by
  let D := fun x => fderiv ℝ U x v
  have hD : ContinuousOn D Ω :=
    (hU.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hz : ∀ᵐ x ∂μ, x ∈ Ω → (R - D) x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hR.sub (hD.locallyIntegrableOn hΩ.measurableSet))
    intro φ hφ hφc hφs
    have hDI : Integrable (fun x => D x * φ x) μ :=
      ((hD.mul hφ.continuous.continuousOn).continuous_of_tsupport_subset hΩ
        (tsupport_mul_subset_right.trans hφs)).integrable_of_hasCompactSupport hφc.mul_left
    have hRI : Integrable (fun x => R x * φ x) μ := by
      apply (integrableOn_iff_integrable_of_support_subset
        ((subset_tsupport (fun x => R x * φ x)).trans tsupport_mul_subset_right)).mp
      exact (hR.mul_continuousOn hφ.continuous.continuousOn hΩ.isLocallyClosed).integrableOn_compact_subset hφs hφc
    have h := hweak φ hφ hφc hφs
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn hΩ hU
      (hφ.of_le (by simp)) hφc hφs v] at h
    have hres (A : E → ℝ) : (∫ x in Ω, A x * φ x ∂μ) = ∫ x, A x * φ x ∂μ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun hs => hx (hφs hs)), mul_zero]
    simp_rw [hres] at h
    simp only [Pi.sub_apply, smul_eq_mul]
    simp_rw [mul_comm (φ _), sub_mul]
    rw [integral_sub hRI hDI]
    change -(∫ x, D x * φ x ∂μ) = _ at h
    linarith
  change ∀ᵐ x ∂μ.restrict Ω, R x = D x
  rw [ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [hz] with x hx hxs
  exact sub_eq_zero.mp (hx hxs)

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/WeakDerivativeClassical.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/WeakEquationClassical.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem weighted_divergence_eq_of_contDiffOn_ae_eq_of_locallyIntegrableOn
    {J : Set ℝ} {Ω : Set E} (hJ : IsOpen J) (hΩ : IsOpen Ω)
    {U u ρ F : ℝ × E → ℝ}
    {K : Fin d → ℝ × E → ℝ} {A : Fin d → Fin d → ℝ × E → ℝ}
    (hK : ∀ i, LocallyIntegrableOn (K i) (J ×ˢ Ω) (volume.prod volume))
    (hKw : ∀ i, ∀ᵐ t ∂volume.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => K i (t, z)) (fun z => U (t, z)) Ω)
    (hu : ContDiffOn ℝ 2 u (J ×ˢ Ω))
    (hUu : U =ᵐ[(volume.restrict J).prod (volume.restrict Ω)] u)
    (hρ : ContDiffOn ℝ 1 ρ (J ×ˢ Ω))
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) (J ×ˢ Ω)) (hF : ContinuousOn F (J ×ˢ Ω))
    (hweak : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ J ×ˢ Ω →
      (∫ x, ρ x * U x * fderiv ℝ φ x (1, 0) ∂(volume.restrict J).prod (volume.restrict Ω)) =
        (∑ i, ∑ j, ∫ x, A i j x * K i x * fderiv ℝ φ x (0, EuclideanSpace.single j 1)
          ∂(volume.restrict J).prod (volume.restrict Ω)) -
            ∫ x, F x * φ x ∂(volume.restrict J).prod (volume.restrict Ω)) :
    ∀ x ∈ J ×ˢ Ω, fderiv ℝ (fun y => ρ y * u y) x (1, 0) =
      (∑ i, ∑ j, fderiv ℝ (fun y => A i j y * fderiv ℝ u y (0, EuclideanSpace.single i 1))
        x (0, EuclideanSpace.single j 1)) + F x := by
  let ν : Measure (ℝ × E) := (volume : Measure ℝ).prod volume
  have hO := hJ.prod hΩ
  have hU : LocallyIntegrableOn U (J ×ˢ Ω) (volume.prod volume) :=
    LocallyIntegrableOn.congr (by simpa only [Measure.prod_restrict] using hUu.symm)
      (hu.continuousOn.locallyIntegrableOn hO.measurableSet)
  have hu₁ : ContDiffOn ℝ 1 u (J ×ˢ Ω) := hu.of_le (by norm_num)
  have hgrad (i) : K i =ᵐ[(volume.restrict J).prod (volume.restrict Ω)]
      fun x => fderiv ℝ u x (0, EuclideanSpace.single i 1) := by
    have h := ae_eq_fderiv_of_weak_deriv_of_contDiffOn (μ := ν) hO
      (0, EuclideanSpace.single i 1) hu₁ (hK i) (by
        intro φ hφ hφc hφs
        rw [← Measure.prod_restrict]
        refine (integral_congr_ae ?_).trans
          (integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv_of_locallyIntegrableOn
            hU (hK i) i (hKw i) φ hφ hφc hφs)
        filter_upwards [hUu] with x hx
        exact congrArg (fun z => z * fderiv ℝ φ x (0, EuclideanSpace.single i 1)) hx.symm)
    simpa only [ν, Measure.prod_restrict] using h
  have hDu (i) : ContDiffOn ℝ 1 (fun x => fderiv ℝ u x (0, EuclideanSpace.single i 1)) (J ×ˢ Ω) :=
    (hu.fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const
  have h := fderiv_eq_sum_fderiv_add_of_weak_divergence (μ := ν) hO
    (Finset.univ : Finset (Fin d × Fin d)) (1, 0)
    (fun ij => (0, EuclideanSpace.single ij.2 1))
    (hρ.mul hu₁) (fun ij _ => (hA ij.1 ij.2).mul (hDu ij.1)) hF (by
      intro φ hφ hφc hφs
      rw [← Measure.prod_restrict]
      simp only [Fintype.sum_prod_type]
      have hleft : (∫ x, ρ x * u x * fderiv ℝ φ x (1, 0)
          ∂(volume.restrict J).prod (volume.restrict Ω)) =
          ∫ x, ρ x * U x * fderiv ℝ φ x (1, 0) ∂(volume.restrict J).prod (volume.restrict Ω) := by
        apply integral_congr_ae
        filter_upwards [hUu] with x hx
        rw [hx]
      rw [hleft, hweak φ hφ hφc hφs]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply integral_congr_ae
      filter_upwards [hgrad i] with x hx
      rw [hx])
  simpa only [Fintype.sum_prod_type] using h

theorem weighted_divergence_eq_of_contDiffOn_ae_eq
    {J : Set ℝ} {Ω : Set E} (hJ : IsOpen J) (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {U u ρ F : ℝ × E → ℝ}
    {K : Fin d → ℝ × E → ℝ} {A : Fin d → Fin d → ℝ × E → ℝ}
    (hK : ∀ i, MemLp (K i) p ((volume.restrict J).prod (volume.restrict Ω)))
    (hKw : ∀ i, ∀ᵐ t ∂volume.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => K i (t, z)) (fun z => U (t, z)) Ω)
    (hu : ContDiffOn ℝ 2 u (J ×ˢ Ω))
    (hUu : U =ᵐ[(volume.restrict J).prod (volume.restrict Ω)] u)
    (hρ : ContDiffOn ℝ 1 ρ (J ×ˢ Ω))
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) (J ×ˢ Ω)) (hF : ContinuousOn F (J ×ˢ Ω))
    (hweak : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ J ×ˢ Ω →
      (∫ x, ρ x * U x * fderiv ℝ φ x (1, 0) ∂(volume.restrict J).prod (volume.restrict Ω)) =
        (∑ i, ∑ j, ∫ x, A i j x * K i x * fderiv ℝ φ x (0, EuclideanSpace.single j 1)
          ∂(volume.restrict J).prod (volume.restrict Ω)) -
            ∫ x, F x * φ x ∂(volume.restrict J).prod (volume.restrict Ω)) :
    ∀ x ∈ J ×ˢ Ω, fderiv ℝ (fun y => ρ y * u y) x (1, 0) =
      (∑ i, ∑ j, fderiv ℝ (fun y => A i j y * fderiv ℝ u y (0, EuclideanSpace.single i 1))
        x (0, EuclideanSpace.single j 1)) + F x := by
  refine weighted_divergence_eq_of_contDiffOn_ae_eq_of_locallyIntegrableOn hJ hΩ
    ?_ hKw hu hUu hρ hA hF hweak
  intro i
  apply locallyIntegrableOn_of_locallyIntegrable_restrict
  simpa only [Measure.prod_restrict] using (hK i).locallyIntegrable hp

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/WeakEquationClassical.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/WeakEquationAffine.lean ======
section


noncomputable section

open MeasureTheory Set
open scoped ContDiff Matrix

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Sobolev

theorem weak_divergence_comp_spatial_affineEquiv
    {d m : ℕ} (e : EuclideanSpace ℝ (Fin d) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin m))
    {J : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {U R : ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    {V : Fin m → ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    (hV : ∀ i, LocallyIntegrableOn (V i) (J ×ˢ Ω)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))))
    (hweak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ J ×ˢ Ω →
      (∫ p in J ×ˢ Ω, U p * fderiv ℝ φ p (1, 0) ∂volume.prod volume) =
        (∑ i, ∫ p in J ×ˢ Ω, V i p * fderiv ℝ φ p (0, EuclideanSpace.single i 1)
          ∂volume.prod volume) - ∫ p in J ×ˢ Ω, R p * φ p ∂volume.prod volume) :
    ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ J ×ˢ (e ⁻¹' Ω) →
      (∫ p in J ×ˢ (e ⁻¹' Ω), U (p.1, e p.2) * fderiv ℝ φ p (1, 0) ∂volume.prod volume) =
        (∑ j, ∫ p in J ×ˢ (e ⁻¹' Ω),
          (∑ i, e.toAffineEquiv.linear.symm (EuclideanSpace.single i 1) j * V i (p.1, e p.2)) *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂volume.prod volume) -
        ∫ p in J ×ˢ (e ⁻¹' Ω), R (p.1, e p.2) * φ p ∂volume.prod volume := by
  let ep := (ContinuousAffineEquiv.refl ℝ ℝ).prodCongr e
  let μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)) := volume.prod volume
  let ν : Measure (ℝ × EuclideanSpace ℝ (Fin m)) := volume.prod volume
  let W := fun i j => e.toAffineEquiv.linear.symm (EuclideanSpace.single i 1) j
  have hpre : ep ⁻¹' (J ×ˢ Ω) = J ×ˢ (e ⁻¹' Ω) := rfl
  have htime : ep.toAffineEquiv.linear (1, 0) = (1, 0) := by
    change ((1 : ℝ), e.toAffineEquiv.linear 0) = (1, 0)
    rw [map_zero]
  have hspace (i : Fin m) : ep.toAffineEquiv.linear
      (0, e.toAffineEquiv.linear.symm (EuclideanSpace.single i 1)) = (0, EuclideanSpace.single i 1) := by
    change ((0 : ℝ), e.toAffineEquiv.linear
      (e.toAffineEquiv.linear.symm (EuclideanSpace.single i 1))) = (0, EuclideanSpace.single i 1)
    rw [LinearEquiv.apply_symm_apply]
  have ht := weak_divergence_comp_affineEquiv ep (μ := μ) (ν := ν) Finset.univ (1, 0)
    (fun i : Fin m => (0, e.toAffineEquiv.linear.symm (EuclideanSpace.single i 1)))
    (U := U) (V := V) (R := R)
    (fun φ hφ hφc hφs => by simpa only [htime, hspace] using hweak φ hφ hφc hφs)
  intro φ hφ hφc hφs
  have hbase := ht φ hφ hφc (hpre.symm ▸ hφs)
  change (∫ p in J ×ˢ (e ⁻¹' Ω), U (ep p) * fderiv ℝ φ p (1, 0) ∂μ) = _
  rw [hpre] at hbase
  rw [hbase]
  congr 1
  have hdir (p : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin m) :
      fderiv ℝ φ p (0, e.toAffineEquiv.linear.symm (EuclideanSpace.single i 1)) =
        ∑ j, W i j * fderiv ℝ φ p (0, EuclideanSpace.single j 1) := by
    have hv : (∑ j, W i j • EuclideanSpace.single j 1) =
        e.toAffineEquiv.linear.symm (EuclideanSpace.single i 1) := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr
          (e.toAffineEquiv.linear.symm (EuclideanSpace.single i 1))
    have hp : (∑ j, W i j • ((0 : ℝ), EuclideanSpace.single j 1)) =
        (0, e.toAffineEquiv.linear.symm (EuclideanSpace.single i 1)) := by
      simpa only [map_sum, map_smul, ContinuousLinearMap.inr_apply] using
        congrArg (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) hv
    conv_lhs => rw [← hp]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hVp (i) : LocallyIntegrableOn (V i ∘ ep) (J ×ˢ (e ⁻¹' Ω)) μ := by
    simpa only [hpre] using (hV i).comp_affineEquiv ep (μ := μ)
  have hint (i : Fin m) (j : Fin d) : Integrable
      (fun p => V i (ep p) * fderiv ℝ φ p (0, EuclideanSpace.single j 1))
      (μ.restrict (J ×ˢ (e ⁻¹' Ω))) := by
    let ψ := fun p => fderiv ℝ φ p (0, EuclideanSpace.single j 1)
    have hψ : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hψc : HasCompactSupport ψ := hφc.fderiv_apply (𝕜 := ℝ) _
    have hψs : tsupport ψ ⊆ J ×ˢ (e ⁻¹' Ω) := (tsupport_fderiv_apply_subset ℝ _).trans hφs
    apply Integrable.mono_measure _ Measure.restrict_le_self
    apply (integrableOn_iff_integrable_of_support_subset
      ((subset_tsupport (fun p => V i (ep p) * ψ p)).trans tsupport_mul_subset_right)).mp
    exact ((hVp i).integrableOn_compact_subset hψs hψc).mul_continuousOn hψ.continuousOn hψc
  have hl (i j p) : V i (ep p) * (W i j * fderiv ℝ φ p (0, EuclideanSpace.single j 1)) =
      W i j * (V i (ep p) * fderiv ℝ φ p (0, EuclideanSpace.single j 1)) := by ring
  simp only [hdir, Finset.mul_sum, hl, Finset.sum_mul, mul_assoc]
  have hsleft (i) :
      (∫ p in J ×ˢ (e ⁻¹' Ω), ∑ j, W i j * (V i (ep p) *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1)) ∂μ) =
      ∑ j, ∫ p in J ×ˢ (e ⁻¹' Ω), W i j * (V i (ep p) *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1)) ∂μ :=
    integral_finsetSum _ (fun j _ => (hint i j).const_mul (W i j))
  have hsright (j) :
      (∫ p in J ×ˢ (e ⁻¹' Ω), ∑ i, W i j * (V i (ep p) *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1)) ∂μ) =
      ∑ i, ∫ p in J ×ˢ (e ⁻¹' Ω), W i j * (V i (ep p) *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1)) ∂μ :=
    integral_finsetSum _ (fun i _ => (hint i j).const_mul (W i j))
  change (∑ i, ∫ p in J ×ˢ (e ⁻¹' Ω), ∑ j, W i j * (V i (ep p) *
    fderiv ℝ φ p (0, EuclideanSpace.single j 1)) ∂μ) =
      ∑ j, ∫ p in J ×ˢ (e ⁻¹' Ω), ∑ i, W i j * (V i (ep p) *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1)) ∂μ
  simp only [hsleft, hsright]
  exact Finset.sum_comm

theorem weighted_divergence_comp_spatial_affineEquiv
    {d : ℕ} (e : EuclideanSpace ℝ (Fin d) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin d))
    {J : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ U R : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {K : ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    {A : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hV : ∀ j, LocallyIntegrableOn (fun p => ((A p).transpose *ᵥ K p) j) (J ×ˢ Ω)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (hweak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ J ×ˢ Ω →
      (∫ p in J ×ˢ Ω, ρ p * U p * fderiv ℝ φ p (1, 0) ∂volume.prod volume) =
        (∑ j, ∫ p in J ×ˢ Ω, ((A p).transpose *ᵥ K p) j *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂volume.prod volume) -
        ∫ p in J ×ˢ Ω, R p * φ p ∂volume.prod volume) :
    let C := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis e.toAffineEquiv.linear.toLinearMap
    let c := |e.toAffineEquiv.linear.toLinearMap.det|
    let ρ' := fun p : ℝ × EuclideanSpace ℝ (Fin d) => c * ρ (p.1, e p.2)
    let K' := fun p : ℝ × EuclideanSpace ℝ (Fin d) => C.transpose *ᵥ K (p.1, e p.2)
    let A' := fun p : ℝ × EuclideanSpace ℝ (Fin d) => c • (C⁻¹ * A (p.1, e p.2) * C⁻¹.transpose)
    ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ J ×ˢ (e ⁻¹' Ω) →
      (∫ p in J ×ˢ (e ⁻¹' Ω), ρ' p * U (p.1, e p.2) * fderiv ℝ φ p (1, 0)
        ∂volume.prod volume) =
        (∑ j, ∫ p in J ×ˢ (e ⁻¹' Ω), ((A' p).transpose *ᵥ K' p) j *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂volume.prod volume) -
        ∫ p in J ×ˢ (e ⁻¹' Ω), c * R (p.1, e p.2) * φ p ∂volume.prod volume := by
  intro C c ρ' K' A' φ hφ hφc hφs
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hC : IsUnit C.det := e.toAffineEquiv.linear.isUnit_det b b
  have hCi : C⁻¹ = LinearMap.toMatrix b b e.toAffineEquiv.linear.symm.toLinearMap := by
    apply Matrix.inv_eq_left_inv
    simpa only [LinearEquiv.symm_comp, LinearMap.toMatrix_id] using
      (LinearMap.toMatrix_comp b b b e.toAffineEquiv.linear.symm.toLinearMap
        e.toAffineEquiv.linear.toLinearMap).symm
  have hCi_apply (i j) : C⁻¹ i j =
      e.toAffineEquiv.linear.symm (EuclideanSpace.single j 1) i := by
    rw [hCi]
    simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, LinearEquiv.coe_coe]
  have hflux (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      (A' p).transpose *ᵥ K' p =
        c • (C⁻¹ *ᵥ ((A (p.1, e p.2)).transpose *ᵥ K (p.1, e p.2))) := by
    dsimp only [A', K']
    rw [Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    congr 1
    simp only [Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv C hC, Matrix.transpose_one, Matrix.mul_one]
  have h := weak_divergence_comp_spatial_affineEquiv e (U := fun p => ρ p * U p)
    (V := fun j p => ((A p).transpose *ᵥ K p) j) (R := R) hV hweak φ hφ hφc hφs
  have hi (p : ℝ × EuclideanSpace ℝ (Fin d)) (j) :
      ((A' p).transpose *ᵥ K' p) j =
        c * ∑ i, e.toAffineEquiv.linear.symm (EuclideanSpace.single i 1) j *
          ((A (p.1, e p.2)).transpose *ᵥ K (p.1, e p.2)) i := by
    rw [hflux]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hCi_apply]
  simp only [ρ', hi, mul_assoc, integral_const_mul, ← Finset.mul_sum]
  simpa only [mul_assoc, mul_sub] using congrArg (fun x : ℝ => c * x) h

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/WeakEquationAffine.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/MixedWeakPartial.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "X" => EuclideanSpace ℝ (Fin (d + 1))

private def spaceTimeEquiv : X ≃L[ℝ] ℝ × E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, WithLp.toLp 2 (fun i => x i.succ))
      invFun := fun p => WithLp.toLp 2 (Fin.cons p.1 p.2)
      left_inv := by
        intro x
        ext i
        cases i using Fin.cases <;> rfl
      right_inv := by
        intro p
        ext i <;> rfl
      map_add' := by
        intro x y
        ext i <;> rfl
      map_smul' := by
        intro a x
        ext i <;> rfl }

private theorem spaceTimeEquiv_measurePreserving :
    MeasurePreserving (spaceTimeEquiv (d := d)) volume
      ((volume : Measure ℝ).prod (volume : Measure E)) := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_toLp (Fin d))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin (d + 1))))
  have heq : (Prod.map id (WithLp.toLp 2) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0) ∘ WithLp.ofLp) =
      spaceTimeEquiv (d := d) := by
    funext x
    apply Prod.ext
    · rfl
    · ext i
      change x (Fin.succAbove 0 i) = x i.succ
      simp
  rwa [heq] at h

private theorem spaceTimeEquiv_single_zero :
    spaceTimeEquiv (EuclideanSpace.single (0 : Fin (d + 1)) 1) = (1, (0 : E)) := by
  ext i <;> simp [spaceTimeEquiv]

private theorem spaceTimeEquiv_single_succ (i : Fin d) :
    spaceTimeEquiv (EuclideanSpace.single i.succ 1) = (0, EuclideanSpace.single i 1) := by
  ext j <;> simp [spaceTimeEquiv]

private theorem spaceTimeEquiv_restrict_measurePreserving (J : Set ℝ) (Ω : Set E) :
    MeasurePreserving (spaceTimeEquiv (d := d))
      (volume.restrict (spaceTimeEquiv ⁻¹' (J ×ˢ Ω)))
      ((volume.restrict J).prod (volume.restrict Ω)) := by
  have h := spaceTimeEquiv_measurePreserving.restrict_preimage_emb
    (spaceTimeEquiv (d := d)).toHomeomorph.isClosedEmbedding.measurableEmbedding (J ×ˢ Ω)
  rwa [← Measure.prod_restrict] at h

private theorem hasWeakPartialDeriv_comp_spaceTimeEquiv
    {J : Set ℝ} {Ω : Set E} {U V : ℝ × E → ℝ} (i : Fin (d + 1))
    (h : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ J ×ˢ Ω →
      (∫ p, U p * fderiv ℝ φ p (spaceTimeEquiv (EuclideanSpace.single i 1))
        ∂(volume.restrict J).prod (volume.restrict Ω)) =
        -∫ p, V p * φ p ∂(volume.restrict J).prod (volume.restrict Ω)) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => V (spaceTimeEquiv x))
      (fun x => U (spaceTimeEquiv x)) (spaceTimeEquiv ⁻¹' (J ×ˢ Ω)) := by
  apply weak_deriv_comp_affineEquiv (spaceTimeEquiv (d := d)).toContinuousAffineEquiv
    (μ := volume) (ν := (volume : Measure ℝ).prod (volume : Measure E))
    (EuclideanSpace.single i 1)
  intro φ hφ hφc hφs
  have hlinear : (spaceTimeEquiv (d := d)).toContinuousAffineEquiv.toAffineEquiv.linear
      (EuclideanSpace.single i 1) = spaceTimeEquiv (EuclideanSpace.single i 1) := rfl
  simpa only [hlinear, ← Measure.prod_restrict] using h φ hφ hφc hφs

private theorem memWkp_comp_spaceTimeEquiv_of_mixed_weak_partial_trees
    {J : Set ℝ} {Ω : Set E} (hJ : IsOpen J) (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (N : ℕ)
    (P : ℕ → ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p ((volume.restrict J).prod (volume.restrict Ω)))
    (hPw : ∀ k ≤ N, ∀ m < N, ∀ β i, ∀ᵐ t ∂volume.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => P k (m + 1) (Fin.cons i β) (t, z)) (fun z => P k m β (t, z)) Ω)
    (hPt : ∀ k < N, ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ J ×ˢ Ω →
      (∫ x, P k 0 (fun i => Fin.elim0 i) x * fderiv ℝ φ x (1, 0)
        ∂(volume.restrict J).prod (volume.restrict Ω)) =
        -∫ x, P (k + 1) 0 (fun i => Fin.elim0 i) x * φ x
          ∂(volume.restrict J).prod (volume.restrict Ω)) :
    MemWkp N p (fun x => P 0 0 (fun i => Fin.elim0 i) (spaceTimeEquiv x))
      (spaceTimeEquiv ⁻¹' (J ×ˢ Ω)) := by
  let e := spaceTimeEquiv (d := d)
  have hO : IsOpen (e ⁻¹' (J ×ˢ Ω)) := (hJ.prod hΩ).preimage e.continuous
  have hmem (k m β) : MemLp (fun x => P k m β (e x)) p (volume.restrict (e ⁻¹' (J ×ˢ Ω))) :=
    (Lp.memLp (P k m β)).comp_measurePreserving (spaceTimeEquiv_restrict_measurePreserving J Ω)
  have htime (k) (hk : k < N) := integral_fderiv_prod_left_eq_neg_of_finite_weak_partial_trees N
    (1 : ℝ) (fun m β x => P k m β x) (fun m β x => P (k + 1) m β x)
    (fun m _ β => (Lp.memLp (P k m β)).locallyIntegrable hp)
    (fun m _ β => (Lp.memLp (P (k + 1) m β)).locallyIntegrable hp)
    (hPw k (by omega)) (hPw (k + 1) (by omega)) (hPt k hk)
  have hnode : ∀ r k m β, k + r ≤ N → m + r ≤ N →
      MemWkp r p (fun x => P k m β (e x)) (e ⁻¹' (J ×ˢ Ω)) := by
    intro r
    induction r with
    | zero =>
      intro k m β hk hm
      exact hmem k m β
    | succ r ih =>
      intro k m β hk hm
      let D : Fin (d + 1) → X → ℝ := Fin.cases
        (fun x => P (k + 1) m β (e x))
        (fun i x => P k (m + 1) (Fin.cons i β) (e x))
      apply memWkp_succ_of_hasWeakPartialDeriv hp hO (hmem k m β) (g := D)
      · intro i
        cases i using Fin.cases with
        | zero => exact ih (k + 1) m β (by omega) (by omega)
        | succ i => exact ih k (m + 1) (Fin.cons i β) (by omega) (by omega)
      · intro i
        cases i using Fin.cases with
        | zero =>
          apply hasWeakPartialDeriv_comp_spaceTimeEquiv
          rw [spaceTimeEquiv_single_zero]
          exact htime k (by omega) m (by omega) β
        | succ i =>
          apply hasWeakPartialDeriv_comp_spaceTimeEquiv
          rw [spaceTimeEquiv_single_succ]
          intro φ hφ hφc hφs
          exact integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
            ((Lp.memLp (P k m β)).locallyIntegrable hp)
            ((Lp.memLp (P k (m + 1) (Fin.cons i β))).locallyIntegrable hp) i
            (hPw k (by omega) m (by omega) β i) φ hφ hφc
            (hφs.trans (prod_mono (subset_univ _) Subset.rfl))
  exact hnode N 0 0 (fun i => Fin.elim0 i) (by omega) (by omega)

theorem exists_contDiffOn_ae_eq_of_mixed_weak_partial_trees
    {J : Set ℝ} {Ω : Set E} (hJ : IsOpen J) (hΩ : IsOpen Ω) (U : ℝ × E → ℝ)
    (h : ∀ N : ℕ, ∃ P : ℕ → ∀ m : ℕ, (Fin m → Fin d) →
        Lp ℝ 2 ((volume.restrict J).prod (volume.restrict Ω)),
      (P 0 0 (fun i => Fin.elim0 i) =ᵐ[(volume.restrict J).prod (volume.restrict Ω)] U) ∧
      (∀ k ≤ N, ∀ m < N, ∀ β i, ∀ᵐ t ∂volume.restrict J, DeGiorgi.HasWeakPartialDeriv i
        (fun z => P k (m + 1) (Fin.cons i β) (t, z)) (fun z => P k m β (t, z)) Ω) ∧
      ∀ k < N, ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ J ×ˢ Ω →
        (∫ x, P k 0 (fun i => Fin.elim0 i) x * fderiv ℝ φ x (1, 0)
          ∂(volume.restrict J).prod (volume.restrict Ω)) =
          -∫ x, P (k + 1) 0 (fun i => Fin.elim0 i) x * φ x
            ∂(volume.restrict J).prod (volume.restrict Ω)) :
    ∃ u : ℝ × E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u (J ×ˢ Ω) ∧
      U =ᵐ[(volume.restrict J).prod (volume.restrict Ω)] u := by
  let e := spaceTimeEquiv (d := d)
  have hO : IsOpen (e ⁻¹' (J ×ˢ Ω)) := (hJ.prod hΩ).preimage e.continuous
  have hν := spaceTimeEquiv_restrict_measurePreserving J Ω
  have hsob (N : ℕ) : MemWkp N 2 (fun x => U (e x)) (e ⁻¹' (J ×ˢ Ω)) := by
    obtain ⟨P, hP, hPw, hPt⟩ := h N
    have hp : 1 ≤ (2 : ℝ≥0∞) := by norm_num
    have hreg := memWkp_comp_spaceTimeEquiv_of_mixed_weak_partial_trees hJ hΩ hp N P hPw hPt
    exact (MemWkp_congr_ae hp hO (hν.quasiMeasurePreserving.ae hP)).mp hreg
  obtain ⟨v, hv, huv⟩ := EuclideanIteratedEmbedding.exists_contDiffOn_ae_eq_of_forall_memWkp_two hO hsob
  refine ⟨fun p => v (e.symm p), ?_, ?_⟩
  · exact hv.comp e.symm.contDiff.contDiffOn (fun p hp => by
      change e (e.symm p) ∈ J ×ˢ Ω
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp)
  · have hνsymm := MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv hν
    filter_upwards [hνsymm.quasiMeasurePreserving.ae huv] with p hp
    change U (e (e.symm p)) = v (e.symm p) at hp
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp

theorem contDiffOn_of_continuousOn_of_mixed_weak_partial_trees
    {J : Set ℝ} {Ω : Set E} (hJ : IsOpen J) (hΩ : IsOpen Ω) (U : ℝ × E → ℝ)
    (hU : ContinuousOn U (J ×ˢ Ω))
    (h : ∀ N : ℕ, ∃ P : ℕ → ∀ m : ℕ, (Fin m → Fin d) →
        Lp ℝ 2 ((volume.restrict J).prod (volume.restrict Ω)),
      (P 0 0 (fun i => Fin.elim0 i) =ᵐ[(volume.restrict J).prod (volume.restrict Ω)] U) ∧
      (∀ k ≤ N, ∀ m < N, ∀ β i, ∀ᵐ t ∂volume.restrict J, DeGiorgi.HasWeakPartialDeriv i
        (fun z => P k (m + 1) (Fin.cons i β) (t, z)) (fun z => P k m β (t, z)) Ω) ∧
      ∀ k < N, ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ J ×ˢ Ω →
        (∫ x, P k 0 (fun i => Fin.elim0 i) x * fderiv ℝ φ x (1, 0)
          ∂(volume.restrict J).prod (volume.restrict Ω)) =
          -∫ x, P (k + 1) 0 (fun i => Fin.elim0 i) x * φ x
            ∂(volume.restrict J).prod (volume.restrict Ω)) :
    ContDiffOn ℝ (⊤ : ℕ∞) U (J ×ˢ Ω) := by
  obtain ⟨u, hu, hUu⟩ := exists_contDiffOn_ae_eq_of_mixed_weak_partial_trees hJ hΩ U h
  rw [Measure.prod_restrict] at hUu
  exact hu.congr (Measure.eqOn_open_of_ae_eq hUu (hJ.prod hΩ) hU hu.continuousOn)

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/MixedWeakPartial.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/SecondOrderWeakRegularity.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_lp_mixed_weak_partial_trees_of_second_order_evolution
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} [IsLocallyFiniteMeasure μ]
    {J V : Set Z} (hJ : IsCompact J) (hV : IsOpen V) (hJV : J ⊆ V)
    {W Ω : Set E} (hW : IsOpen W) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩW : closure Ω ⊆ W)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (v : Z)
    (U : ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)))
    (F : ℕ → ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)))
    (hU : ∀ m β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => U (m + 1) (Fin.cons i β) (t, z)) (fun z => U m β (t, z)) Ω)
    (hF : ∀ k m β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => F k (m + 1) (Fin.cons i β) (t, z)) (fun z => F k m β (t, z)) Ω)
    (hFt : ∀ k (φ : Z × E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ interior J ×ˢ Ω →
      (∫ q, F k 0 (fun i => Fin.elim0 i) q * fderiv ℝ φ q (v, 0)
        ∂(μ.restrict J).prod (volume.restrict Ω)) =
        -∫ q, F (k + 1) 0 (fun i => Fin.elim0 i) q * φ q ∂(μ.restrict J).prod (volume.restrict Ω))
    (B : Fin d → Fin d → Z × E → ℝ) (C : Fin d → Z × E → ℝ) (s q : Z × E → ℝ)
    (hB : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (B i j) (V ×ˢ W))
    (hC : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (C i) (V ×ˢ W))
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) s (V ×ˢ W))
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) q (V ×ˢ W))
    (hweak : ∀ φ : Z × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ interior J ×ˢ Ω →
      (∫ x, U 0 (fun i => Fin.elim0 i) x * fderiv ℝ φ x (v, 0)
        ∂(μ.restrict J).prod (volume.restrict Ω)) =
        -∫ x, ((∑ i, ∑ j, B i j x * U 2 (Fin.cons j (Fin.cons i (fun l => Fin.elim0 l))) x) +
          (∑ i, C i x * U 1 (Fin.cons i (fun l => Fin.elim0 l)) x) +
          q x * U 0 (fun i => Fin.elim0 i) x + s x * F 0 0 (fun i => Fin.elim0 i) x) * φ x
          ∂(μ.restrict J).prod (volume.restrict Ω)) :
    ∀ K N : ℕ, ∃ P : ℕ → ∀ m : ℕ, (Fin m → Fin d) →
        Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)),
      P 0 0 (fun i => Fin.elim0 i) = U 0 (fun i => Fin.elim0 i) ∧
      (∀ k ≤ K, ∀ m < N, ∀ β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
        (fun z => P k (m + 1) (Fin.cons i β) (t, z)) (fun z => P k m β (t, z)) Ω) ∧
      ∀ k < K, ∀ φ : Z × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ interior J ×ˢ Ω →
        (∫ x, P k 0 (fun i => Fin.elim0 i) x * fderiv ℝ φ x (v, 0)
          ∂(μ.restrict J).prod (volume.restrict Ω)) =
          -∫ x, P (k + 1) 0 (fun i => Fin.elim0 i) x * φ x
            ∂(μ.restrict J).prod (volume.restrict Ω) := by
  let e : Fin 0 → Fin d := fun i => Fin.elim0 i
  have hmem : ∀ᵐ x ∂(μ.restrict J).prod (volume.restrict Ω), x ∈ J ×ˢ Ω := by
    apply (Measure.ae_prod_iff_ae_ae (hJ.measurableSet.prod hΩ.measurableSet)).mpr
    filter_upwards [ae_restrict_mem hJ.measurableSet] with t ht
    exact (ae_restrict_mem hΩ.measurableSet).mono fun z hz => ⟨ht, hz⟩
  have hbounded {A : Z × E → ℝ} (hA : ContDiffOn ℝ (⊤ : ℕ∞) A (V ×ˢ W)) :
      MemLp A ∞ ((μ.restrict J).prod (volume.restrict Ω)) := by
    have h := (hA.continuousOn.mono (prod_mono hJV hΩW)).memLp_top_of_subset_isCompact
      (hJ.prod hΩc) (hJ.measurableSet.prod hΩ.measurableSet)
      (prod_mono Subset.rfl subset_closure) (μ := (μ.restrict J).prod (volume.restrict Ω))
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at h
  let r := fun x => (∑ i, ∑ j, B i j x * U 2 (Fin.cons j (Fin.cons i e)) x) +
    (∑ i, C i x * U 1 (Fin.cons i e) x) + q x * U 0 e x + s x * F 0 0 e x
  have hBmul (i j) : MemLp (fun x => B i j x * U 2 (Fin.cons j (Fin.cons i e)) x) p
      ((μ.restrict J).prod (volume.restrict Ω)) :=
    (hbounded (hB i j)).mul (Lp.memLp (U 2 (Fin.cons j (Fin.cons i e))))
  have hCmul (i) : MemLp (fun x => C i x * U 1 (Fin.cons i e) x) p
      ((μ.restrict J).prod (volume.restrict Ω)) :=
    (hbounded (hC i)).mul (Lp.memLp (U 1 (Fin.cons i e)))
  have hqmul : MemLp (fun x => q x * U 0 e x) p
      ((μ.restrict J).prod (volume.restrict Ω)) :=
    (hbounded hq).mul (Lp.memLp (U 0 e))
  have hsmul : MemLp (fun x => s x * F 0 0 e x) p
      ((μ.restrict J).prod (volume.restrict Ω)) :=
    (hbounded hs).mul (Lp.memLp (F 0 0 e))
  have hsumB : MemLp (fun x => ∑ i, ∑ j, B i j x * U 2 (Fin.cons j (Fin.cons i e)) x) p
      ((μ.restrict J).prod (volume.restrict Ω)) :=
    memLp_finsetSum Finset.univ (fun i _ => memLp_finsetSum Finset.univ (fun j _ => hBmul i j))
  have hsumC : MemLp (fun x => ∑ i, C i x * U 1 (Fin.cons i e) x) p
      ((μ.restrict J).prod (volume.restrict Ω)) :=
    memLp_finsetSum Finset.univ (fun i _ => hCmul i)
  have hr' : MemLp (fun x =>
      (∑ i, ∑ j, B i j x * U 2 (Fin.cons j (Fin.cons i e)) x) +
        (∑ i, C i x * U 1 (Fin.cons i e) x) + q x * U 0 e x + s x * F 0 0 e x) p
      ((μ.restrict J).prod (volume.restrict Ω)) :=
    ((hsumB.add hsumC).add hqmul).add hsmul
  have hr : MemLp r p ((μ.restrict J).prod (volume.restrict Ω)) := by
    simpa only [r] using hr'
  let R := hr.toLp r
  have hR : R =ᵐ[(μ.restrict J).prod (volume.restrict Ω)] r := hr.coeFn_toLp
  have hRtime (φ : Z × E → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ interior J ×ˢ Ω) :
      (∫ x, U 0 e x * fderiv ℝ φ x (v, 0) ∂(μ.restrict J).prod (volume.restrict Ω)) =
        -∫ x, R x * φ x ∂(μ.restrict J).prod (volume.restrict Ω) := by
    refine (hweak φ hφ hφc hφs).trans ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [hR] with x hx
    rw [hx]
  intro K
  induction K with
  | zero =>
    intro N
    exact ⟨fun _ => U, rfl, fun _ _ m _ β i => hU m β i, fun k hk => by omega⟩
  | succ K ih =>
    intro N
    obtain ⟨P, hP, hPw, hPt⟩ := ih (N + 2)
    have hPalign := eq_of_finite_weak_partial_trees hp hΩ (N + 2) (P 0) U
      (hPw 0 (by omega)) (fun m _ β i => hU m β i) hP
    have hPtime (k) (hk : k < K) := integral_fderiv_prod_left_eq_neg_of_finite_weak_partial_trees
      (N + 2) v (fun m β x => P k m β x) (fun m β x => P (k + 1) m β x)
      (fun m _ β => (Lp.memLp (P k m β)).locallyIntegrable hp)
      (fun m _ β => (Lp.memLp (P (k + 1) m β)).locallyIntegrable hp)
      (hPw k (by omega)) (hPw (k + 1) (by omega)) (hPt k hk)
    let Idx := (Fin d × Fin d) ⊕ (Fin d ⊕ Bool)
    let A : Idx → Z × E → ℝ :=
      Sum.elim (fun ij => B ij.1 ij.2) (Sum.elim C (fun b => if b then s else q))
    let Y : Idx → ℕ → ∀ m : ℕ, (Fin m → Fin d) →
        Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)) :=
      Sum.elim (fun ij k m β => P k (m + 2) (Fin.snoc (Fin.snoc β ij.2) ij.1))
        (Sum.elim (fun i k m β => P k (m + 1) (Fin.snoc β i))
          (fun b k m β => if b then F k m β else P k m β))
    have hA (i) : ContDiffOn ℝ (⊤ : ℕ∞) (A i) (V ×ˢ W) := by
      rcases i with ij | (i | b)
      · exact hB ij.1 ij.2
      · exact hC i
      · cases b
        · exact hq
        · exact hs
    have hY (j : Idx) (k) (hk : k ≤ K) (m) (hm : m < N) (β i) : ∀ᵐ t ∂μ.restrict J,
        DeGiorgi.HasWeakPartialDeriv i
          (fun z => Y j k (m + 1) (Fin.cons i β) (t, z)) (fun z => Y j k m β (t, z)) Ω := by
      rcases j with ij | (j | b)
      · simpa only [Y, Sum.elim_inl, Fin.cons_snoc_eq_snoc_cons] using
          hPw k hk (m + 2) (by omega) (Fin.snoc (Fin.snoc β ij.2) ij.1) i
      · simpa only [Y, Sum.elim_inr, Sum.elim_inl, Fin.cons_snoc_eq_snoc_cons] using
          hPw k hk (m + 1) (by omega) (Fin.snoc β j) i
      · cases b
        · exact hPw k hk m (by omega) β i
        · exact hF k m β i
    have hsnoc (i : Fin d) : (Fin.snoc e i : Fin 1 → Fin d) = Fin.cons i e := by
      ext j; fin_cases j; rfl
    have hsnoc₂ (i j : Fin d) : (Fin.snoc (Fin.cons j e) i : Fin 2 → Fin d) =
        Fin.cons j (Fin.cons i e) := by ext l; fin_cases l <;> rfl
    have hYt (j : Idx) (k) (hk : k < K) (φ : Z × E → ℝ)
        (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
        (hφs : tsupport φ ⊆ interior J ×ˢ Ω) :
        (∫ x, Y j k 0 e x * fderiv ℝ φ x (v, 0) ∂(μ.restrict J).prod (volume.restrict Ω)) =
          -∫ x, Y j (k + 1) 0 e x * φ x ∂(μ.restrict J).prod (volume.restrict Ω) := by
      rcases j with ij | (j | b)
      · simpa only [Y, Sum.elim_inl, hsnoc, hsnoc₂] using
          hPtime k hk 2 (by omega) (Fin.cons ij.2 (Fin.cons ij.1 e)) φ hφ hφc hφs
      · simpa only [Y, Sum.elim_inr, Sum.elim_inl, hsnoc] using
          hPtime k hk 1 (by omega) (Fin.cons j e) φ hφ hφc hφs
      · cases b
        · exact hPt k hk φ hφ hφc hφs
        · exact hFt k φ hφ hφc hφs
    have hsum : R =ᵐ[(μ.restrict J).prod (volume.restrict Ω)] fun x =>
        ∑ j : Idx, A j x * Y j 0 0 e x := by
      filter_upwards [hR] with x hx
      rw [hx]
      simp only [Idx, A, Y, Fintype.sum_sum_type, Fintype.sum_bool, Bool.false_eq_true,
        ↓reduceIte, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, hsnoc, hsnoc₂,
        hPalign 2 (by omega), hPalign 1 (by omega), hPalign 0 (by omega)]
      dsimp only [r]
      ring
    obtain ⟨T, hT, hTw, hTt⟩ := exists_lp_mixed_weak_partial_trees_of_finite_sum
      hJ hV hJV hW hΩ hΩc hΩW hp K N v R A hA Y hY hYt hsum
    let Q : ℕ → ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω))
      | 0 => P 0
      | k + 1 => T k
    refine ⟨Q, hP, ?_, ?_⟩
    · intro k hk m hm β i
      cases k with
      | zero => exact hPw 0 (by omega) m (by omega) β i
      | succ k => exact hTw k (by omega) m hm β i
    · intro k hk φ hφ hφc hφs
      cases k with
      | zero =>
        change (∫ x, P 0 0 e x * fderiv ℝ φ x (v, 0) ∂(μ.restrict J).prod (volume.restrict Ω)) =
          -∫ x, T 0 0 e x * φ x ∂(μ.restrict J).prod (volume.restrict Ω)
        rw [hP, hT]
        exact hRtime φ hφ hφc hφs
      | succ k => exact hTt k (by omega) φ hφ hφc hφs

theorem exists_lp_mixed_weak_partial_trees_of_weighted_divergence
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} [IsLocallyFiniteMeasure μ]
    {J V : Set Z} (hJ : IsCompact J) (hV : IsOpen V) (hJV : J ⊆ V)
    {W Ω : Set E} (hW : IsOpen W) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩW : closure Ω ⊆ W)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (v : Z)
    (U : ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)))
    (F : ℕ → ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)))
    (hU : ∀ m β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => U (m + 1) (Fin.cons i β) (t, z)) (fun z => U m β (t, z)) Ω)
    (hF : ∀ k m β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => F k (m + 1) (Fin.cons i β) (t, z)) (fun z => F k m β (t, z)) Ω)
    (hFt : ∀ k (φ : Z × E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ interior J ×ˢ Ω →
      (∫ q, F k 0 (fun i => Fin.elim0 i) q * fderiv ℝ φ q (v, 0)
        ∂(μ.restrict J).prod (volume.restrict Ω)) =
        -∫ q, F (k + 1) 0 (fun i => Fin.elim0 i) q * φ q ∂(μ.restrict J).prod (volume.restrict Ω))
    (ρ : Z × E → ℝ) (A : Fin d → Fin d → Z × E → ℝ)
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (V ×ˢ W)) (hρne : ∀ x ∈ V ×ˢ W, ρ x ≠ 0)
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (V ×ˢ W))
    (hweak : ∀ φ : Z × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ interior J ×ˢ Ω →
      (∫ x, ρ x * U 0 (fun i => Fin.elim0 i) x * fderiv ℝ φ x (v, 0)
        ∂(μ.restrict J).prod (volume.restrict Ω)) =
        (∑ i, ∑ j, ∫ x, A i j x * U 1 (Fin.cons i (fun l => Fin.elim0 l)) x *
          fderiv ℝ φ x (0, EuclideanSpace.single j 1) ∂(μ.restrict J).prod (volume.restrict Ω)) -
            ∫ x, F 0 0 (fun i => Fin.elim0 i) x * φ x ∂(μ.restrict J).prod (volume.restrict Ω)) :
    ∀ K N : ℕ, ∃ P : ℕ → ∀ m : ℕ, (Fin m → Fin d) →
        Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)),
      P 0 0 (fun i => Fin.elim0 i) = U 0 (fun i => Fin.elim0 i) ∧
      (∀ k ≤ K, ∀ m < N, ∀ β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
        (fun z => P k (m + 1) (Fin.cons i β) (t, z)) (fun z => P k m β (t, z)) Ω) ∧
      ∀ k < K, ∀ φ : Z × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ interior J ×ˢ Ω →
        (∫ x, P k 0 (fun i => Fin.elim0 i) x * fderiv ℝ φ x (v, 0)
          ∂(μ.restrict J).prod (volume.restrict Ω)) =
          -∫ x, P (k + 1) 0 (fun i => Fin.elim0 i) x * φ x
            ∂(μ.restrict J).prod (volume.restrict Ω) := by
  let e : Fin 0 → Fin d := fun i => Fin.elim0 i
  have hmem : ∀ᵐ x ∂(μ.restrict J).prod (volume.restrict Ω), x ∈ J ×ˢ Ω := by
    apply (Measure.ae_prod_iff_ae_ae (hJ.measurableSet.prod hΩ.measurableSet)).mpr
    filter_upwards [ae_restrict_mem hJ.measurableSet] with t ht
    exact (ae_restrict_mem hΩ.measurableSet).mono fun z hz => ⟨ht, hz⟩
  have hbounded {B : Z × E → ℝ} (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (V ×ˢ W)) :
      MemLp B ∞ ((μ.restrict J).prod (volume.restrict Ω)) := by
    have h := (hB.continuousOn.mono (prod_mono hJV hΩW)).memLp_top_of_subset_isCompact
      (hJ.prod hΩc) (hJ.measurableSet.prod hΩ.measurableSet)
      (prod_mono Subset.rfl subset_closure) (μ := (μ.restrict J).prod (volume.restrict Ω))
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at h
  have hDA (i j) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => fderiv ℝ (fun z => A i j (x.1, z)) x.2 (EuclideanSpace.single j 1)) (V ×ˢ W) :=
    ((hA i j).fderiv_snd (G := fun t z => A i j (t, z)) hW (by simp)).clm_apply contDiffOn_const
  have hinv := hρ.inv hρne
  have hlog := hinv.mul ((hρ.fderiv_of_isOpen (hV.prod hW) (by simp)).clm_apply
    (contDiffOn_const (c := (v, (0 : E)))))
  have hAs (i j) : ∀ᵐ t ∂μ.restrict J, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A i j (t, z)) Ω := by
    filter_upwards [ae_restrict_mem hJ.measurableSet] with t ht
    exact (hA i j).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz => ⟨hJV ht, hΩW (subset_closure hz)⟩)
  have hregion : interior J ×ˢ Ω ⊆ V ×ˢ W :=
    prod_mono (interior_subset.trans hJV) (subset_closure.trans hΩW)
  obtain ⟨R, hR, hRt⟩ := exists_lp_weak_deriv_of_weighted_divergence hp isOpen_interior hΩ v
    (Lp.memLp (U 0 e)) (Lp.memLp (F 0 0 e))
    (fun i => U 1 (Fin.cons i e)) (fun i j => U 2 (Fin.cons j (Fin.cons i e)))
    (fun i j => hbounded (hA i j)) (fun i j => hbounded (hDA i j)) hAs
    (fun i j => hU 1 (Fin.cons i e) j) (hρ.mono hregion)
    (fun x hx => hρne x (hregion hx)) (hbounded hinv) (hbounded hlog) hweak
  apply exists_lp_mixed_weak_partial_trees_of_second_order_evolution hJ hV hJV hW hΩ hΩc hΩW hp v
    U F hU hF hFt
    (fun i j x => (ρ x)⁻¹ * A i j x)
    (fun i x => ∑ j, (ρ x)⁻¹ * fderiv ℝ (fun z => A i j (x.1, z)) x.2 (EuclideanSpace.single j 1))
    (fun x => (ρ x)⁻¹) (fun x => -((ρ x)⁻¹ * fderiv ℝ ρ x (v, 0)))
    (fun i j => hinv.mul (hA i j))
    (fun i => ContDiffOn.sum fun j _ => hinv.mul (hDA i j)) hinv hlog.neg
  intro φ hφ hφc hφs
  refine (hRt φ hφ hφc hφs).trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [hR] with x hx
  rw [hx]
  simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, mul_add, mul_assoc]
  ring

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/SecondOrderWeakRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MetricDivergenceRegularity.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem exists_local_second_weak_derivative_of_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U S : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, S p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
          Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
        (∀ i j, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv j
          (fun z => H i j (t, z)) (fun z => K i (t, z)) Ω₀) ∧
        (∀ᵐ t ∂μ₀, MemWkp 2 2 (fun z => U (t, z)) Ω₀) ∧
        MemLp (fun t => (iteratedWeakSobolevNorm 2 2 (fun z => U (t, z)) Ω₀).toReal) 2 μ₀ := by
  intro μ ν ρ A U S K hK hweak μ₀
  let q := g a
  let G : MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  obtain ⟨δ, η, _, _, hη, _, _, hηone, hηs⟩ :=
    exists_smooth_cutoff_with_neighborhood hΩ₀c hΩ hΩ₀Ω
  have hηc : HasCompactSupport η :=
    hΩc.of_isClosed_subset (isClosed_tsupport _) (hηs.trans subset_closure)
  have hηone' : ∀ z ∈ Ω₀, η z = 1 := fun z hz =>
    hηone z (Metric.self_subset_cthickening (closure Ω₀) (subset_closure hz))
  obtain ⟨v, hv⟩ := exists_lp_h1ComplDirichlet_chartPullback_mul_of_joint_weak_partials
    q α hΩ hΩc hΩs hη hηc hηs U K hK
  let W := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hW : IsOpen W := (toEuclidean (E := EuN)).isOpenMap _ isOpen_interior
  let σ := fun p : ℝ × EuStd => densityOnEuclid q α p.2
  let r := fun p => ρ p / σ p
  let C := fun p => (r p)⁻¹ * S p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * (σ p * U p)
  let Q := fun j p => ∑ i, (η p.2 / r p) * A i j p * K i p
  let B := fun p => η p.2 * C p -
    ∑ i, ∑ j, A i j p * K i p * fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
  obtain ⟨hQ, hB, ⟨ℓ, hℓ⟩, htensor⟩ := exists_lp_dual_of_cutoff_metric_divergence_equation
    (μ₀ := volume) hG q α hW Subset.rfl hΩ hΩc hΩs hreg hη hηs
    (Lp.memLp U) (Lp.memLp S) (fun i => Lp.memLp (K i)) hweak
  obtain ⟨w, hw, hd⟩ := exists_timeH1_of_cutoff_tensor_identity α hΩ hΩc hΩs hη hηs
    hab μ rfl U v ℓ Q B hv hℓ htensor
  have hflux := ae_cutoff_flux_eq_density_ratio q g α hΩ hΩc hΩs U
    (fun j p => K j p) (Lp.memLp U) (fun j => Lp.memLp (K j))
    (fun t => v t) hv hK hη
  obtain ⟨β, f, _, hpair, _, hsource⟩ := exists_lp_scalar_source_of_cutoff_flux q hG
    isCompact_Icc hreg α hΩ hΩc hΩs (μ := μ) le_rfl U K v ℓ hη hηs hK Q B hQ hB hℓ hflux
  obtain ⟨H, hH, _⟩ := exists_local_dirichlet_second_weak_derivative_of_timeH1_of_measure_eq_volume
    (G := G) hG hab.le hreg q α hΩ hΩc hΩs hac hdb rfl
    v f ℓ β w hw hd hpair hsource hΩ₀ hΩ₀Ω
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hmeasure : μ₀.prod (volume.restrict Ω₀) ≤ ν :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hK₀ (i) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
      (fun z => K i (t, z)) (fun z => U (t, z)) Ω₀ := by
    filter_upwards [ae_restrict_of_ae (s := Icc c d) (hK i)] with t ht
    exact ht.restrict hΩ₀ hsub
  have halign (i) : ∀ᵐ t ∂μ₀,
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) : EuStd → ℝ)
        =ᵐ[volume.restrict Ω₀] fun z => K i (t, z) := by
    apply ae_dirichletLocalWeakPartialLp_eq_of_chartPullback_mul_eq_one q α
      hΩ hΩc hΩs hΩ₀ hsub (fun t => v t) (fun t z => U (t, z)) i
      (fun t z => K i (t, z)) hηone' (ae_restrict_of_ae hv) ?_ (hK₀ i)
    exact (((Lp.memLp (K i)).mono_measure hmeasure).prodMk_left (by norm_num)).mono
      (fun _ ht => ht.locallyIntegrable (by norm_num))
  have hH₀ (i j) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv j
      (fun z => H i j (t, z)) (fun z => K i (t, z)) Ω₀ := by
    filter_upwards [hH i j, halign i] with t ht he
    exact hasWeakPartialDeriv_congr_ae hΩ₀ j he ht
  have hKreg (i) := ae_memWkp_one_and_memLp_wkpNorm_of_weak_partials
    hΩ₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num)
    ((Lp.memLp (K i)).mono_measure hmeasure) (fun j => Lp.memLp (H i j)) (hH₀ i)
  have hUreg := ae_memWkp_succ_and_memLp_wkpNorm_of_weak_partials
    hΩ₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num)
    ((Lp.memLp U).mono_measure hmeasure) (fun i => (hKreg i).1) (fun i => (hKreg i).2) hK₀
  exact ⟨H, hH₀, hUreg.1, hUreg.2⟩

theorem exists_local_weak_time_deriv_of_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U S : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, S p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      ∃ R : Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
        ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ₀.prod (volume.restrict Ω₀)) =
            -∫ p, R p * φ p ∂μ₀.prod (volume.restrict Ω₀) := by
  intro μ ν ρ A U S K hK hweak μ₀
  obtain ⟨H, hH, _, _⟩ := exists_local_second_weak_derivative_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb U S K hK hweak
  let ν₀ := μ₀.prod (volume.restrict Ω₀)
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hmeasure : ν₀ ≤ ν :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hKmem (i) : MemLp (K i) 2 ν₀ := (Lp.memLp (K i)).mono_measure hmeasure
  let V := fun i => (hKmem i).toLp (K i)
  have hV (i) : V i =ᵐ[ν₀] K i := (hKmem i).coeFn_toLp
  have hHV (i j) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv j
      (fun z => H i j (t, z)) (fun z => V i (t, z)) Ω₀ := by
    filter_upwards [hH i j, Measure.ae_ae_of_ae_prod (hV i)] with t ht he
    exact hasWeakPartialDeriv_congr_ae hΩ₀ j (Filter.EventuallyEq.symm he) ht
  let G : MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  let W := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hW : IsOpen W := (toEuclidean (E := EuN)).isOpenMap _ isOpen_interior
  have hΩW : closure Ω ⊆ W := hΩs
  have hbounded (C : ℝ × EuStd → ℝ) (hC : ContinuousOn C (D.regular ×ˢ W)) :
      MemLp C ∞ ν₀ := by
    have hm := (hC.mono (prod_mono hreg hΩW)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hm
    exact hm.mono_measure hmeasure
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ W) :=
    (densityOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α).mono
      (prod_mono Subset.rfl (image_mono interior_subset))
  have hρne (p : ℝ × EuStd) (hp : p ∈ D.regular ×ˢ W) : ρ p ≠ 0 :=
    ne_of_gt (densityOnEuclid_pos (g p.1) α ((image_mono interior_subset) hp.2))
  have hρinv := hbounded (fun p => (ρ p)⁻¹) (hρ.continuousOn.inv₀ hρne)
  have hDρsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ ρ p (1, 0))
      (D.regular ×ˢ W) :=
    (hρ.fderiv_of_isOpen (D.regular_isOpen.prod hW) (by simp)).clm_apply contDiffOn_const
  have hDρ := hbounded _ hDρsmooth.continuousOn
  have hA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ W) :=
    weightedInvGramOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α Subset.rfl i j
  have hAb (i j) := hbounded (A i j) (hA i j).continuousOn
  have hDAb (i j) : MemLp
      (fun p => fderiv ℝ (fun z => A i j (p.1, z)) p.2 (EuclideanSpace.single j 1)) ∞ ν₀ :=
    hbounded _ (((weightedInvGramOnEuclid_family_fderiv_contDiffOn
      (G := G) hG Subset.rfl α hW Subset.rfl i j).clm_apply contDiffOn_const).continuousOn)
  have hAs (i j) : ∀ᵐ t ∂μ₀, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A i j (t, z)) Ω₀ := by
    filter_upwards [ae_restrict_of_ae (s := Icc c d)
      (ae_restrict_mem (μ := volume) measurableSet_Icc)] with t ht
    exact (hA i j).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz => ⟨hreg ht, hΩW (subset_closure (hsub hz))⟩)
  have hregion : Ioo c d ×ˢ Ω₀ ⊆ D.regular ×ˢ W :=
    prod_mono (fun t ht => hreg ⟨(hac.trans ht.1).le, (ht.2.trans hdb).le⟩)
      (hsub.trans (subset_closure.trans hΩW))
  have hweak₀ (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν₀) =
        (∑ i, ∑ j, ∫ p, A i j p * V i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν₀) -
          ∫ p, S p * φ p ∂ν₀ := by
    have hbase := hweak φ hφ hφc
      (hφs.trans (prod_mono (fun t ht => ⟨hac.trans ht.1, ht.2.trans hdb⟩) hsub))
    have hφsupport : tsupport φ ⊆ Icc c d ×ˢ Ω₀ :=
      hφs.trans (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hres (v : ℝ × EuStd) (C : ℝ × EuStd → ℝ) :
        (∫ p, C p * fderiv ℝ φ p v ∂ν) = ∫ p, C p * fderiv ℝ φ p v ∂ν₀ := by
      apply integral_eq_integral_restrict_prod_of_support_subset hΩ₀.measurableSet hsub
      intro p hp
      rw [image_eq_zero_of_notMem_tsupport (f := fun p => fderiv ℝ φ p v)
        (fun hs => hp (hφsupport (tsupport_fderiv_apply_subset ℝ v hs))), mul_zero]
    have hresφ : (∫ p, S p * φ p ∂ν) = ∫ p, S p * φ p ∂ν₀ := by
      apply integral_eq_integral_restrict_prod_of_support_subset hΩ₀.measurableSet hsub
      intro p hp
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (hφsupport hs)), mul_zero]
    simp_rw [hres, hresφ] at hbase
    refine hbase.trans ?_
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply integral_congr_ae
    filter_upwards [hV i] with p hp
    rw [hp]
  obtain ⟨R, _, hR⟩ := exists_lp_weak_deriv_of_weighted_divergence
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) isOpen_Ioo hΩ₀ (1 : ℝ)
    ((Lp.memLp U).mono_measure hmeasure) ((Lp.memLp S).mono_measure hmeasure)
    V H hAb hDAb hAs hHV (hρ.mono hregion) (fun p hp => hρne p (hregion hp))
    hρinv (hρinv.fun_mul (r := ∞) hDρ) hweak₀
  exact ⟨R, hR⟩

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MetricDivergenceRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MetricDivergenceGradient.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

theorem exists_local_weak_gradient_equation_of_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U S : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, S p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      ∀ DS : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
        (∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
          (fun z => DS k (t, z)) (fun z => S (t, z)) Ω) →
      ∃ R : Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
        ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
            Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
        ∃ C : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
          (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
            (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ₀.prod (volume.restrict Ω₀)) =
              -∫ p, R p * φ p ∂μ₀.prod (volume.restrict Ω₀)) ∧
          (∀ i j, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv j
            (fun z => H i j (t, z)) (fun z => K i (t, z)) Ω₀) ∧
          (∀ i j, H i j = H j i) ∧
          (∀ k, C k =ᵐ[μ₀.prod (volume.restrict Ω₀)] fun p => DS k p +
            (∑ i, ∑ j, (fderiv ℝ (A i j) p (0, EuclideanSpace.single k 1) * H i j p +
              fderiv ℝ (fun y => fderiv ℝ (A i j) y (0, EuclideanSpace.single k 1))
                p (0, EuclideanSpace.single j 1) * K i p)) -
            (fderiv ℝ ρ p (0, EuclideanSpace.single k 1) * R p +
              fderiv ℝ (fun y => fderiv ℝ ρ y (0, EuclideanSpace.single k 1)) p (1, 0) * U p)) ∧
          ∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
            (∫ p, ρ p * K k p * fderiv ℝ φ p (1, 0) ∂μ₀.prod (volume.restrict Ω₀)) =
              (∑ i, ∑ j, ∫ p, A i j p * H k i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
                ∂μ₀.prod (volume.restrict Ω₀)) -
                ∫ p, C k p * φ p ∂μ₀.prod (volume.restrict Ω₀) := by
  intro μ ν ρ A U S K hK hweak μ₀ DS hDS
  obtain ⟨H, hH, _, _⟩ := exists_local_second_weak_derivative_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb U S K hK hweak
  obtain ⟨R, hR⟩ := exists_local_weak_time_deriv_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb U S K hK hweak
  let ν₀ := μ₀.prod (volume.restrict Ω₀)
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hmeasure : ν₀ ≤ ν :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hUm : MemLp U 2 ν₀ := (Lp.memLp U).mono_measure hmeasure
  have hKm (i) : MemLp (K i) 2 ν₀ := (Lp.memLp (K i)).mono_measure hmeasure
  have hDSm (i) : MemLp (DS i) 2 ν₀ := (Lp.memLp (DS i)).mono_measure hmeasure
  have hfirst (i) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
      (fun z => K i (t, z)) (fun z => U (t, z)) Ω₀ := by
    filter_upwards [ae_restrict_of_ae (s := Icc c d) (hK i)] with t ht
    exact ht.restrict hΩ₀ hsub
  have hforcing (i) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
      (fun z => DS i (t, z)) (fun z => S (t, z)) Ω₀ := by
    filter_upwards [ae_restrict_of_ae (s := Icc c d) (hDS i)] with t ht
    exact ht.restrict hΩ₀ hsub
  have hHsym (i j) : H i j = H j i := by
    apply Lp.ext
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable (H i j)).measurable
        (Lp.stronglyMeasurable (H j i)).measurable)).mpr
    filter_upwards [hfirst i, hfirst j, hH i j, hH j i,
      (Lp.memLp (H i j)).prodMk_left (by norm_num),
      (Lp.memLp (H j i)).prodMk_left (by norm_num)] with t hi hj hij hji hmij hmji
    exact Sobolev.ae_eq_of_weak_second_deriv_comm hΩ₀
      (ae_restrict_mem hΩ₀.measurableSet) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      hi hj hij hji (hmij.locallyIntegrable (by norm_num)) (hmji.locallyIntegrable (by norm_num))
  let G : MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  let W := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  let O := D.regular ×ˢ W
  let V := Ioo c d ×ˢ Ω₀
  have hW : IsOpen W := (toEuclidean (E := EuN)).isOpenMap _ isOpen_interior
  have hO : IsOpen O := D.regular_isOpen.prod hW
  have hV : IsOpen V := isOpen_Ioo.prod hΩ₀
  have hΩW : closure Ω ⊆ W := hΩs
  have hVO : V ⊆ O :=
    prod_mono (fun t ht => hreg ⟨(hac.trans ht.1).le, (ht.2.trans hdb).le⟩)
      (hsub.trans (subset_closure.trans hΩW))
  have hbounded {C : ℝ × EuStd → ℝ} (hC : ContDiffOn ℝ (⊤ : ℕ∞) C O) :
      MemLp C ∞ ν₀ := by
    have hm := (hC.continuousOn.mono (prod_mono hreg hΩW)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hm
    exact hm.mono_measure hmeasure
  have hdiff {C : ℝ × EuStd → ℝ} (hC : ContDiffOn ℝ (⊤ : ℕ∞) C O) (v : ℝ × EuStd) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ C p v) O :=
    (hC.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ O :=
    (densityOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α).mono
      (prod_mono Subset.rfl (image_mono interior_subset))
  have hA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) O :=
    weightedInvGramOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α Subset.rfl i j
  have hspace (i) (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ V) :
      (∫ p, U p * fderiv ℝ φ p (0, EuclideanSpace.single i 1) ∂ν₀) =
        -∫ p, K i p * φ p ∂ν₀ :=
    integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv (hUm.locallyIntegrable (by norm_num))
      ((hKm i).locallyIntegrable (by norm_num)) i (hfirst i) φ hφ hφc
      (hφs.trans (prod_mono (subset_univ _) Subset.rfl))
  have hflux (i j) (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ V) :
      (∫ p, K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν₀) =
        -∫ p, H i j p * φ p ∂ν₀ :=
    integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv ((hKm i).locallyIntegrable (by norm_num))
      ((Lp.memLp (H i j)).locallyIntegrable (by norm_num)) j (hH i j) φ hφ hφc
      (hφs.trans (prod_mono (subset_univ _) Subset.rfl))
  have hsource (i) (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ V) :
      (∫ p, S p * fderiv ℝ φ p (0, EuclideanSpace.single i 1) ∂ν₀) =
        -∫ p, DS i p * φ p ∂ν₀ :=
    integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      (((Lp.memLp S).mono_measure hmeasure).locallyIntegrable (by norm_num))
      ((hDSm i).locallyIntegrable (by norm_num)) i (hforcing i) φ hφ hφc
      (hφs.trans (prod_mono (subset_univ _) Subset.rfl))
  have hbase (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ V) :
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν₀) =
        (∑ ij : Fin (Module.finrank ℝ EuN) × Fin (Module.finrank ℝ EuN),
          ∫ p, A ij.1 ij.2 p * K ij.1 p * fderiv ℝ φ p (0, EuclideanSpace.single ij.2 1) ∂ν₀) -
          ∫ p, S p * φ p ∂ν₀ := by
    have hw := hweak φ hφ hφc
      (hφs.trans (prod_mono (fun t ht => ⟨hac.trans ht.1, ht.2.trans hdb⟩) hsub))
    have hφsupport : tsupport φ ⊆ Icc c d ×ˢ Ω₀ :=
      hφs.trans (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hres (v : ℝ × EuStd) (C : ℝ × EuStd → ℝ) :
        (∫ p, C p * fderiv ℝ φ p v ∂ν) = ∫ p, C p * fderiv ℝ φ p v ∂ν₀ := by
      apply integral_eq_integral_restrict_prod_of_support_subset hΩ₀.measurableSet hsub
      intro p hp
      rw [image_eq_zero_of_notMem_tsupport (f := fun p => fderiv ℝ φ p v)
        (fun hs => hp (hφsupport (tsupport_fderiv_apply_subset ℝ v hs))), mul_zero]
    have hresφ : (∫ p, S p * φ p ∂ν) = ∫ p, S p * φ p ∂ν₀ := by
      apply integral_eq_integral_restrict_prod_of_support_subset hΩ₀.measurableSet hsub
      intro p hp
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (hφsupport hs)), mul_zero]
    simp_rw [hres, hresφ] at hw
    simpa only [Fintype.sum_prod_type] using hw
  have hex (k : Fin (Module.finrank ℝ EuN)) :=
    Sobolev.exists_lp_weak_deriv_weighted_divergence
      (μ := ν₀) (p := 2) (Finset.univ : Finset (Fin (Module.finrank ℝ EuN) × Fin (Module.finrank ℝ EuN)))
      hV (by norm_num) (0, EuclideanSpace.single k 1) (1, 0)
      (fun ij => (0, EuclideanSpace.single ij.2 1)) hUm ((hKm k).locallyIntegrable (by norm_num))
      (Lp.memLp R) (hDSm k) (fun ij _ => hKm ij.1)
      (fun ij _ => (Lp.memLp (H k ij.1)).locallyIntegrable (by norm_num))
      (fun ij _ => Lp.memLp (H ij.1 ij.2)) (hρ.mono hVO)
      (fun ij _ => (hA ij.1 ij.2).mono hVO)
      (fun ij _ => hbounded (hdiff (hA ij.1 ij.2) _))
      (fun ij _ => hbounded (hdiff (hdiff (hA ij.1 ij.2) _) _))
      (hbounded (hdiff hρ _)) (hbounded (hdiff (hdiff hρ _) _))
      (hspace k) hR
      (fun ij _ φ hφ hφc hφs => by rw [hHsym k ij.1]; exact hflux ij.1 k φ hφ hφc hφs)
      (fun ij _ => hflux ij.1 ij.2) (hsource k) hbase
  choose C hC hCweak using hex
  refine ⟨R, H, C, hR, hH, hHsym, ?_, ?_⟩
  · intro k
    simpa only [Fintype.sum_prod_type] using hC k
  · intro k φ hφ hφc hφs
    simpa only [Fintype.sum_prod_type] using hCweak k φ hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MetricDivergenceGradient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MetricDivergenceHigherRegularity.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private theorem exists_lp_weak_partial_tree_of_second_order_sum
    {d : ℕ} {μ : Measure ℝ} {J : Set ℝ} (hJ : IsCompact J)
    {W Ω : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩW : closure Ω ⊆ W) (N : ℕ)
    (F P Q : ∀ m : ℕ, (Fin m → Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ m ≤ N, ∀ β, MemLp (F m β) 2 ((μ.restrict J).prod (volume.restrict Ω)))
    (hP : ∀ m ≤ N + 2, ∀ β, MemLp (P m β) 2 ((μ.restrict J).prod (volume.restrict Ω)))
    (hQ : ∀ m ≤ N, ∀ β, MemLp (Q m β) 2 ((μ.restrict J).prod (volume.restrict Ω)))
    (hFw : ∀ m < N, ∀ β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω)
    (hPw : ∀ m < N + 2, ∀ β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => P (m + 1) (Fin.cons i β) (t, z)) (fun z => P m β (t, z)) Ω)
    (hQw : ∀ m < N, ∀ β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => Q (m + 1) (Fin.cons i β) (t, z)) (fun z => Q m β (t, z)) Ω)
    (B D : Fin d → Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (s r q : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hB : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (B i j) (J ×ˢ W))
    (hD : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (D i j) (J ×ˢ W))
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) s (J ×ˢ W))
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r (J ×ˢ W))
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) q (J ×ˢ W))
    (C : Lp ℝ 2 ((μ.restrict J).prod (volume.restrict Ω)))
    (hC : C =ᵐ[(μ.restrict J).prod (volume.restrict Ω)] fun p =>
      s p * F 0 (fun i => Fin.elim0 i) p +
        (∑ i, ∑ j, (B i j p * P 2 (Fin.cons j (Fin.cons i (fun l => Fin.elim0 l))) p +
          D i j p * P 1 (Fin.cons i (fun l => Fin.elim0 l)) p)) -
        (r p * Q 0 (fun i => Fin.elim0 i) p + q p * P 0 (fun i => Fin.elim0 i) p)) :
    ∃ CF : ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ 2 ((μ.restrict J).prod (volume.restrict Ω)),
      CF 0 (fun i => Fin.elim0 i) = C ∧
      ∀ m < N, ∀ β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
        (fun z => CF (m + 1) (Fin.cons i β) (t, z)) (fun z => CF m β (t, z)) Ω := by
  let e : Fin 0 → Fin d := fun i => Fin.elim0 i
  let Idx := Unit ⊕ (Bool ⊕ ((Fin d × Fin d) ⊕ (Fin d × Fin d)))
  let A : Idx → ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    Sum.elim (fun _ => s)
      (Sum.elim (fun b p => if b then -r p else -q p)
        (Sum.elim (fun ij => B ij.1 ij.2) (fun ij => D ij.1 ij.2)))
  let Y := fun (j : Idx) m (β : Fin m → Fin d) p =>
    Sum.elim (fun _ => F m β p)
      (Sum.elim (fun b => if b then Q m β p else P m β p)
        (Sum.elim (fun ij => P (m + 2) (Fin.snoc (Fin.snoc β ij.2) ij.1) p)
          (fun ij => P (m + 1) (Fin.snoc β ij.1) p))) j
  have hA (j : Idx) : ContDiffOn ℝ (⊤ : ℕ∞) (A j) (J ×ˢ W) := by
    rcases j with u | (b | (ij | ij))
    · exact hs
    · cases b
      · exact hq.neg
      · exact hr.neg
    · exact hB ij.1 ij.2
    · exact hD ij.1 ij.2
  have hY (j : Idx) (m) (hm : m ≤ N) (β) :
      MemLp (Y j m β) 2 ((μ.restrict J).prod (volume.restrict Ω)) := by
    rcases j with u | (b | (ij | ij))
    · exact hF m hm β
    · cases b
      · exact hP m (by omega) β
      · exact hQ m hm β
    · exact hP (m + 2) (by omega) (Fin.snoc (Fin.snoc β ij.2) ij.1)
    · exact hP (m + 1) (by omega) (Fin.snoc β ij.1)
  have hYw (j : Idx) (m) (hm : m < N) (β) (i) : ∀ᵐ t ∂μ.restrict J,
      DeGiorgi.HasWeakPartialDeriv i
        (fun z => Y j (m + 1) (Fin.cons i β) (t, z)) (fun z => Y j m β (t, z)) Ω := by
    rcases j with u | (b | (ij | ij))
    · exact hFw m hm β i
    · cases b
      · exact hPw m (by omega) β i
      · exact hQw m hm β i
    · simpa only [Y, Sum.elim_inr, Sum.elim_inl, Fin.cons_snoc_eq_snoc_cons] using
        hPw (m + 2) (by omega) (Fin.snoc (Fin.snoc β ij.2) ij.1) i
    · simpa only [Y, Sum.elim_inr, Fin.cons_snoc_eq_snoc_cons] using
        hPw (m + 1) (by omega) (Fin.snoc β ij.1) i
  have hsum : C =ᵐ[(μ.restrict J).prod (volume.restrict Ω)] fun p => ∑ j : Idx, A j p * Y j 0 e p := by
    filter_upwards [hC] with p hp
    have hsnoc (i : Fin d) : (Fin.snoc e i : Fin 1 → Fin d) = (Fin.cons i e : Fin 1 → Fin d) := by
      ext j; fin_cases j; rfl
    have hsnoc₂ (i j : Fin d) : (Fin.snoc (Fin.cons j e) i : Fin 2 → Fin d) =
        (Fin.cons j (Fin.cons i e) : Fin 2 → Fin d) := by ext l; fin_cases l <;> rfl
    rw [hp]
    simp only [Idx, A, Y, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
      Sum.elim_inr, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type,
      hsnoc, hsnoc₂]
    simp_rw [Finset.sum_add_distrib]
    ring
  exact exists_lp_weak_partial_tree_of_finite_sum_of_contDiffOn hJ hW hΩ hΩc hΩW
    (by norm_num) N C A hA Y hY hYw hsum

omit [T2Space M] [CompactSpace M] in
private theorem exists_weak_time_partial_tree_of_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (N : ℕ) :
    let μ := volume.restrict (Icc a b)
    let μ₀ := μ.restrict (Icc c d)
    let ν₀ := μ₀.prod (volume.restrict Ω₀)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : ℝ × EuStd → ℝ,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → ℝ × EuStd → ℝ,
      ∀ P : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
      (P 0 (fun i => Fin.elim0 i) =ᵐ[ν₀] U) →
      (∀ m ≤ N, ∀ β, MemLp (F m β) 2 ν₀) →
      (∀ m < N, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω₀) →
      (∀ m < N + 2, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
        (fun z => P (m + 1) (Fin.cons i β) (t, z)) (fun z => P m β (t, z)) Ω₀) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν₀) =
          (∑ i, ∑ j, ∫ p, A i j p * P 1 (Fin.cons i (fun l => Fin.elim0 l)) p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν₀) -
              ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀) →
      ∃ Q : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
        (∀ m < N, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => Q (m + 1) (Fin.cons i β) (t, z)) (fun z => Q m β (t, z)) Ω₀) ∧
        ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν₀) =
            -∫ p, Q 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀ := by
  intro μ μ₀ ν₀ ρ A U F P hU₀ hFm hF hPweak hweak₀
  let e : Fin 0 → Fin (Module.finrank ℝ EuN) := fun i => Fin.elim0 i
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hmeasure : ν₀ ≤ μ.prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hU₀m : MemLp U 2 ν₀ := (Lp.memLp (P 0 e)).ae_eq hU₀
  let W := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  let O := D.regular ×ˢ W
  have hW : IsOpen W := (toEuclidean (E := EuN)).isOpenMap _ isOpen_interior
  have hO : IsOpen O := D.regular_isOpen.prod hW
  let G : MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ O :=
    (densityOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α).mono
      (prod_mono Subset.rfl (image_mono interior_subset))
  have hA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) O :=
    weightedInvGramOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α Subset.rfl i j
  have hdiff {B : ℝ × EuStd → ℝ} (hB : ContDiffOn ℝ (⊤ : ℕ∞) B O) (v : ℝ × EuStd) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ B p v) O :=
    (hB.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  let V₀ := fun i => P 1 (Fin.cons i e)
  let H₀ := fun i j => P 2 (Fin.cons j (Fin.cons i e))
  have hH₀ (i j) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv j
      (fun z => H₀ i j (t, z)) (fun z => V₀ i (t, z)) Ω₀ :=
    hPweak 1 (by omega) (Fin.cons i e) j
  have hbounded {B : ℝ × EuStd → ℝ} (hB : ContDiffOn ℝ (⊤ : ℕ∞) B O) :
      MemLp B ∞ ν₀ := by
    have hm := (hB.continuousOn.mono (prod_mono hreg hΩs)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hm
    exact hm.mono_measure hmeasure
  have hρne (p : ℝ × EuStd) (hp : p ∈ O) : ρ p ≠ 0 :=
    ne_of_gt (densityOnEuclid_pos (g p.1) α ((image_mono interior_subset) hp.2))
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (ρ p)⁻¹) O := hρ.inv hρne
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)) O :=
    hinv.mul (hdiff hρ (1, 0))
  have hDA (i j) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p => fderiv ℝ (fun z => A i j (p.1, z)) p.2 (EuclideanSpace.single j 1)) O :=
    (weightedInvGramOnEuclid_family_fderiv_contDiffOn
      (G := G) hG Subset.rfl α hW Subset.rfl i j).clm_apply contDiffOn_const
  have hAs (i j) : ∀ᵐ t ∂μ₀, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A i j (t, z)) Ω₀ := by
    filter_upwards [ae_restrict_of_ae (s := Icc c d)
      (ae_restrict_mem (μ := volume) measurableSet_Icc)] with t ht
    exact (hA i j).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz => ⟨hreg ht, hΩs (subset_closure (hsub hz))⟩)
  have hregion : Ioo c d ×ˢ Ω₀ ⊆ O :=
    prod_mono (fun t ht => hreg ⟨(hac.trans ht.1).le, (ht.2.trans hdb).le⟩)
      (hsub.trans (subset_closure.trans hΩs))
  obtain ⟨R₀, hR₀, hR₀weak⟩ := exists_lp_weak_deriv_of_weighted_divergence
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) isOpen_Ioo hΩ₀ (1 : ℝ) hU₀m
    (hFm 0 (Nat.zero_le N) e) V₀ H₀
    (fun i j => hbounded (hA i j)) (fun i j => hbounded (hDA i j)) hAs hH₀
    (hρ.mono hregion) (fun p hp => hρne p (hregion hp)) (hbounded hinv) (hbounded hlog) hweak₀
  have hIc : Icc c d ⊆ D.regular := (Icc_subset_Icc hac.le hdb.le).trans hreg
  obtain ⟨Q, hQ, hQweak⟩ := exists_lp_weak_partial_tree_of_second_order_sum
    (μ := μ) isCompact_Icc hW hΩ₀ hΩ₀c (hΩ₀Ω.trans (subset_closure.trans hΩs)) N
    (fun m β p => F m β p) (fun m β p => P m β p) (fun m β p => P m β p)
    hFm
    (fun m _ β => Lp.memLp (P m β)) (fun m _ β => Lp.memLp (P m β))
    hF hPweak (fun m hm β i => hPweak m (by omega) β i)
    (fun i j p => (ρ p)⁻¹ * A i j p)
    (fun i j p => (ρ p)⁻¹ * fderiv ℝ (fun z => A i j (p.1, z)) p.2
      (EuclideanSpace.single j 1))
    (fun p => (ρ p)⁻¹) (fun _ => 0) (fun p => (ρ p)⁻¹ * fderiv ℝ ρ p (1, 0))
    (fun i j => (hinv.mul (hA i j)).mono (prod_mono hIc Subset.rfl))
    (fun i j => (hinv.mul (hDA i j)).mono (prod_mono hIc Subset.rfl))
    (hinv.mono (prod_mono hIc Subset.rfl)) contDiffOn_const
    (hlog.mono (prod_mono hIc Subset.rfl)) R₀ (by
      filter_upwards [hR₀, hU₀] with p hp hu
      change P 0 e p = U p at hu
      rw [hp, hu]
      dsimp only [V₀, H₀, e]
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc, zero_mul, zero_add]
      ring)
  refine ⟨Q, hQweak, ?_⟩
  intro φ hφ hφc hφs
  rw [hQ]
  exact hR₀weak φ hφ hφc hφs
theorem exists_local_weak_partial_trees_of_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) (N : ℕ) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ m < N, ∀ β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∃ P Q : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
        (P 0 (fun i => Fin.elim0 i) =ᵐ[ν₀] U) ∧
        (∀ m < N + 2, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => P (m + 1) (Fin.cons i β) (t, z)) (fun z => P m β (t, z)) Ω₀) ∧
        (∀ m < N, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => Q (m + 1) (Fin.cons i β) (t, z)) (fun z => Q m β (t, z)) Ω₀) ∧
        ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν₀) =
            -∫ p, Q 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀ := by
  induction N generalizing a b Ω Ω₀ c d with
  | zero =>
    intro μ ν ρ A U K F hK hF hweak μ₀ ν₀
    obtain ⟨H, hH, _, _⟩ := exists_local_second_weak_derivative_of_metric_divergence_equation
      hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb U (F 0 (fun i => Fin.elim0 i)) K hK hweak
    obtain ⟨R, hR⟩ := exists_local_weak_time_deriv_of_metric_divergence_equation
      hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb U (F 0 (fun i => Fin.elim0 i)) K hK hweak
    have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
    have hmeasure : ν₀ ≤ ν :=
      Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
    have hUm := (Lp.memLp U).mono_measure hmeasure
    have hKm (i) := (Lp.memLp (K i)).mono_measure hmeasure
    let U₀ := hUm.toLp U
    let K₀ := fun i => (hKm i).toLp (K i)
    have hU₀ : U₀ =ᵐ[ν₀] U := hUm.coeFn_toLp
    have hK₀ (i) : K₀ i =ᵐ[ν₀] K i := (hKm i).coeFn_toLp
    have hfirst (i) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K₀ i (t, z)) (fun z => U₀ (t, z)) Ω₀ := by
      filter_upwards [ae_restrict_of_ae (s := Icc c d) (hK i),
        Measure.ae_ae_of_ae_prod hU₀, Measure.ae_ae_of_ae_prod (hK₀ i)] with t ht hu hk
      exact (ht.restrict hΩ₀ hsub).congr_ae (Filter.EventuallyEq.symm hu) (Filter.EventuallyEq.symm hk)
    have hsecond (i j) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv j
        (fun z => H i j (t, z)) (fun z => K₀ i (t, z)) Ω₀ := by
      filter_upwards [hH i j, Measure.ae_ae_of_ae_prod (hK₀ i)] with t ht hk
      exact hasWeakPartialDeriv_congr_ae hΩ₀ j (Filter.EventuallyEq.symm hk) ht
    let P : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀
      | 0, _ => U₀
      | 1, β => K₀ (β 0)
      | 2, β => H (β 1) (β 0)
      | _ + 3, _ => 0
    refine ⟨P, fun _ _ => R, hU₀, ?_, ?_, hR⟩
    · intro m hm β i
      interval_cases m
      · simpa only [P, Fin.cons_zero] using hfirst i
      · simpa only [P, Fin.cons_zero, Fin.cons_one] using hsecond (β 0) i
    · intro m hm
      omega
  | succ N ih =>
    intro μ ν ρ A U K F hK hF hweak μ₀ ν₀
    have hΩ₀c : IsCompact (closure Ω₀) :=
      hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
    obtain ⟨Ω₁, hΩ₁, hΩ₀₁, hΩ₁Ω, hΩ₁c⟩ :=
      exists_open_between_and_isCompact_closure hΩ₀c hΩ hΩ₀Ω
    have hΩ₁s := hΩ₁Ω.trans (subset_closure.trans hΩs)
    let c₁ := (a + c) / 2
    let d₁ := (d + b) / 2
    have hac₁ : a < c₁ := by dsimp [c₁]; linarith
    have hc₁c : c₁ < c := by dsimp [c₁]; linarith
    have hdd₁ : d < d₁ := by dsimp [d₁]; linarith
    have hd₁b : d₁ < b := by dsimp [d₁]; linarith
    have hc₁d₁ : c₁ < d₁ := hc₁c.trans (hcd.trans hdd₁)
    have hI₁ : Icc c₁ d₁ ⊆ Icc a b := Icc_subset_Icc hac₁.le hd₁b.le
    let μ₁ := volume.restrict (Icc c₁ d₁)
    let ν₁ := μ₁.prod (volume.restrict Ω₁)
    have hμ₁ : μ.restrict (Icc c₁ d₁) = μ₁ := by
      change (volume.restrict (Icc a b)).restrict (Icc c₁ d₁) = volume.restrict (Icc c₁ d₁)
      rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hI₁]
    have hih := ih hab hreg hΩ hΩc hΩs hΩ₁ hΩ₁Ω hac₁ hd₁b hc₁d₁ U K F hK
      (fun m hm β i => hF m (by omega) β i) hweak
    dsimp only at hih
    rw [hμ₁] at hih
    obtain ⟨P₁, Q₁, hP₁, hP₁weak, hQ₁weak, hQ₁time⟩ := hih
    let e : Fin 0 → Fin (Module.finrank ℝ EuN) := fun i => Fin.elim0 i
    let DS := fun i => F 1 (Fin.cons i e)
    have hDS (i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => DS i (t, z)) (fun z => F 0 e (t, z)) Ω := hF 0 (by omega) e i
    have hgrad := exists_local_weak_gradient_equation_of_metric_divergence_equation
      hG hab hreg α hΩ hΩc hΩs hΩ₁ hΩ₁Ω hac₁ hd₁b U (F 0 e) K hK hweak DS hDS
    dsimp only at hgrad
    rw [hμ₁] at hgrad
    obtain ⟨R, H, C, hR, hH, hHsym, hC, hCweak⟩ := hgrad
    have hμ₁le : μ₁ ≤ μ := by rw [← hμ₁]; exact Measure.restrict_le_self
    have hsub₁ : Ω₁ ⊆ Ω := subset_closure.trans hΩ₁Ω
    have hν₁le : ν₁ ≤ ν := Measure.prod_mono hμ₁le (Measure.restrict_mono hsub₁ le_rfl)
    have hKalign (i) : P₁ 1 (Fin.cons i e) =ᵐ[ν₁] K i := by
      apply (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun (Lp.stronglyMeasurable (P₁ 1 (Fin.cons i e))).measurable
          (Lp.stronglyMeasurable (K i)).measurable)).mpr
      filter_upwards [hP₁weak 0 (by omega) e i, Measure.ae_ae_of_ae_prod hP₁,
        (hK i).filter_mono (ae_mono hμ₁le),
        (Lp.memLp (P₁ 1 (Fin.cons i e))).prodMk_left (by norm_num),
        ((Lp.memLp (K i)).mono_measure hν₁le).prodMk_left (by norm_num)] with t ht hu hk hm hkLp
      exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ₁
        (hasWeakPartialDeriv_congr_ae hΩ₁ i hu ht) (hk.restrict hΩ₁ hsub₁)
        (hm.locallyIntegrable (by norm_num)) (hkLp.locallyIntegrable (by norm_num))
    have hHalign (i j) : P₁ 2 (Fin.cons j (Fin.cons i e)) = H i j := by
      apply Lp.ext_curry
      filter_upwards [hP₁weak 1 (by omega) (Fin.cons i e) j,
        Measure.ae_ae_of_ae_prod (hKalign i), hH i j,
        (Lp.memLp (P₁ 2 (Fin.cons j (Fin.cons i e)))).prodMk_left (by norm_num),
        (Lp.memLp (H i j)).prodMk_left (by norm_num)] with t ht hk hh hm hhm
      exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ₁
        (hasWeakPartialDeriv_congr_ae hΩ₁ j hk ht) hh
        (hm.locallyIntegrable (by norm_num)) (hhm.locallyIntegrable (by norm_num))
    have hmem : ∀ᵐ p ∂ν₁, p ∈ Ioo c₁ d₁ ×ˢ Ω₁ := by
      have htime : μ₁ = volume.restrict (Ioo c₁ d₁) :=
        Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
      change ∀ᵐ p ∂μ₁.prod (volume.restrict Ω₁), p ∈ Ioo c₁ d₁ ×ˢ Ω₁
      rw [htime]
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod hΩ₁.measurableSet)).mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (ae_restrict_mem hΩ₁.measurableSet).mono fun z hz => ⟨ht, hz⟩
    have hQalign : Q₁ 0 e = R := Sobolev.lp_eq_of_weak_deriv_integral
      (isOpen_Ioo.prod hΩ₁) hmem (by norm_num) (1, 0) hQ₁time hR
    let W := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
    let O := D.regular ×ˢ W
    have hW : IsOpen W := (toEuclidean (E := EuN)).isOpenMap _ isOpen_interior
    have hO : IsOpen O := D.regular_isOpen.prod hW
    let G : MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
      { metric := g
        connection := fun t => leviCivitaConnectionOfMetric (g t)
        metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
    have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ O :=
      (densityOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α).mono
        (prod_mono Subset.rfl (image_mono interior_subset))
    have hA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) O :=
      weightedInvGramOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α Subset.rfl i j
    have hdiff {B : ℝ × EuStd → ℝ} (hB : ContDiffOn ℝ (⊤ : ℕ∞) B O) (v : ℝ × EuStd) :
        ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ B p v) O :=
      (hB.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
    have hFinner (m) (hm : m < N + 1) (β i) : ∀ᵐ t ∂μ₁, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω₁ := by
      filter_upwards [(hF m hm β i).filter_mono (ae_mono hμ₁le)] with t ht
      exact ht.restrict hΩ₁ hsub₁
    have hCf (k) : C k =ᵐ[ν₁] fun p => F 1 (Fin.cons k e) p +
        (∑ i, ∑ j, (fderiv ℝ (A i j) p (0, EuclideanSpace.single k 1) *
          P₁ 2 (Fin.cons j (Fin.cons i e)) p +
          fderiv ℝ (fun y => fderiv ℝ (A i j) y (0, EuclideanSpace.single k 1)) p
            (0, EuclideanSpace.single j 1) * P₁ 1 (Fin.cons i e) p)) -
        (fderiv ℝ ρ p (0, EuclideanSpace.single k 1) * Q₁ 0 e p +
          fderiv ℝ (fun y => fderiv ℝ ρ y (0, EuclideanSpace.single k 1)) p (1, 0) * P₁ 0 e p) := by
      filter_upwards [hC k, hP₁, ae_all_iff.mpr hKalign] with p hc hu hk
      change P₁ 0 e p = U p at hu
      rw [hc]
      simp only [← hHalign, ← hQalign, ← hk, ← hu]
      rfl
    have hCtree (k) := exists_lp_weak_partial_tree_of_second_order_sum
      (μ := volume) isCompact_Icc hW hΩ₁ hΩ₁c hΩ₁s N
      (fun m β p => F (m + 1) (Fin.snoc β k) p) (fun m β p => P₁ m β p) (fun m β p => Q₁ m β p)
      (fun m _ β => (Lp.memLp (F (m + 1) (Fin.snoc β k))).mono_measure hν₁le)
      (fun m _ β => Lp.memLp (P₁ m β)) (fun m _ β => Lp.memLp (Q₁ m β))
      (fun m hm β i => by
        simpa only [Fin.cons_snoc_eq_snoc_cons] using
          hFinner (m + 1) (by omega) (Fin.snoc β k) i) hP₁weak hQ₁weak
      (fun i j p => fderiv ℝ (A i j) p (0, EuclideanSpace.single k 1))
      (fun i j p => fderiv ℝ (fun y => fderiv ℝ (A i j) y (0, EuclideanSpace.single k 1))
        p (0, EuclideanSpace.single j 1))
      (fun _ => 1) (fun p => fderiv ℝ ρ p (0, EuclideanSpace.single k 1))
      (fun p => fderiv ℝ (fun y => fderiv ℝ ρ y (0, EuclideanSpace.single k 1)) p (1, 0))
      (fun i j => (hdiff (hA i j) _).mono (prod_mono (hI₁.trans hreg) Subset.rfl))
      (fun i j => (hdiff (hdiff (hA i j) _) _).mono (prod_mono (hI₁.trans hreg) Subset.rfl))
      contDiffOn_const ((hdiff hρ _).mono (prod_mono (hI₁.trans hreg) Subset.rfl))
      ((hdiff (hdiff hρ _) _).mono (prod_mono (hI₁.trans hreg) Subset.rfl)) (C k) (by
        have he : (Fin.snoc e k : Fin 1 → Fin (Module.finrank ℝ EuN)) =
            (Fin.cons k e : Fin 1 → Fin (Module.finrank ℝ EuN)) := by
          ext j; fin_cases j; rfl
        simp only [e] at he
        simpa only [one_mul, he] using hCf k)
    choose CF hCF hCFweak using hCtree
    have hHK (k i) : ∀ᵐ t ∂μ₁, DeGiorgi.HasWeakPartialDeriv i
        (fun z => H k i (t, z)) (fun z => P₁ 1 (Fin.cons k e) (t, z)) Ω₁ := by
      filter_upwards [hH k i, Measure.ae_ae_of_ae_prod (hKalign k)] with t ht hk
      exact hasWeakPartialDeriv_congr_ae hΩ₁ i (Filter.EventuallyEq.symm hk) ht
    have hbaseP (k) (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c₁ d₁ ×ˢ Ω₁) :
        (∫ p, ρ p * P₁ 1 (Fin.cons k e) p * fderiv ℝ φ p (1, 0) ∂ν₁) =
          (∑ i, ∑ j, ∫ p, A i j p * H k i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν₁) -
            ∫ p, CF k 0 e p * φ p ∂ν₁ := by
      rw [hCF k]
      refine (integral_congr_ae ?_).trans (hCweak k φ hφ hφc hφs)
      filter_upwards [hKalign k] with p hp
      rw [hp]
    have hμ₀ : μ₀ = volume.restrict (Icc c d) := by
      change (volume.restrict (Icc a b)).restrict (Icc c d) = volume.restrict (Icc c d)
      rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc hac.le hdb.le)]
    have hμ₁₀ : μ₁.restrict (Icc c d) = μ₀ := by
      rw [hμ₀]
      change (volume.restrict (Icc c₁ d₁)).restrict (Icc c d) = volume.restrict (Icc c d)
      rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc hc₁c.le hdd₁.le)]
    have hchild (k) := ih hc₁d₁ (hI₁.trans hreg) hΩ₁ hΩ₁c hΩ₁s hΩ₀ hΩ₀₁
      hc₁c hdd₁ hcd (P₁ 1 (Fin.cons k e)) (H k) (CF k) (hHK k) (hCFweak k) (hbaseP k)
    dsimp only at hchild
    rw [hμ₁₀] at hchild
    choose PC QC hPC hPCweak hQCweak hQCtime using hchild
    have hμ₀le : μ₀ ≤ μ₁ := by rw [← hμ₁₀]; exact Measure.restrict_le_self
    have hsub₀₁ : Ω₀ ⊆ Ω₁ := subset_closure.trans hΩ₀₁
    have hν₀le : ν₀ ≤ ν₁ := Measure.prod_mono hμ₀le (Measure.restrict_mono hsub₀₁ le_rfl)
    have hU₀m := (Lp.memLp U).mono_measure (hν₀le.trans hν₁le)
    let U₀ := hU₀m.toLp U
    have hU₀ : U₀ =ᵐ[ν₀] U := hU₀m.coeFn_toLp
    have hPCfirst (i) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
        (fun z => PC i 0 e (t, z)) (fun z => U₀ (t, z)) Ω₀ := by
      have hi : PC i 0 e =ᵐ[ν₀] K i :=
        (hPC i).trans ((hKalign i).filter_mono (ae_mono hν₀le))
      filter_upwards [ae_restrict_of_ae (s := Icc c d) (hK i),
        Measure.ae_ae_of_ae_prod hU₀, Measure.ae_ae_of_ae_prod hi] with t ht hu hi
      exact (ht.restrict hΩ₀ (hsub₀₁.trans hsub₁)).congr_ae
        (Filter.EventuallyEq.symm hu) (Filter.EventuallyEq.symm hi)
    let P : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀ :=
      fun m => match m with
      | 0 => fun _ => U₀
      | m + 1 => fun β => PC (β (Fin.last m)) m (Fin.init β)
    have hPweak : ∀ m < N + 1 + 2, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
        (fun z => P (m + 1) (Fin.cons i β) (t, z)) (fun z => P m β (t, z)) Ω₀ := by
      intro m hm β i
      cases m with
      | zero =>
        have hβ : β = e := Subsingleton.elim _ _
        subst β
        have he : Fin.init (Fin.cons i e : Fin 1 → Fin (Module.finrank ℝ EuN)) = e :=
          Subsingleton.elim _ _
        simpa only [P, Fin.cons_zero, Fin.last_zero, he] using hPCfirst i
      | succ m =>
        obtain ⟨γ, j, rfl⟩ : ∃ (γ : Fin m → Fin (Module.finrank ℝ EuN)) (j : Fin (Module.finrank ℝ EuN)), β = Fin.snoc γ j :=
          ⟨Fin.init β, β (Fin.last m), (Fin.snoc_init_self β).symm⟩
        simpa only [P, Fin.cons_snoc_eq_snoc_cons, Fin.snoc_last, Fin.init_snoc] using
          hPCweak j m (by omega) γ i
    let V₀ := fun i => P 1 (Fin.cons i e)
    have hV₀ (i) : V₀ i =ᵐ[ν₀] K i := by
      have he : Fin.init (Fin.cons i e : Fin 1 → Fin (Module.finrank ℝ EuN)) = e :=
        Subsingleton.elim _ _
      simpa only [V₀, P, Fin.cons_zero, Fin.last_zero, he] using
        (hPC i).trans ((hKalign i).filter_mono (ae_mono hν₀le))
    have hweak₀ (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν₀) =
          (∑ i, ∑ j, ∫ p, A i j p * V₀ i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν₀) -
            ∫ p, F 0 e p * φ p ∂ν₀ := by
      have hw := hweak φ hφ hφc
        (hφs.trans (prod_mono (fun t ht => ⟨hac.trans ht.1, ht.2.trans hdb⟩) (hsub₀₁.trans hsub₁)))
      have hφsupport : tsupport φ ⊆ Icc c d ×ˢ Ω₀ :=
        hφs.trans (prod_mono Ioo_subset_Icc_self Subset.rfl)
      have hres (v : ℝ × EuStd) (B : ℝ × EuStd → ℝ) :
          (∫ p, B p * fderiv ℝ φ p v ∂ν) = ∫ p, B p * fderiv ℝ φ p v ∂ν₀ := by
        apply integral_eq_integral_restrict_prod_of_support_subset hΩ₀.measurableSet (hsub₀₁.trans hsub₁)
        intro p hp
        rw [image_eq_zero_of_notMem_tsupport (f := fun p => fderiv ℝ φ p v)
          (fun hs => hp (hφsupport (tsupport_fderiv_apply_subset ℝ v hs))), mul_zero]
      have hresφ : (∫ p, F 0 e p * φ p ∂ν) = ∫ p, F 0 e p * φ p ∂ν₀ := by
        apply integral_eq_integral_restrict_prod_of_support_subset hΩ₀.measurableSet (hsub₀₁.trans hsub₁)
        intro p hp
        rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (hφsupport hs)), mul_zero]
      change (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, F 0 e p * φ p ∂ν at hw
      simp_rw [hres, hresφ] at hw
      refine hw.trans ?_
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply integral_congr_ae
      filter_upwards [hV₀ i] with p hp
      rw [hp]
    have hF₀ (m) (hm : m < N + 1) (β i) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω₀ := by
      filter_upwards [ae_restrict_of_ae (s := Icc c d) (hF m hm β i)] with t ht
      exact ht.restrict hΩ₀ (hsub₀₁.trans hsub₁)
    obtain ⟨Q, hQweak, hQtime⟩ := exists_weak_time_partial_tree_of_metric_divergence_equation
      hG hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb (N + 1) U (fun m β p => F m β p) P hU₀
      (fun m _ β => (Lp.memLp (F m β)).mono_measure (hν₀le.trans hν₁le)) hF₀ hPweak hweak₀
    exact ⟨P, Q, hU₀, hPweak, hQweak, hQtime⟩

theorem exists_local_weak_time_deriv_and_memWkp_of_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) (N : ℕ) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ m < N, ∀ β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∃ R : Lp ℝ 2 ν₀,
        (∀ᵐ t ∂μ₀, MemWkp (N + 2) 2 (fun z => U (t, z)) Ω₀) ∧
        MemLp (fun t => (iteratedWeakSobolevNorm (N + 2) 2
          (fun z => U (t, z)) Ω₀).toReal) 2 μ₀ ∧
        (∀ᵐ t ∂μ₀, MemWkp N 2 (fun z => R (t, z)) Ω₀) ∧
        MemLp (fun t => (iteratedWeakSobolevNorm N 2
          (fun z => R (t, z)) Ω₀).toReal) 2 μ₀ ∧
        ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, R p * φ p ∂ν₀ := by
  intro μ ν ρ A U K F hK hF hweak μ₀ ν₀
  obtain ⟨P, Q, hP, hPweak, hQweak, hQtime⟩ :=
    exists_local_weak_partial_trees_of_metric_divergence_equation
      hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd N U K F hK hF hweak
  obtain ⟨hmemP, hnormP⟩ := ae_memWkp_and_memLp_wkpNorm_of_finite_weak_partial_tree
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hΩ₀ (N + 2)
    (fun m β p => P m β p) (fun m _ β => Lp.memLp (P m β)) hPweak
  obtain ⟨hmemQ, hnormQ⟩ := ae_memWkp_and_memLp_wkpNorm_of_finite_weak_partial_tree
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hΩ₀ N
    (fun m β p => Q m β p) (fun m _ β => Lp.memLp (Q m β)) hQweak
  refine ⟨Q 0 (fun i => Fin.elim0 i), ?_, ?_, hmemQ, hnormQ, hQtime⟩
  · filter_upwards [hmemP, Measure.ae_ae_of_ae_prod hP] with t ht he
    exact (MemWkp_congr_ae (by norm_num) hΩ₀ he).mp ht
  · apply hnormP.ae_eq
    filter_upwards [Measure.ae_ae_of_ae_prod hP] with t he
    exact congrArg ENNReal.toReal (wkpNorm_congr_ae (by norm_num) hΩ₀ he)

theorem exists_local_weak_partial_trees_of_all_orders_of_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ m β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∃ P Q : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
        (P 0 (fun i => Fin.elim0 i) =ᵐ[ν₀] U) ∧
        (∀ m β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => P (m + 1) (Fin.cons i β) (t, z)) (fun z => P m β (t, z)) Ω₀) ∧
        (∀ m β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => Q (m + 1) (Fin.cons i β) (t, z)) (fun z => Q m β (t, z)) Ω₀) ∧
        ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν₀) =
            -∫ p, Q 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀ := by
  intro μ ν ρ A U K F hK hF hweak μ₀ ν₀
  have hfinite (N : ℕ) := exists_local_weak_partial_trees_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd N U K F hK
    (fun m _ β i => hF m β i) hweak
  choose P Q hP hPweak hQweak hQtime using hfinite
  let e : Fin 0 → Fin (Module.finrank ℝ EuN) := fun i => Fin.elim0 i
  let R := Q 0 0 e
  have hmem : ∀ᵐ p ∂ν₀, p ∈ Ioo c d ×ˢ Ω₀ := by
    have htime : μ₀ = volume.restrict (Ioo c d) := by
      change (volume.restrict (Icc a b)).restrict (Icc c d) = volume.restrict (Ioo c d)
      rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc hac.le hdb.le)]
      exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    change ∀ᵐ p ∂μ₀.prod (volume.restrict Ω₀), p ∈ Ioo c d ×ˢ Ω₀
    rw [htime]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod hΩ₀.measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (ae_restrict_mem hΩ₀.measurableSet).mono fun z hz => ⟨ht, hz⟩
  have hQroot (N : ℕ) : Q N 0 e = R := Sobolev.lp_eq_of_weak_deriv_integral
    (isOpen_Ioo.prod hΩ₀) hmem (by norm_num) (1, 0) (hQtime N) (hQtime 0)
  obtain ⟨P₀, hP₀, hP₀weak⟩ := exists_lp_weak_partial_tree_of_finite_orders
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ₀ (fun p => U p)
    (fun N => ⟨P N, hP N, fun m hm β i => hPweak N m (by omega) β i⟩)
  obtain ⟨Q₀, hQ₀, hQ₀weak⟩ := exists_lp_weak_partial_tree_of_finite_orders
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ₀ (fun p => R p)
    (fun N => ⟨Q N, by rw [hQroot N], hQweak N⟩)
  refine ⟨P₀, Q₀, hP₀, hP₀weak, hQ₀weak, ?_⟩
  intro φ hφ hφc hφs
  refine (hQtime 0 φ hφ hφc hφs).trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [hQ₀] with p hp
  rw [hp]

theorem exists_local_weak_time_deriv_and_forall_memWkp_of_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ m β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∃ R : Lp ℝ 2 ν₀,
        (∀ N : ℕ, (∀ᵐ t ∂μ₀, MemWkp N 2 (fun z => U (t, z)) Ω₀) ∧
          MemLp (fun t => (iteratedWeakSobolevNorm N 2
            (fun z => U (t, z)) Ω₀).toReal) 2 μ₀) ∧
        (∀ N : ℕ, (∀ᵐ t ∂μ₀, MemWkp N 2 (fun z => R (t, z)) Ω₀) ∧
          MemLp (fun t => (iteratedWeakSobolevNorm N 2
            (fun z => R (t, z)) Ω₀).toReal) 2 μ₀) ∧
        ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, R p * φ p ∂ν₀ := by
  intro μ ν ρ A U K F hK hF hweak μ₀ ν₀
  obtain ⟨P, Q, hP, hPweak, hQweak, hQtime⟩ :=
    exists_local_weak_partial_trees_of_all_orders_of_metric_divergence_equation
      hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K F hK hF hweak
  have hregP := ae_memWkp_and_memLp_wkpNorm_of_weak_partial_tree
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hΩ₀
    (fun m β p => P m β p) (fun m β => Lp.memLp (P m β)) hPweak
  have hregQ := ae_memWkp_and_memLp_wkpNorm_of_weak_partial_tree
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hΩ₀
    (fun m β p => Q m β p) (fun m β => Lp.memLp (Q m β)) hQweak
  refine ⟨Q 0 (fun i => Fin.elim0 i), ?_, hregQ, hQtime⟩
  intro N
  constructor
  · filter_upwards [(hregP N).1, Measure.ae_ae_of_ae_prod hP] with t ht he
    exact (MemWkp_congr_ae (by norm_num) hΩ₀ he).mp ht
  · apply (hregP N).2.ae_eq
    filter_upwards [Measure.ae_ae_of_ae_prod hP] with t he
    exact congrArg ENNReal.toReal (wkpNorm_congr_ae (by norm_num) hΩ₀ he)

theorem exists_local_weak_partial_trees_of_homogeneous_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν)) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∃ P Q : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
        (P 0 (fun i => Fin.elim0 i) =ᵐ[ν₀] U) ∧
        (∀ m β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => P (m + 1) (Fin.cons i β) (t, z)) (fun z => P m β (t, z)) Ω₀) ∧
        (∀ m β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => Q (m + 1) (Fin.cons i β) (t, z)) (fun z => Q m β (t, z)) Ω₀) ∧
        ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν₀) =
            -∫ p, Q 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀ := by
  intro μ ν ρ A U K hK hweak μ₀ ν₀
  let F : ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν := fun _ _ => 0
  have hzero : (0 : Lp ℝ 2 ν) =ᵐ[ν] (fun _ => 0) := Lp.coeFn_zero ℝ 2 ν
  have hF (m β i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => F (m + 1) (Fin.cons i β) (t, z)) (fun z => F m β (t, z)) Ω := by
    filter_upwards [Measure.ae_ae_of_ae_prod hzero] with t ht
    have hz : DeGiorgi.HasWeakPartialDeriv i (fun _ => 0) (fun _ => 0) Ω := by
      intro φ hφ hφc hφs
      simp
    exact hz.congr_ae (Filter.EventuallyEq.symm ht) (Filter.EventuallyEq.symm ht)
  apply exists_local_weak_partial_trees_of_all_orders_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K F hK hF
  intro φ hφ hφc hφs
  have hz : (∫ p, F 0 (fun i => Fin.elim0 i) p * φ p ∂ν) = 0 := by
    trans ∫ p, (0 : ℝ) ∂ν
    · apply integral_congr_ae
      filter_upwards [hzero] with p hp
      change (0 : Lp ℝ 2 ν) p * φ p = 0
      rw [hp, zero_mul]
    · exact integral_zero _ _
  rw [hz, sub_zero]
  exact hweak φ hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MetricDivergenceHigherRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MetricDivergenceMixedRegularity.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

theorem exists_local_mixed_weak_partial_trees_of_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ℕ → ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ k m β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F k (m + 1) (Fin.cons i β) (t, z)) (fun z => F k m β (t, z)) Ω) →
      (∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, F k 0 (fun i => Fin.elim0 i) p * fderiv ℝ φ p (1, 0) ∂ν) =
          -∫ p, F (k + 1) 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∀ L N : ℕ, ∃ P : ℕ → ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
        (P 0 0 (fun i => Fin.elim0 i) =ᵐ[ν₀] U) ∧
        (∀ k ≤ L, ∀ m < N, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => P k (m + 1) (Fin.cons i β) (t, z)) (fun z => P k m β (t, z)) Ω₀) ∧
        ∀ k < L, ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, P k 0 (fun i => Fin.elim0 i) p * fderiv ℝ φ p (1, 0) ∂ν₀) =
            -∫ p, P (k + 1) 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀ := by
  intro μ ν ρ A U K F hK hF hFt hweak μ₀ ν₀
  obtain ⟨P, Q, hP, hPw, _, _⟩ :=
    exists_local_weak_partial_trees_of_all_orders_of_metric_divergence_equation
      hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K (F 0) hK (hF 0) hweak
  let e : Fin 0 → Fin (Module.finrank ℝ EuN) := fun i => Fin.elim0 i
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hmeasure : ν₀ ≤ ν :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hKalign (i) : P 1 (Fin.cons i e) =ᵐ[ν₀] K i := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable (P 1 (Fin.cons i e))).measurable
        (Lp.stronglyMeasurable (K i)).measurable)).mpr
    filter_upwards [hPw 0 e i, Measure.ae_ae_of_ae_prod hP,
      ae_restrict_of_ae (s := Icc c d) (hK i),
      (Lp.memLp (P 1 (Fin.cons i e))).prodMk_left (by norm_num),
      ((Lp.memLp (K i)).mono_measure hmeasure).prodMk_left (by norm_num)] with t ht hu hk hm hkLp
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ₀
      (hasWeakPartialDeriv_congr_ae hΩ₀ i hu ht) (hk.restrict hΩ₀ hsub)
      (hm.locallyIntegrable (by norm_num)) (hkLp.locallyIntegrable (by norm_num))
  have hSm (k m β) := (Lp.memLp (F k m β)).mono_measure hmeasure
  let S := fun k m β => (hSm k m β).toLp (F k m β)
  have hS (k m β) : S k m β =ᵐ[ν₀] F k m β := (hSm k m β).coeFn_toLp
  have hSw (k m β i) : ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
      (fun z => S k (m + 1) (Fin.cons i β) (t, z)) (fun z => S k m β (t, z)) Ω₀ := by
    filter_upwards [ae_restrict_of_ae (s := Icc c d) (hF k m β i),
      Measure.ae_ae_of_ae_prod (hS k m β),
      Measure.ae_ae_of_ae_prod (hS k (m + 1) (Fin.cons i β))] with t ht hu hv
    exact (ht.restrict hΩ₀ hsub).congr_ae (Filter.EventuallyEq.symm hu) (Filter.EventuallyEq.symm hv)
  have hrestrict (φ : ℝ × EuStd → ℝ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀)
      (B : ℝ × EuStd → ℝ) : (∫ p, B p * φ p ∂ν) = ∫ p, B p * φ p ∂ν₀ := by
    apply integral_eq_integral_restrict_prod_of_support_subset hΩ₀.measurableSet hsub
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (f := φ)
      (fun hs => hp ((Set.prod_mono Ioo_subset_Icc_self Subset.rfl) (hφs hs))), mul_zero]
  have hrestrictD (φ : ℝ × EuStd → ℝ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀)
      (v : ℝ × EuStd) (B : ℝ × EuStd → ℝ) :
      (∫ p, B p * fderiv ℝ φ p v ∂ν) = ∫ p, B p * fderiv ℝ φ p v ∂ν₀ :=
    hrestrict _ ((tsupport_fderiv_apply_subset ℝ v).trans hφs) B
  have hregion : Ioo c d ×ˢ Ω₀ ⊆ Ioo a b ×ˢ Ω :=
    prod_mono (fun t ht => ⟨hac.trans ht.1, ht.2.trans hdb⟩) hsub
  have hSt (k) (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ interior (Icc c d) ×ˢ Ω₀) :
      (∫ p, S k 0 e p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, S (k + 1) 0 e p * φ p ∂ν₀ := by
    rw [interior_Icc] at hφs
    have h := hFt k φ hφ hφc (hφs.trans hregion)
    rw [hrestrictD φ hφs, hrestrict φ hφs] at h
    calc
      _ = ∫ p, F k 0 e p * fderiv ℝ φ p (1, 0) ∂ν₀ := by
        apply integral_congr_ae
        filter_upwards [hS k 0 e] with p hp
        rw [hp]
      _ = -∫ p, F (k + 1) 0 e p * φ p ∂ν₀ := h
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hS (k + 1) 0 e] with p hp
        rw [hp]
  have hweak₀ (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ interior (Icc c d) ×ˢ Ω₀) :
      (∫ p, ρ p * P 0 e p * fderiv ℝ φ p (1, 0) ∂ν₀) =
        (∑ i, ∑ j, ∫ p, A i j p * P 1 (Fin.cons i e) p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν₀) - ∫ p, S 0 0 e p * φ p ∂ν₀ := by
    rw [interior_Icc] at hφs
    have h := hweak φ hφ hφc (hφs.trans hregion)
    simp_rw [hrestrictD φ hφs, hrestrict φ hφs] at h
    have hleft : (∫ p, ρ p * P 0 e p * fderiv ℝ φ p (1, 0) ∂ν₀) =
        ∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν₀ := by
      apply integral_congr_ae
      filter_upwards [hP] with p hp
      rw [hp]
    rw [hleft, h]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply integral_congr_ae
      filter_upwards [hKalign i] with p hp
      rw [hp]
    · apply integral_congr_ae
      filter_upwards [hS 0 0 e] with p hp
      rw [hp]
  let W := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hW : IsOpen W := (toEuclidean (E := EuN)).isOpenMap _ isOpen_interior
  let G : MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ W) :=
    (densityOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α).mono
      (prod_mono Subset.rfl (image_mono interior_subset))
  have hρne (p : ℝ × EuStd) (hp : p ∈ D.regular ×ˢ W) : ρ p ≠ 0 :=
    ne_of_gt (densityOnEuclid_pos (g p.1) α ((image_mono interior_subset) hp.2))
  have hA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ W) :=
    weightedInvGramOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α Subset.rfl i j
  intro L N
  obtain ⟨T, hT, hTw, hTt⟩ := exists_lp_mixed_weak_partial_trees_of_weighted_divergence
    (μ := μ) isCompact_Icc D.regular_isOpen ((Icc_subset_Icc hac.le hdb.le).trans hreg)
    hW hΩ₀ (hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure))
    (hΩ₀Ω.trans (subset_closure.trans hΩs)) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (1 : ℝ)
    P S hPw hSw hSt ρ A hρ hρne hA hweak₀ L N
  refine ⟨T, ?_, hTw, ?_⟩
  · rw [hT]
    exact hP
  · simpa only [interior_Icc] using hTt

theorem exists_local_mixed_weak_partial_trees_of_homogeneous_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν)) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∀ L N : ℕ, ∃ P : ℕ → ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν₀,
        (P 0 0 (fun i => Fin.elim0 i) =ᵐ[ν₀] U) ∧
        (∀ k ≤ L, ∀ m < N, ∀ β i, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv i
          (fun z => P k (m + 1) (Fin.cons i β) (t, z)) (fun z => P k m β (t, z)) Ω₀) ∧
        ∀ k < L, ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, P k 0 (fun i => Fin.elim0 i) p * fderiv ℝ φ p (1, 0) ∂ν₀) =
            -∫ p, P (k + 1) 0 (fun i => Fin.elim0 i) p * φ p ∂ν₀ := by
  intro μ ν ρ A U K hK hweak μ₀ ν₀
  let F : ℕ → ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν := fun _ _ _ => 0
  have hzero : (0 : Lp ℝ 2 ν) =ᵐ[ν] (fun _ => 0) := Lp.coeFn_zero ℝ 2 ν
  have hF (k m β i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => F k (m + 1) (Fin.cons i β) (t, z)) (fun z => F k m β (t, z)) Ω := by
    filter_upwards [Measure.ae_ae_of_ae_prod hzero] with t ht
    have hz : DeGiorgi.HasWeakPartialDeriv i (fun _ => 0) (fun _ => 0) Ω := by
      intro φ hφ hφc hφs
      simp
    exact hz.congr_ae (Filter.EventuallyEq.symm ht) (Filter.EventuallyEq.symm ht)
  have hzeroIntegral (B : ℝ × EuStd → ℝ) : (∫ p, (0 : Lp ℝ 2 ν) p * B p ∂ν) = 0 := by
    trans ∫ p, (0 : ℝ) ∂ν
    · apply integral_congr_ae
      filter_upwards [hzero] with p hp
      rw [hp, zero_mul]
    · exact integral_zero _ _
  apply exists_local_mixed_weak_partial_trees_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K F hK hF
  · intro k φ hφ hφc hφs
    change (∫ p, (0 : Lp ℝ 2 ν) p * fderiv ℝ φ p (1, 0) ∂ν) =
      -∫ p, (0 : Lp ℝ 2 ν) p * φ p ∂ν
    rw [hzeroIntegral, hzeroIntegral, neg_zero]
  · intro φ hφ hφc hφs
    change (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
      (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
        ∫ p, (0 : Lp ℝ 2 ν) p * φ p ∂ν
    rw [hzeroIntegral, sub_zero]
    exact hweak φ hφ hφc hφs

theorem exists_local_contDiffOn_ae_eq_of_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∀ F : ℕ → ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ k m β i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => F k (m + 1) (Fin.cons i β) (t, z)) (fun z => F k m β (t, z)) Ω) →
      (∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, F k 0 (fun i => Fin.elim0 i) p * fderiv ℝ φ p (1, 0) ∂ν) =
          -∫ p, F (k + 1) 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
            ∫ p, F 0 0 (fun i => Fin.elim0 i) p * φ p ∂ν) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∃ u : ℝ × EuStd → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u (Ioo c d ×ˢ Ω₀) ∧
        U =ᵐ[ν₀] u := by
  intro μ ν ρ A U K F hK hF hFt hweak μ₀ ν₀
  have h := exists_local_mixed_weak_partial_trees_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K F hK hF hFt hweak
  dsimp only at h
  have hμ₀ : μ₀ = volume.restrict (Ioo c d) := by
    change (volume.restrict (Icc a b)).restrict (Icc c d) = volume.restrict (Ioo c d)
    rw [Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc hac.le hdb.le)]
    exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hcanon : (volume.restrict (Icc a b)).restrict (Icc c d) = volume.restrict (Ioo c d) := hμ₀
  rw [hcanon] at h
  obtain ⟨u, hu, hUu⟩ := exists_contDiffOn_ae_eq_of_mixed_weak_partial_trees isOpen_Ioo hΩ₀ U
    (fun N => h N N)
  refine ⟨u, hu, ?_⟩
  change U =ᵐ[μ₀.prod (volume.restrict Ω₀)] u
  rw [hμ₀]
  exact hUu

theorem exists_local_contDiffOn_ae_eq_of_homogeneous_metric_divergence_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    ∀ U : Lp ℝ 2 ν, ∀ K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun z => K i (t, z)) (fun z => U (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν)) →
      let μ₀ := μ.restrict (Icc c d)
      let ν₀ := μ₀.prod (volume.restrict Ω₀)
      ∃ u : ℝ × EuStd → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u (Ioo c d ×ˢ Ω₀) ∧
        U =ᵐ[ν₀] u := by
  intro μ ν ρ A U K hK hweak μ₀ ν₀
  let F : ℕ → ∀ m : ℕ, (Fin m → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν := fun _ _ _ => 0
  have hzero : (0 : Lp ℝ 2 ν) =ᵐ[ν] (fun _ => 0) := Lp.coeFn_zero ℝ 2 ν
  have hF (k m β i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => F k (m + 1) (Fin.cons i β) (t, z)) (fun z => F k m β (t, z)) Ω := by
    filter_upwards [Measure.ae_ae_of_ae_prod hzero] with t ht
    have hz : DeGiorgi.HasWeakPartialDeriv i (fun _ => 0) (fun _ => 0) Ω := by
      intro φ hφ hφc hφs
      simp
    exact hz.congr_ae (Filter.EventuallyEq.symm ht) (Filter.EventuallyEq.symm ht)
  have hzeroIntegral (B : ℝ × EuStd → ℝ) : (∫ p, (0 : Lp ℝ 2 ν) p * B p ∂ν) = 0 := by
    trans ∫ p, (0 : ℝ) ∂ν
    · apply integral_congr_ae
      filter_upwards [hzero] with p hp
      rw [hp, zero_mul]
    · exact integral_zero _ _
  apply exists_local_contDiffOn_ae_eq_of_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd U K F hK hF
  · intro k φ hφ hφc hφs
    change (∫ p, (0 : Lp ℝ 2 ν) p * fderiv ℝ φ p (1, 0) ∂ν) =
      -∫ p, (0 : Lp ℝ 2 ν) p * φ p ∂ν
    rw [hzeroIntegral, hzeroIntegral, neg_zero]
  · intro φ hφ hφc hφs
    change (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
      (∑ i, ∑ j, ∫ p, A i j p * K i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
        ∫ p, (0 : Lp ℝ 2 ν) p * φ p ∂ν
    rw [hzeroIntegral, sub_zero]
    exact hweak φ hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MetricDivergenceMixedRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MetricDivergenceClosedBall.lean ======
section


noncomputable section

open Set Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal Matrix

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

private theorem adjoint_apply_eq_mulVec
    {d m : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) :
    let C := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis L.toLinearMap
    (fun i => L.adjoint v i) = C.transpose *ᵥ (fun j => v j) := by
  intro C
  have hm := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.adjoint.toLinearMap v
  rw [← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hm
  rw [ContinuousLinearMap.adjoint_toLinearMap] at hm
  ext i
  have hi := congrFun hm i
  simpa only [C, ContinuousLinearMap.coe_coe, Matrix.mulVec, dotProduct,
      OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr] using hi.symm

private theorem ae_hasWeakGrad_comp_affineEquiv
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {d m : ℕ} (e : EuclideanSpace ℝ (Fin d) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin m))
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : T × EuclideanSpace ℝ (Fin m) → ℝ}
    {G : T × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hU : MemLp U p (μ.prod (volume.restrict Ω)))
    (hG : MemLp G p (μ.prod (volume.restrict Ω)))
    (hw : ∀ᵐ t ∂μ, DeGiorgi.HasWeakGrad (fun z => G (t, z)) (fun z => U (t, z)) Ω) :
    ∀ᵐ t ∂μ, DeGiorgi.HasWeakGrad
      (fun z => e.toContinuousAffineMap.contLinear.adjoint (G (t, e z)))
      (fun z => U (t, e z)) (e ⁻¹' Ω) := by
  have hUs : ∀ᵐ t ∂μ, MemLp (fun z => U (t, z)) p (volume.restrict Ω) := by
    by_cases hpt : p = ⊤
    · subst p
      exact hU.prodMk_left_top
    · exact hU.prodMk_left hpt
  have hGs : ∀ᵐ t ∂μ, MemLp (fun z => G (t, z)) p (volume.restrict Ω) := by
    by_cases hpt : p = ⊤
    · subst p
      exact hG.prodMk_left_top
    · exact hG.prodMk_left hpt
  filter_upwards [hUs, hGs, hw] with t htU htG htw
  exact htw.comp_affineEquiv e
    (locallyIntegrableOn_of_locallyIntegrable_restrict (htU.locallyIntegrable hp))
    (locallyIntegrableOn_of_locallyIntegrable_restrict (htG.locallyIntegrable hp))

private theorem memLp_comp_spatial_affineEquiv
    {d m : ℕ} (e : EuclideanSpace ℝ (Fin d) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin m))
    {B : Type*} [TopologicalSpace B] [ContinuousENorm B]
    {J : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin m))} {p : ℝ≥0∞}
    {U : ℝ × EuclideanSpace ℝ (Fin m) → B}
    (hU : MemLp U p ((volume.restrict J).prod (volume.restrict Ω))) :
    MemLp (fun q => U (q.1, e q.2)) p
      ((volume.restrict J).prod (volume.restrict (e ⁻¹' Ω))) := by
  rw [Measure.prod_restrict] at hU ⊢
  exact hU.comp_affineEquiv ((ContinuousAffineEquiv.refl ℝ ℝ).prodCongr e)

private theorem exists_affineEquiv_closedBall_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    ∃ e : E ≃ᴬ[ℝ] E, e 0 = x ∧ e '' Metric.closedBall 0 1 ⊆ Ω := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  let L : E ≃L[ℝ] E := Units.mk0 r hr.ne' • ContinuousLinearEquiv.refl ℝ E
  let e := L.toContinuousAffineEquiv.trans (ContinuousAffineEquiv.constVAdd ℝ E x)
  refine ⟨e, ?_, ?_⟩
  · change x + (r • (0 : E)) = x
    simp only [smul_zero, add_zero]
  · rintro y ⟨z, hz, rfl⟩
    apply hball
    change dist (x + r • z) x ≤ r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hz' : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    nlinarith

private theorem exists_local_contDiffOn_ae_eq_of_raw_metric_equation
    {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric (𝓡∂ n) M}
    (hG : MetricFamilySmoothOn D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuclideanSpace ℝ (Fin n)) ''
      interior (extChartAt (𝓡∂ n) α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × E => densityOnEuclid (g p.1) α p.2
    let A := fun p : ℝ × E => Matrix.of fun i j => weightedInvGramOnEuclid (g p.1) α i j p.2
    ∀ (U : ℝ × E → ℝ) (K : ℝ × E → E), MemLp U 2 ν → MemLp K 2 ν →
      (∀ᵐ t ∂μ, DeGiorgi.HasWeakGrad (fun z => K (t, z)) (fun z => U (t, z)) Ω) →
      (∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          ∑ j, ∫ p, ((A p).transpose *ᵥ (fun i => K p i)) j *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) →
      ∃ u : ℝ × E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u (Ioo c d ×ˢ Ω₀) ∧
        U =ᵐ[(volume.restrict (Ioo c d)).prod (volume.restrict Ω₀)] u := by
  intro E μ ν ρ A U K hU hK hKw hw
  let V := hU.toLp U
  have hKm (i) : MemLp (fun p => K p i) 2 ν := hK.eval_piLp i
  let P := fun i => (hKm i).toLp (fun p => K p i)
  have hV : V =ᵐ[ν] U := hU.coeFn_toLp
  have hP (i) : P i =ᵐ[ν] (fun p => K p i) := (hKm i).coeFn_toLp
  have hPw (i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => P i (t, z)) (fun z => V (t, z)) Ω := by
    filter_upwards [hKw, Measure.ae_ae_of_ae_prod hV,
      Measure.ae_ae_of_ae_prod (hP i)] with t ht hu hk
    exact (ht i).congr_ae (Filter.EventuallyEq.symm hu) (Filter.EventuallyEq.symm hk)
  let G : MetricConnectionFamilyOn (I := 𝓡∂ n) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  have hAc (i j) : ContinuousOn (fun p => A p i j) (Icc a b ×ˢ Ω) :=
    ((weightedInvGramOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α Subset.rfl i j).mono
      (prod_mono hreg (subset_closure.trans hΩs))).continuousOn
  have hAK (i j) : LocallyIntegrableOn (fun p => A p i j * K p i)
      (Icc a b ×ˢ Ω) (volume.prod volume) := by
    have hk := (hKm i).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [show ν = (volume.prod volume).restrict (Icc a b ×ˢ Ω) from Measure.prod_restrict _ _] at hk
    exact (locallyIntegrableOn_of_locallyIntegrable_restrict hk).continuousOn_mul
      (hAc i j) ((isClosed_Icc.preimage continuous_fst).isLocallyClosed.inter
        (hΩ.preimage continuous_snd).isLocallyClosed)
  have hw' (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
      (∫ p, ρ p * V p * fderiv ℝ φ p (1, 0) ∂ν) =
        ∑ i, ∑ j, ∫ p, A p i j * P i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν := by
    have hint (i j) : Integrable (fun p => A p i j * K p i *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1)) ν := by
      rw [show ν = (volume.prod volume).restrict (Icc a b ×ˢ Ω) from Measure.prod_restrict _ _]
      exact ((hAK i j).integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans
          (hφs.trans (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)))).mono_measure Measure.restrict_le_self
    calc
      _ = ∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hV] with p hp
        rw [hp]
      _ = _ := hw φ hφ hφc hφs
      _ = ∑ j, ∑ i, ∫ p, A p i j * K p i *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
        exact integral_finsetSum _ (fun i _ => hint i j)
      _ = ∑ i, ∑ j, ∫ p, A p i j * K p i *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply integral_congr_ae
        filter_upwards [hP i] with p hp
        rw [hp]
  obtain ⟨u, hu, hVu⟩ := exists_local_contDiffOn_ae_eq_of_homogeneous_metric_divergence_equation
    hG hab hreg α hΩ hΩc hΩs hΩ₀ hΩ₀Ω hac hdb hcd V P hPw hw'
  have hμ₀ : μ.restrict (Icc c d) = volume.restrict (Ioo c d) := by
    change (volume.restrict (Icc a b)).restrict (Icc c d) = volume.restrict (Ioo c d)
    rw [Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc hac.le hdb.le)]
    exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hmeasure : (μ.restrict (Icc c d)).prod (volume.restrict Ω₀) ≤ ν :=
    Measure.prod_mono Measure.restrict_le_self
      (Measure.restrict_mono (subset_closure.trans hΩ₀Ω) le_rfl)
  refine ⟨u, hu, ?_⟩
  rw [← hμ₀]
  exact (hV.filter_mono (ae_mono hmeasure)).symm.trans hVu

private theorem contDiffAt_of_affine_ae_eq
    {d : ℕ} (s : EuclideanSpace ℝ (Fin d) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin d))
    {J : Set ℝ} {Ω W : Set (EuclideanSpace ℝ (Fin d))} (hJ : IsOpen J) (hΩ : IsOpen Ω)
    {U u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContinuousOn U (J ×ˢ W)) (hs : s '' Ω ⊆ W)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (J ×ˢ Ω))
    (heq : (fun p => U (p.1, s p.2)) =ᵐ[(volume.restrict J).prod (volume.restrict Ω)] u)
    {t : ℝ} {z : EuclideanSpace ℝ (Fin d)} (ht : t ∈ J) (hz : z ∈ Ω) :
    ContDiffAt ℝ (⊤ : ℕ∞) U (t, s z) := by
  have hc : ContinuousOn (fun p => U (p.1, s p.2)) (J ×ˢ Ω) :=
    hU.comp (continuous_fst.prodMk (s.continuous.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, hs (mem_image_of_mem s hp.2)⟩)
  rw [Measure.prod_restrict] at heq
  have he := Measure.eqOn_open_of_ae_eq heq (hJ.prod hΩ) hc hu.continuousOn
  have hu' := hu.congr he
  have hsm : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1, s.symm p.2)) :=
    contDiff_fst.prodMk (s.symm.toContinuousAffineMap.contDiff.comp contDiff_snd)
  have hat : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => U (p.1, s p.2)) (t, z) :=
    hu'.contDiffAt ((hJ.prod hΩ).mem_nhds ⟨ht, hz⟩)
  have hat' : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => U (p.1, s p.2)) (t, s.symm (s z)) := by
    simpa only [s.symm_apply_apply] using hat
  simpa only [Function.comp_def, s.apply_symm_apply] using hat'.comp (t, s z) hsm.contDiffAt

section

variable {m : ℕ}
local notation "EuN" => EuclideanSpace ℝ (Fin (m + 1))
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))))
local instance : ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  closedCellChartedSpaceSucc m
local instance : IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) := closedCellIsManifold m

private theorem chartModelBasis_repr_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (x : E) (i : Fin (Module.finrank ℝ E)) :
    (chartModelBasis E).repr x i = toEuclidean x i := by
  rw [chartModelBasis, Module.Basis.map_repr]
  change (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis.repr (toEuclidean x) i = _
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

private def closedCellCoordinateEquiv
    (e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    EuStd ≃ᴬ[ℝ] EuStd := by
  let L : EuN ≃L[ℝ] EuStd := toEuclidean
  let t : EuN ≃ᴬ[ℝ] EuN := ContinuousAffineEquiv.constVAdd ℝ EuN
    (-EuclideanSpace.single (0 : Fin (m + 1)) 1)
  exact L.symm.toContinuousAffineEquiv.trans (t.trans (e.trans L.toContinuousAffineEquiv))

private theorem closedCell_coordinate_affine_matrix
    (e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    let L : EuN ≃L[ℝ] EuStd := toEuclidean
    let s := closedCellCoordinateEquiv e
    (∀ z : EuStd, s z = L (e (closedCellShiftSucc m (-1) (L.symm z)))) ∧
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (Module.finrank ℝ EuN)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ EuN)) ℝ).toBasis s.toAffineEquiv.linear.toLinearMap =
      LinearMap.toMatrix (chartModelBasis EuN) (chartModelBasis EuN) e.toAffineEquiv.linear.toLinearMap := by
  intro L s
  constructor
  · intro z
    change L (e (-EuclideanSpace.single (0 : Fin (m + 1)) 1 + L.symm z)) = _
    rw [closedCellShiftSucc_eq_add]
    simp only [EuclideanSpace.basisFun_apply, neg_one_smul, add_comm]
  · ext i j
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, chartModelBasis_repr_apply, chartModelBasis_apply,
      LinearEquiv.coe_coe]
    rfl

section

variable {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m + 1))) H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem weak_metric_divergence_comp_closedCell_chart
    (g : ℝ → SmoothRiemannianMetric I M) (α : M) (e : EuN ≃ᴬ[ℝ] EuN)
    (he : ∀ x : ClosedCell (m + 1), e x.val ∈ interior (extChartAt I α).target)
    {β : ClosedCell (m + 1)} (hβ : ‖β.val‖ < 1)
    {J : Set ℝ} {Ω : Set EuStd} :
    let L : EuN ≃L[ℝ] EuStd := toEuclidean
    let f := fun z => L (e (closedCellShiftSucc m (-1) (L.symm z)))
    let C := LinearMap.toMatrix (chartModelBasis EuN) (chartModelBasis EuN)
      e.toAffineEquiv.linear.toLinearMap
    let h : ℝ → SmoothRiemannianMetric (𝓡∂ (m + 1)) (ClosedCell (m + 1)) :=
      fun t : ℝ => (g t).pullback (I := 𝓡∂ (m + 1)) (J := I) (M := ClosedCell (m + 1)) (N := M)
      (fun x : ClosedCell (m + 1) => (extChartAt I α).symm (e x.val))
      (contMDiff_extChartAt_symm_comp_affine_closedCell α e he)
      (fun x => injective_mfderiv_extChartAt_symm_comp_affine_closedCell α e (he x))
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (g p.1) α p.2
    let A := fun p : ℝ × EuStd => Matrix.of fun i j => weightedInvGramOnEuclid (g p.1) α i j p.2
    let A' := fun p : ℝ × EuStd => Matrix.of fun i j => weightedInvGramOnEuclid (h p.1) β i j p.2
    (∀ z ∈ f ⁻¹' Ω, L.symm z ∈ (extChartAt (𝓡∂ (m + 1)) β).target) →
    ∀ (U R : ℝ × EuStd → ℝ) (K : ℝ × EuStd → Fin (Module.finrank ℝ EuN) → ℝ),
      (∀ j, LocallyIntegrableOn (fun p => ((A p).transpose *ᵥ K p) j) (J ×ˢ Ω)
        ((volume : Measure ℝ).prod (volume : Measure EuStd))) →
      (∀ φ : ℝ × EuStd → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ J ×ˢ Ω →
        (∫ p in J ×ˢ Ω, ρ p * U p * fderiv ℝ φ p (1, 0) ∂volume.prod volume) =
          (∑ j, ∫ p in J ×ˢ Ω, ((A p).transpose *ᵥ K p) j *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂volume.prod volume) -
          ∫ p in J ×ˢ Ω, R p * φ p ∂volume.prod volume) →
      let K' := fun p : ℝ × EuStd => C.transpose *ᵥ K (p.1, f p.2)
      ∀ φ : ℝ × EuStd → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ J ×ˢ (f ⁻¹' Ω) →
        (∫ p in J ×ˢ (f ⁻¹' Ω), densityOnEuclid (h p.1) β p.2 * U (p.1, f p.2) *
          fderiv ℝ φ p (1, 0) ∂volume.prod volume) =
          (∑ j, ∫ p in J ×ˢ (f ⁻¹' Ω), ((A' p).transpose *ᵥ K' p) j *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂volume.prod volume) -
          ∫ p in J ×ˢ (f ⁻¹' Ω), |e.toAffineEquiv.linear.toLinearMap.det| *
            R (p.1, f p.2) * φ p ∂volume.prod volume := by
  intro L f C h ρ A A' hΩ U R K hV hweak K' φ hφ hφc hφs
  let s := closedCellCoordinateEquiv e
  obtain ⟨hs, hC⟩ := closedCell_coordinate_affine_matrix e
  have hsfun : (s : EuStd → EuStd) = f := funext hs
  have hdet : s.toAffineEquiv.linear.toLinearMap.det = e.toAffineEquiv.linear.toLinearMap.det := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin (Module.finrank ℝ EuN)) ℝ).toBasis]
    rw [hC, LinearMap.det_toMatrix]
  have hw := weighted_divergence_comp_spatial_affineEquiv s (ρ := ρ) (U := U) (R := R)
    (K := K) (A := A) hV hweak φ hφ hφc (hsfun.symm ▸ hφs)
  dsimp only at hw
  rw [hC, hdet] at hw
  simp only [hsfun] at hw
  have hρ (p : ℝ × EuStd) (hp : p.2 ∈ f ⁻¹' Ω) :
      densityOnEuclid (h p.1) β p.2 =
        |e.toAffineEquiv.linear.toLinearMap.det| * ρ (p.1, f p.2) := by
    have hh := densityOnEuclid_closedCell_chart_pullback_eq_abs_det_mul
      (g p.1) α e he hβ (hΩ p.2 hp)
    simpa only [L, ContinuousLinearEquiv.apply_symm_apply] using hh
  have hA (p : ℝ × EuStd) (hp : p.2 ∈ f ⁻¹' Ω) :
      A' p = |e.toAffineEquiv.linear.toLinearMap.det| • (C⁻¹ * A (p.1, f p.2) * C⁻¹.transpose) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hh := weightedInvGramOnEuclid_closedCell_chart_pullback_eq_congruence
      (g p.1) α e he hβ (hΩ p.2 hp) i j
    simpa only [L, C, A, A', f, Matrix.of_apply, ContinuousLinearEquiv.apply_symm_apply] using hh
  have hz (p : ℝ × EuStd) (hp : p.2 ∉ f ⁻¹' Ω) (v : ℝ × EuStd) : fderiv ℝ φ p v = 0 := by
    apply image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x v)
    intro ht
    exact hp (hφs (tsupport_fderiv_apply_subset ℝ v ht)).2
  calc
    _ = ∫ p in J ×ˢ (f ⁻¹' Ω), (|e.toAffineEquiv.linear.toLinearMap.det| * ρ (p.1, f p.2)) *
        U (p.1, f p.2) * fderiv ℝ φ p (1, 0) ∂volume.prod volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        dsimp only
        by_cases hp : p.2 ∈ f ⁻¹' Ω
        · rw [hρ p hp]
        · rw [hz p hp, mul_zero, mul_zero]
    _ = _ := by
      rw [hw]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        dsimp only
        by_cases hp : p.2 ∈ f ⁻¹' Ω
        · rw [hA p hp]
        · rw [hz p hp, mul_zero, mul_zero]

end

private theorem exists_local_contDiffOn_ae_eq_on_closedCell
    {H M : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m + 1))) H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn D g)
    (α : M) (e : EuN ≃ᴬ[ℝ] EuN)
    (he : ∀ x : ClosedCell (m + 1), e x.val ∈ interior (extChartAt I α).target)
    {β : ClosedCell (m + 1)} (hβ : ‖β.val‖ < 1)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ (toEuclidean : EuN ≃L[ℝ] EuStd) '' interior (extChartAt (𝓡∂ (m + 1)) β).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c < d) :
    let s := closedCellCoordinateEquiv e
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict (s '' Ω))
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (g p.1) α p.2
    let A := fun p : ℝ × EuStd => Matrix.of fun i j => weightedInvGramOnEuclid (g p.1) α i j p.2
    ∀ (U : ℝ × EuStd → ℝ) (K : ℝ × EuStd → EuStd), MemLp U 2 ν → MemLp K 2 ν →
      (∀ᵐ t ∂μ, DeGiorgi.HasWeakGrad (fun z => K (t, z)) (fun z => U (t, z)) (s '' Ω)) →
      (∀ j, LocallyIntegrableOn (fun p => ((A p).transpose *ᵥ (fun i => K p i)) j)
        (Ioo a b ×ˢ (s '' Ω)) (volume.prod volume)) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ (s '' Ω) →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          ∑ j, ∫ p, ((A p).transpose *ᵥ (fun i => K p i)) j *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) →
      ∃ u : ℝ × EuStd → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u (Ioo c d ×ˢ Ω₀) ∧
        (fun p => U (p.1, s p.2)) =ᵐ[(volume.restrict (Ioo c d)).prod (volume.restrict Ω₀)] u := by
  intro s μ ν ρ A U K hU hK hKw hV hw
  have hcell : IsCompact {x : EuN | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : EuN) 1
  let : CompactSpace (ClosedCell (m + 1)) := isCompact_iff_compactSpace.mp hcell
  let h : ℝ → SmoothRiemannianMetric (𝓡∂ (m + 1)) (ClosedCell (m + 1)) :=
    fun t => (g t).pullback (I := 𝓡∂ (m + 1)) (J := I)
      (fun x : ClosedCell (m + 1) => (extChartAt I α).symm (e x.val))
      (contMDiff_extChartAt_symm_comp_affine_closedCell α e he)
      (fun x => injective_mfderiv_extChartAt_symm_comp_affine_closedCell α e (he x))
  have hh : MetricFamilySmoothOn D h := hG.of_pullback h
    (fun x : ClosedCell (m + 1) => (extChartAt I α).symm (e x.val))
    (contMDiff_extChartAt_symm_comp_affine_closedCell α e he) (fun _ _ _ _ => rfl)
  have hpre : s ⁻¹' (s '' Ω) = Ω := s.injective.preimage_image Ω
  let U' := fun p : ℝ × EuStd => U (p.1, s p.2)
  let K' := fun p : ℝ × EuStd => s.toContinuousAffineMap.contLinear.adjoint (K (p.1, s p.2))
  have hU' : MemLp U' 2 (μ.prod (volume.restrict Ω)) := by
    have hu := memLp_comp_spatial_affineEquiv s hU
    rwa [hpre] at hu
  have hK' : MemLp K' 2 (μ.prod (volume.restrict Ω)) := by
    have hk := (memLp_comp_spatial_affineEquiv s hK).continuousLinearMap_comp
      s.toContinuousAffineMap.contLinear.adjoint
    rwa [hpre] at hk
  have hKw' : ∀ᵐ t ∂μ, DeGiorgi.HasWeakGrad (fun z => K' (t, z)) (fun z => U' (t, z)) Ω := by
    have hk := ae_hasWeakGrad_comp_affineEquiv s (by norm_num : (1 : ℝ≥0∞) ≤ 2) hU hK hKw
    rwa [hpre] at hk
  let L : EuN ≃L[ℝ] EuStd := toEuclidean
  obtain ⟨hs, hC⟩ := closedCell_coordinate_affine_matrix e
  have hsfun : (fun z => L (e (closedCellShiftSucc m (-1) (L.symm z)))) = s := (funext hs).symm
  have hdomain : ∀ z ∈ s ⁻¹' (s '' Ω), L.symm z ∈ (extChartAt (𝓡∂ (m + 1)) β).target := by
    intro z hz
    rw [hpre] at hz
    obtain ⟨y, hy, rfl⟩ := hΩs (subset_closure hz)
    simpa only [L, ContinuousLinearEquiv.symm_apply_apply] using interior_subset hy
  have hμ : μ = volume.restrict (Ioo a b) := Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hν : ν = (volume.prod volume).restrict (Ioo a b ×ˢ (s '' Ω)) := by
    rw [show ν = μ.prod (volume.restrict (s '' Ω)) from rfl, hμ, Measure.prod_restrict]
  have hw₀ (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ (s '' Ω)) :
      (∫ p in Ioo a b ×ˢ (s '' Ω), ρ p * U p * fderiv ℝ φ p (1, 0) ∂volume.prod volume) =
        (∑ j, ∫ p in Ioo a b ×ˢ (s '' Ω), ((A p).transpose *ᵥ (fun i => K p i)) j *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂volume.prod volume) -
        ∫ p in Ioo a b ×ˢ (s '' Ω), (0 : ℝ) * φ p ∂volume.prod volume := by
    simpa only [zero_mul, integral_zero, sub_zero, hν] using hw φ hφ hφc hφs
  have htransport := weak_metric_divergence_comp_closedCell_chart g α e he hβ
    (J := Ioo a b) (Ω := s '' Ω)
  dsimp only at htransport
  rw [hsfun] at htransport
  have hweak := htransport hdomain U (fun _ => 0) (fun p i => K p i) hV hw₀
  have hw' (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
      (∫ p, densityOnEuclid (h p.1) β p.2 * U' p * fderiv ℝ φ p (1, 0)
        ∂μ.prod (volume.restrict Ω)) =
        ∑ j, ∫ p, ((Matrix.of fun i j => weightedInvGramOnEuclid (h p.1) β i j p.2).transpose *ᵥ
          (fun i => K' p i)) j * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂μ.prod (volume.restrict Ω) := by
    have hk (p : ℝ × EuStd) : (fun i => K' p i) =
        (LinearMap.toMatrix (DifferentialGeometry.Tensor.Coordinates.chartModelBasis EuN)
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis EuN)
          e.toAffineEquiv.linear.toLinearMap).transpose *ᵥ (fun i => K (p.1, s p.2) i) := by
      have hk := adjoint_apply_eq_mulVec s.toContinuousAffineMap.contLinear (K (p.1, s p.2))
      dsimp only at hk
      rw [show s.toContinuousAffineMap.contLinear.toLinearMap = s.toAffineEquiv.linear.toLinearMap from rfl,
        hC] at hk
      exact hk
    rw [hμ, Measure.prod_restrict]
    have htest := hweak φ hφ hφc (hpre.symm ▸ hφs)
    simp only [hpre, mul_zero, zero_mul, integral_zero, sub_zero, ← hs] at htest
    simp only [hk]
    exact htest
  exact exists_local_contDiffOn_ae_eq_of_raw_metric_equation hh hab hreg β hΩ hΩc hΩs
    hΩ₀ hΩ₀Ω hac hdb hcd U' K' hU' hK' hKw' hw'

private theorem contDiffOn_of_metric_equation_succ
    {H M : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m + 1))) H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn D g)
    {a b : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ (toEuclidean : EuN ≃L[ℝ] EuStd) '' interior (extChartAt I α).target) :
    let μ := volume.restrict (Ioo a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (g p.1) α p.2
    let A := fun p : ℝ × EuStd => Matrix.of fun i j => weightedInvGramOnEuclid (g p.1) α i j p.2
    ∀ (U : ℝ × EuStd → ℝ) (K : ℝ × EuStd → EuStd),
      ContinuousOn U (Ioo a b ×ˢ Ω) →
      (∀ B : Set (ℝ × EuStd), IsCompact B → B ⊆ Ioo a b ×ˢ Ω →
        MemLp K 2 ((volume.prod volume).restrict B)) →
      (∀ᵐ t ∂μ, DeGiorgi.HasWeakGrad (fun z => K (t, z)) (fun z => U (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          ∑ j, ∫ p, ((A p).transpose *ᵥ (fun i => K p i)) j *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) →
      ContDiffOn ℝ (⊤ : ℕ∞) U (Ioo a b ×ˢ Ω) := by
  intro μ ν ρ A U K hUc hK hKw hw p hp
  classical
  obtain ⟨a₁, haa₁, ha₁t⟩ := exists_between hp.1.1
  obtain ⟨b₁, htb₁, hb₁b⟩ := exists_between hp.1.2
  obtain ⟨c, ha₁c, hct⟩ := exists_between ha₁t
  obtain ⟨d, htd, hdb₁⟩ := exists_between htb₁
  have htime : Icc a₁ b₁ ⊆ Ioo a b := fun t ht => ⟨haa₁.trans_le ht.1, ht.2.trans_lt hb₁b⟩
  let L : EuN ≃L[ℝ] EuStd := toEuclidean
  have hx : L.symm p.2 ∈ interior (extChartAt I α).target := by
    obtain ⟨y, hy, heq⟩ := hΩs hp.2
    rw [← heq]
    simpa only [L, ContinuousLinearEquiv.symm_apply_apply] using hy
  obtain ⟨e, he0, heball⟩ := exists_affineEquiv_closedBall_subset isOpen_interior hx
  have he : ∀ x : ClosedCell (m + 1), e x.val ∈ interior (extChartAt I α).target := by
    intro x
    apply heball
    exact ⟨x.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property, rfl⟩
  let β : ClosedCell (m + 1) := closedCellCenter (m + 1)
  have hβ : ‖β.val‖ < 1 := by simp [β, closedCellCenter]
  let s := closedCellCoordinateEquiv e
  let z : EuStd := L (closedCellShiftSucc m 1 (0 : EuN))
  have hsz : s z = p.2 := by
    rw [(closedCell_coordinate_affine_matrix e).1 z]
    change L (e (closedCellShiftSucc m (-1) (L.symm (L (closedCellShiftSucc m 1 0))))) = _
    rw [L.symm_apply_apply, closedCellShiftSucc_neg_left_inv, he0, L.apply_symm_apply]
  let W := L '' interior (extChartAt (𝓡∂ (m + 1)) β).target
  have hW : IsOpen W := L.toHomeomorph.isOpenMap _ isOpen_interior
  have hzW : z ∈ W := by
    refine ⟨closedCellShiftSucc m 1 0, ?_, rfl⟩
    rw [extChartAt_closedCell_target hβ]
    have hopen : IsOpen {y : EuN | ‖closedCellShiftSucc m (-1) y‖ < 1} :=
      isOpen_lt (continuous_norm.comp (closedCellShiftSucc_contDiff (-1)).continuous) continuous_const
    rw [hopen.interior_eq]
    simp only [mem_ofPred_eq, closedCellShiftSucc_neg_left_inv, norm_zero, zero_lt_one]
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hW.inter (hΩ.preimage s.continuous)).mem_nhds ⟨hzW, by simpa only [mem_preimage, hsz] using hp.2⟩)
  let V := Metric.ball z r
  let V₀ := Metric.ball z (r / 2)
  have hVc : IsCompact (closure V) := (isCompact_closedBall z r).of_isClosed_subset isClosed_closure
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hVs : closure V ⊆ W := (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
    (fun x hx => (hball hx).1)
  have hVΩ : s '' V ⊆ Ω := by
    rintro y ⟨x, hx, rfl⟩
    exact (hball (Metric.ball_subset_closedBall hx)).2
  have hV₀V : closure V₀ ⊆ V :=
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith : r / 2 < r))
  have hVopen : IsOpen (s '' V) := s.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  let ν₁ := (volume.restrict (Icc a₁ b₁)).prod (volume.restrict (s '' V))
  let B := Icc a₁ b₁ ×ˢ (s '' closure V)
  have hBc : IsCompact B := isCompact_Icc.prod (hVc.image s.continuous)
  have hBsub : B ⊆ Ioo a b ×ˢ Ω := prod_mono htime (by
    rintro y ⟨x, hx, rfl⟩
    exact (hball ((closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall) hx)).2)
  have hν₁ : ν₁ ≤ (volume.prod volume).restrict B := by
    rw [show ν₁ = (volume.prod volume).restrict (Icc a₁ b₁ ×ˢ (s '' V)) from Measure.prod_restrict _ _]
    exact Measure.restrict_mono (Set.prod_mono Subset.rfl (image_mono subset_closure)) le_rfl
  let : IsFiniteMeasure ((volume.prod volume).restrict B) :=
    isFiniteMeasure_restrict.mpr hBc.measure_lt_top.ne
  have hUm : MemLp U 2 ν₁ :=
    (((hUc.mono hBsub).memLp_top_of_isCompact hBc hBc.measurableSet).mono_exponent le_top).mono_measure hν₁
  have hKm : MemLp K 2 ν₁ := (hK B hBc hBsub).mono_measure hν₁
  have hKw₁ : ∀ᵐ t ∂volume.restrict (Icc a₁ b₁),
      DeGiorgi.HasWeakGrad (fun z => K (t, z)) (fun z => U (t, z)) (s '' V) := by
    filter_upwards [hKw.filter_mono (ae_mono (Measure.restrict_mono htime le_rfl))] with t ht
    exact fun i => (ht i).restrict hVopen hVΩ
  let G : MetricConnectionFamilyOn (I := I) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  have hAc (i j) : ContinuousOn (fun p => A p i j) (Ioo a b ×ˢ Ω) :=
    ((weightedInvGramOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α Subset.rfl i j).mono
      (prod_mono hreg hΩs)).continuousOn
  have hAK (i j) : LocallyIntegrableOn (fun p => A p i j * K p i)
      (Ioo a b ×ˢ Ω) (volume.prod volume) := by
    apply (locallyIntegrableOn_iff (isOpen_Ioo.prod hΩ).isLocallyClosed).mpr
    intro C hC hCc
    let : IsFiniteMeasure ((volume.prod volume).restrict C) :=
      isFiniteMeasure_restrict.mpr hCc.measure_lt_top.ne
    exact IntegrableOn.continuousOn_mul ((hAc i j).mono hC)
      (((hK C hCc hC).eval_piLp i).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hCc
  have hflux (j) : LocallyIntegrableOn (fun p => ((A p).transpose *ᵥ (fun i => K p i)) j)
      (Ioo a₁ b₁ ×ˢ (s '' V)) (volume.prod volume) := by
    have hsum (F : Finset (Fin (Module.finrank ℝ EuN))) :
        LocallyIntegrableOn (fun p => ∑ i ∈ F, A p i j * K p i) (Ioo a b ×ˢ Ω) (volume.prod volume) := by
      apply (locallyIntegrableOn_iff (isOpen_Ioo.prod hΩ).isLocallyClosed).mpr
      intro B hB hBc
      exact integrable_finsetSum F (fun i _ => (hAK i j).integrableOn_compact_subset hB hBc)
    exact (hsum Finset.univ).mono_set
      (prod_mono (fun t ht => ⟨haa₁.trans ht.1, ht.2.trans hb₁b⟩) hVΩ)
  have hw₁ (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a₁ b₁ ×ˢ (s '' V)) :
      (∫ q, ρ q * U q * fderiv ℝ φ q (1, 0) ∂ν₁) =
        ∑ j, ∫ q, ((A q).transpose *ᵥ (fun i => K q i)) j *
          fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν₁ := by
    have hμ₁ : μ.restrict (Icc a₁ b₁) = volume.restrict (Icc a₁ b₁) := by
      rw [show μ = volume.restrict (Ioo a b) from rfl,
        Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr htime]
    have hint (B : ℝ × EuStd → ℝ) (v : ℝ × EuStd) :
        (∫ q, B q * fderiv ℝ φ q v ∂ν) = ∫ q, B q * fderiv ℝ φ q v ∂ν₁ := by
      have hh := integral_eq_integral_restrict_prod_of_support_subset (μ := μ) (ν := (volume : Measure EuStd))
        hVopen.measurableSet hVΩ (s := Icc a₁ b₁)
        (f := fun q => B q * fderiv ℝ φ q v) (fun q hq => by
          rw [image_eq_zero_of_notMem_tsupport (f := fun q => fderiv ℝ φ q v)
            (fun hs => hq ((Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
              (hφs (tsupport_fderiv_apply_subset ℝ v hs)))), mul_zero])
      rwa [hμ₁] at hh
    have hh := hw φ hφ hφc (hφs.trans
      (prod_mono (fun t ht => ⟨haa₁.trans ht.1, ht.2.trans hb₁b⟩) hVΩ))
    simpa only [hint] using hh
  obtain ⟨u, hu, heq⟩ := exists_local_contDiffOn_ae_eq_on_closedCell hG α e he hβ
    (ha₁t.trans htb₁) (htime.trans hreg) (Ω := V) Metric.isOpen_ball hVc hVs
    (Ω₀ := V₀) Metric.isOpen_ball hV₀V ha₁c hdb₁ (hct.trans htd)
    U K hUm hKm hKw₁ hflux hw₁
  have hat := contDiffAt_of_affine_ae_eq s isOpen_Ioo Metric.isOpen_ball
    (hUc.mono (prod_mono (fun t ht => ⟨haa₁.trans (ha₁c.trans ht.1), (ht.2.trans hdb₁).trans hb₁b⟩)
      Subset.rfl)) ((image_mono (subset_closure.trans hV₀V)).trans hVΩ) hu heq
      (t := p.1) (z := z) ⟨hct, htd⟩ (Metric.mem_ball_self (by linarith : 0 < r / 2))
  rw [hsz] at hat
  exact hat.contDiffWithinAt

end

section

variable {n : ℕ} [NeZero n]
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))

theorem contDiffOn_of_homogeneous_metric_divergence_equation
    {H M : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn D g)
    {a b : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ (toEuclidean : EuN ≃L[ℝ] EuStd) '' interior (extChartAt I α).target) :
    let μ := volume.restrict (Ioo a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (g p.1) α p.2
    let A := fun p : ℝ × EuStd => Matrix.of fun i j => weightedInvGramOnEuclid (g p.1) α i j p.2
    ∀ (U : ℝ × EuStd → ℝ) (K : ℝ × EuStd → EuStd),
      ContinuousOn U (Ioo a b ×ˢ Ω) →
      (∀ B : Set (ℝ × EuStd), IsCompact B → B ⊆ Ioo a b ×ˢ Ω →
        MemLp K 2 ((volume.prod volume).restrict B)) →
      (∀ᵐ t ∂μ, DeGiorgi.HasWeakGrad (fun z => K (t, z)) (fun z => U (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          ∑ j, ∫ p, ((A p).transpose *ᵥ (fun i => K p i)) j *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) →
      ContDiffOn ℝ (⊤ : ℕ∞) U (Ioo a b ×ˢ Ω) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact contDiffOn_of_metric_equation_succ hG hreg α hΩ hΩs


theorem metric_divergence_eq_of_homogeneous_weak_equation
    {H M : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn D g)
    {a b : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ (toEuclidean : EuN ≃L[ℝ] EuStd) '' interior (extChartAt I α).target) :
    let μ := volume.restrict (Ioo a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (g p.1) α p.2
    let A := fun p : ℝ × EuStd => Matrix.of fun i j => weightedInvGramOnEuclid (g p.1) α i j p.2
    ∀ (U : ℝ × EuStd → ℝ) (K : ℝ × EuStd → EuStd),
      ContinuousOn U (Ioo a b ×ˢ Ω) →
      (∀ B : Set (ℝ × EuStd), IsCompact B → B ⊆ Ioo a b ×ˢ Ω →
        MemLp K 2 ((volume.prod volume).restrict B)) →
      (∀ᵐ t ∂μ, DeGiorgi.HasWeakGrad (fun z => K (t, z)) (fun z => U (t, z)) Ω) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          ∑ j, ∫ p, ((A p).transpose *ᵥ (fun i => K p i)) j *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) →
      ∀ p ∈ Ioo a b ×ˢ Ω, fderiv ℝ (fun q => ρ q * U q) p (1, 0) =
        ∑ i, ∑ j, fderiv ℝ (fun q => A q i j * fderiv ℝ U q (0, EuclideanSpace.single i 1))
          p (0, EuclideanSpace.single j 1) := by
  intro μ ν ρ A U K hUc hK hKw hw
  have hu := contDiffOn_of_homogeneous_metric_divergence_equation hG hreg α hΩ hΩs U K hUc hK hKw hw
  have hKl (i) : LocallyIntegrableOn (fun p => K p i) (Ioo a b ×ˢ Ω) (volume.prod volume) := by
    apply (locallyIntegrableOn_iff (isOpen_Ioo.prod hΩ).isLocallyClosed).mpr
    intro B hB hBc
    let : IsFiniteMeasure ((volume.prod volume).restrict B) :=
      isFiniteMeasure_restrict.mpr hBc.measure_lt_top.ne
    exact ((hK B hBc hB).eval_piLp i).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let G : MetricConnectionFamilyOn (I := I) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  have hρ : ContDiffOn ℝ 1 ρ (Ioo a b ×ˢ Ω) :=
    ((densityOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α).mono
      (prod_mono hreg (hΩs.trans (image_mono interior_subset)))).of_le (by simp)
  have hA (i j) : ContDiffOn ℝ 1 (fun p => A p i j) (Ioo a b ×ˢ Ω) :=
    ((weightedInvGramOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α Subset.rfl i j).mono
      (prod_mono hreg hΩs)).of_le (by simp)
  have hweak (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ i, ∑ j, ∫ p, A p i j * K p i * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, (0 : ℝ) * φ p ∂ν := by
    simp only [zero_mul, integral_zero, sub_zero]
    rw [hw φ hφ hφc hφs, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    apply integral_finsetSum
    intro i _
    rw [show ν = (volume.prod volume).restrict (Ioo a b ×ˢ Ω) from Measure.prod_restrict _ _]
    have hAK := (hKl i).continuousOn_mul (hA i j).continuousOn (isOpen_Ioo.prod hΩ).isLocallyClosed
    exact (hAK.integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hφs)).mono_measure
          Measure.restrict_le_self
  have h := weighted_divergence_eq_of_contDiffOn_ae_eq_of_locallyIntegrableOn isOpen_Ioo hΩ
    hKl (fun i => hKw.mono (fun _ ht => ht i))
    (hu.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) Filter.EventuallyEq.rfl hρ hA
    (continuousOn_const : ContinuousOn (fun _ => (0 : ℝ)) (Ioo a b ×ˢ Ω)) hweak
  simpa only [add_zero] using h

theorem contDiffOn_and_metric_divergence_eq_of_locallyLipschitzOn
    {H M : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn D g)
    {a b : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd} (hΩ : IsOpen Ω)
    (hΩs : Ω ⊆ (toEuclidean : EuN ≃L[ℝ] EuStd) '' interior (extChartAt I α).target) :
    let μ := volume.restrict (Ioo a b)
    let ν := μ.prod (volume.restrict Ω)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (g p.1) α p.2
    let A := fun p : ℝ × EuStd => Matrix.of fun i j => weightedInvGramOnEuclid (g p.1) α i j p.2
    ∀ (U : ℝ × EuStd → ℝ),
      LocallyLipschitzOn (Ioo a b ×ˢ Ω) U →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
          ∑ j, ∫ p, ((A p).transpose *ᵥ
            (fun i => lineDeriv ℝ U p (0, EuclideanSpace.single i 1))) j *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) →
      ContDiffOn ℝ (⊤ : ℕ∞) U (Ioo a b ×ˢ Ω) ∧
        ∀ p ∈ Ioo a b ×ˢ Ω, fderiv ℝ (fun q => ρ q * U q) p (1, 0) =
          ∑ i, ∑ j, fderiv ℝ (fun q => A q i j * fderiv ℝ U q (0, EuclideanSpace.single i 1))
            p (0, EuclideanSpace.single j 1) := by
  intro μ ν ρ A U hU hw
  let K : ℝ × EuStd → EuStd := fun p =>
    WithLp.toLp 2 (fun i => lineDeriv ℝ U p (0, EuclideanSpace.single i 1))
  have hK (B : Set (ℝ × EuStd)) (hB : IsCompact B) (hBs : B ⊆ Ioo a b ×ˢ Ω) :
      MemLp K 2 ((volume.prod volume).restrict B) := by
    apply MemLp.of_eval_piLp
    intro i
    exact hU.memLp_lineDeriv_of_isCompact (isOpen_Ioo.prod hΩ) hB hBs hB.measure_lt_top.ne
      (0, EuclideanSpace.single i 1) 2
  have hKw : ∀ᵐ t ∂μ, DeGiorgi.HasWeakGrad (fun x => K (t, x)) (fun x => U (t, x)) Ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h := Sobolev.Euclidean.hasWeakGrad_prodMk_left_of_locallyLipschitzOn hU ht
    simpa only [K, lineDeriv, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using h
  exact ⟨contDiffOn_of_homogeneous_metric_divergence_equation hG hreg α hΩ hΩs U K
    hU.continuousOn hK hKw hw,
    metric_divergence_eq_of_homogeneous_weak_equation hG hreg α hΩ hΩs U K
      hU.continuousOn hK hKw hw⟩

end

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MetricDivergenceClosedBall.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MetricDivergenceChart.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.Analysis.Parabolic
open Tensor.Coordinates Integral.Measure Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private theorem weak_divergence_eq_comp_toEuclidean
    {J : Set ℝ} {Ω : Set E} {ρ U : ℝ × E → ℝ}
    {A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    (hweak : ∀ φ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ J ×ˢ Ω →
      (∫ z, ρ z * U z * fderiv ℝ φ z (1, 0) ∂volume.prod (modelHaar (E := E))) =
        ∑ i, ∑ j, ∫ z, A z i j * lineDeriv ℝ U z (0, chartModelBasis E j) *
          fderiv ℝ φ z (0, chartModelBasis E i) ∂volume.prod (modelHaar (E := E))) :
    let ep := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (toEuclidean (E := E))
    ∀ φ : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ J ×ˢ ((toEuclidean (E := E)) '' Ω) →
      (∫ z, ρ (ep.symm z) * U (ep.symm z) * fderiv ℝ φ z (1, 0) ∂volume.prod volume) =
        ∑ i, ∑ j, ∫ z, A (ep.symm z) i j * lineDeriv ℝ (U ∘ ep.symm) z (0, EuclideanSpace.single j 1) *
          fderiv ℝ φ z (0, EuclideanSpace.single i 1) ∂volume.prod volume := by
  intro ep φ hφ hφc hφs
  let e := toEuclidean (E := E)
  have he : MeasurePreserving e (modelHaar (E := E)) volume :=
    ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩
  have hp : MeasurePreserving ep (volume.prod (modelHaar (E := E))) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod he
  let ψ := φ ∘ ep
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp ep.contDiff
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph ep.toHomeomorph
  have hψs : tsupport ψ ⊆ J ×ˢ Ω := by
    intro z hz
    have h := hφs (tsupport_comp_subset_preimage φ ep.continuous hz)
    refine ⟨h.1, ?_⟩
    obtain ⟨y, hy, heq⟩ := h.2
    exact (e.injective heq) ▸ hy
  have hdir (z v : ℝ × E) : fderiv ℝ ψ z v = fderiv ℝ φ (ep z) (ep v) := by
    rw [ep.comp_right_fderiv]
    rfl
  have ht : ep (1, 0) = (1, 0) := by simp [ep]
  have hs (i : Fin (Module.finrank ℝ E)) : ep (0, chartModelBasis E i) = (0, EuclideanSpace.single i 1) := by
    simp only [ep, ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
      chartModelBasis_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hl (z : ℝ × E) (j : Fin (Module.finrank ℝ E)) :
      lineDeriv ℝ (U ∘ ep.symm) (ep z) (0, EuclideanSpace.single j 1) =
        lineDeriv ℝ U z (0, chartModelBasis E j) := by
    rw [← hs j]
    simp only [lineDeriv, Function.comp_apply, ← map_smul, ← map_add,
      ContinuousLinearEquiv.symm_apply_apply]
  have h := hweak ψ hψ hψc hψs
  calc
    _ = ∫ z, ρ z * U z * fderiv ℝ ψ z (1, 0) ∂volume.prod (modelHaar (E := E)) := by
      rw [← hp.integral_comp ep.toHomeomorph.measurableEmbedding]
      simp only [ContinuousLinearEquiv.symm_apply_apply, hdir, ht]
    _ = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← hp.integral_comp ep.toHomeomorph.measurableEmbedding]
      simp only [ContinuousLinearEquiv.symm_apply_apply, hl, hdir, hs]

section
variable {n : ℕ} [NeZero n]
  {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
open Geometry.Curvature Laplacian.MetricExtension
open scoped Matrix
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))
private local instance : MeasurableSpace EuN := borel EuN
private local instance : BorelSpace EuN := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem contDiffOn_of_chart_weak_equation
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn D g) {a b : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (α : M) {Ω₀ : Set EuN} (hΩ₀ : IsOpen Ω₀)
    (hΩ₀s : Ω₀ ⊆ interior (extChartAt I α).target) {U : ℝ × EuN → ℝ}
    (hU : LocallyLipschitzOn (Ioo a b ×ˢ Ω₀) U)
    (hweak : ∀ φ : ℝ × EuN → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
      (∫ z, chartDensityOnE (g z.1) α z.2 * U z * fderiv ℝ φ z (1, 0)
        ∂volume.prod (modelHaar (E := EuN))) =
        ∑ i, ∑ j, ∫ z, (chartInvGramOnE (g z.1) α i j z.2 * chartDensityOnE (g z.1) α z.2) *
          lineDeriv ℝ U z (0, chartModelBasis EuN j) * fderiv ℝ φ z (0, chartModelBasis EuN i)
            ∂volume.prod (modelHaar (E := EuN))) :
    ContDiffOn ℝ (⊤ : ℕ∞) U (Ioo a b ×ˢ Ω₀) := by
  let e := toEuclidean (E := EuN)
  let ep := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e
  let Ω := e '' Ω₀
  have hΩ : IsOpen Ω := e.toHomeomorph.isOpenMap _ hΩ₀
  have hΩs : Ω ⊆ e '' interior (extChartAt I α).target := image_mono hΩ₀s
  have hmaps : MapsTo ep.symm (Ioo a b ×ˢ Ω) (Ioo a b ×ˢ Ω₀) := by
    rintro ⟨t, y⟩ ⟨ht, z, hz, rfl⟩
    exact ⟨ht, by simpa only [ep, ContinuousLinearEquiv.prodCongr_symm,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.symm_apply_apply] using hz⟩
  have hUl : LocallyLipschitzOn (Ioo a b ×ˢ Ω) (U ∘ ep.symm) :=
    hU.comp ep.symm.lipschitzWith.locallyLipschitz.locallyLipschitzOn hmaps
  have hw := weak_divergence_eq_comp_toEuclidean hweak
  have hsm := (contDiffOn_and_metric_divergence_eq_of_locallyLipschitzOn hG hreg α hΩ hΩs
    (U ∘ ep.symm) hUl (fun φ hφ hφc hφs => ?_)).1
  · have hc : ContDiffOn ℝ (⊤ : ℕ∞) ((U ∘ ep.symm) ∘ ep)
        (Ioo a b ×ˢ Ω₀) :=
      hsm.comp ep.contDiff.contDiffOn (fun z hz => ⟨hz.1, mem_image_of_mem e hz.2⟩)
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hc
  · let ρ := fun p : ℝ × EuStd => densityOnEuclid (g p.1) α p.2
    let A := fun p : ℝ × EuStd => Matrix.of fun i j => weightedInvGramOnEuclid (g p.1) α i j p.2
    let V : ℝ × EuStd → ℝ := U ∘ ep.symm
    let ν : Measure (ℝ × EuStd) := (volume.restrict (Ioo a b)).prod (volume.restrict Ω)
    have htest (f : ℝ × EuStd → ℝ) (v : ℝ × EuStd) :
        (∫ z, f z * fderiv ℝ φ z v ∂ν) = ∫ z, f z * fderiv ℝ φ z v ∂volume.prod volume := by
      rw [show ν = (volume.prod volume).restrict (Ioo a b ×ˢ Ω) from Measure.prod_restrict _ _]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ φ z v)
        (fun h => hz (hφs (tsupport_fderiv_apply_subset ℝ v h))), mul_zero]
    have h := hw φ hφ hφc hφs
    have hAc (i j) : ContinuousOn (fun p => A p i j) (Ioo a b ×ˢ Ω) :=
      ((weightedInvGramOnEuclid_family_contDiffOn (G :=
        { metric := g, connection := fun t => Geometry.Connection.leviCivitaConnectionOfMetric (g t),
          metricCompatible := fun t => Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible (g t) })
        hG Subset.rfl α Subset.rfl i j).mono (prod_mono hreg hΩs)).continuousOn
    have hdl (i) : LocallyIntegrableOn (fun z => lineDeriv ℝ V z (0, EuclideanSpace.single i 1))
        (Ioo a b ×ˢ Ω) (volume.prod volume) := by
      apply (locallyIntegrableOn_iff (isOpen_Ioo.prod hΩ).isLocallyClosed).mpr
      intro K hKs hK
      exact memLp_one_iff_integrable.mp (hUl.memLp_lineDeriv_of_isCompact
        (isOpen_Ioo.prod hΩ) hK hKs hK.measure_ne_top (0, EuclideanSpace.single i 1) 1)
    have hint (i j) : Integrable (fun p => A p i j * lineDeriv ℝ V p (0, EuclideanSpace.single i 1) *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1)) ν := by
      exact (((hdl i).continuousOn_mul (hAc i j) (isOpen_Ioo.prod hΩ).isLocallyClosed).integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hφs)).mono_measure
        (by rw [show ν = (volume.prod volume).restrict (Ioo a b ×ˢ Ω) from Measure.prod_restrict _ _];
            exact Measure.restrict_le_self)
    change (∫ p, ρ p * V p * fderiv ℝ φ p (1, 0) ∂ν) =
      ∑ j, ∫ p, ((A p).transpose *ᵥ (fun i => lineDeriv ℝ V p (0, EuclideanSpace.single i 1))) j *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν
    rw [htest]
    have hρeq (z : ℝ × EuStd) : ρ z = chartDensityOnE (g z.1) α (e.symm z.2) := rfl
    simp only [hρeq]
    have h' : (∫ z, chartDensityOnE (g z.1) α (e.symm z.2) * V z * fderiv ℝ φ z (1, 0)
        ∂volume.prod volume) =
        ∑ i, ∑ j, ∫ z, (chartInvGramOnE (g z.1) α i j (e.symm z.2) *
          chartDensityOnE (g z.1) α (e.symm z.2)) *
          lineDeriv ℝ V z (0, EuclideanSpace.single j 1) *
          fderiv ℝ φ z (0, EuclideanSpace.single i 1) ∂volume.prod volume := by
      simpa only [V, ep, e, ContinuousLinearEquiv.prodCongr_symm,
        ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_symm,
        ContinuousLinearEquiv.refl_apply, Function.comp_def] using h
    rw [h']
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    simp_rw [integral_finsetSum _ (fun i _ => hint i _)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [htest]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ Ioo a b ×ˢ Ω
    · have hs := weightedInvGramOnEuclid_symm_of_mem (g z.1) α i j
        ((image_mono (hΩ₀s.trans interior_subset)) hz.2)
      change (chartInvGramOnE (g z.1) α i j (e.symm z.2) * chartDensityOnE (g z.1) α (e.symm z.2)) *
          lineDeriv ℝ V z (0, EuclideanSpace.single j 1) * fderiv ℝ φ z (0, EuclideanSpace.single i 1) = _
      have hAeq : A z j i = chartInvGramOnE (g z.1) α i j (e.symm z.2) *
          chartDensityOnE (g z.1) α (e.symm z.2) := by
        rw [show A z j i = weightedInvGramOnEuclid (g z.1) α j i z.2 from rfl, ← hs]
        exact mul_comm _ _
      rw [hAeq]
    · rw [image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ φ z (0, EuclideanSpace.single i 1))
        (fun ht => hz (hφs (tsupport_fderiv_apply_subset ℝ _ ht))), mul_zero, mul_zero]
end

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MetricDivergenceChart.lean ======
