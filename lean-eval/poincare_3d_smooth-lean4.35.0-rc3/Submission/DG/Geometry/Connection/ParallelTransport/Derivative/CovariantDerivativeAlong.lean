-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Geodesic/Chart/TransitionMap.lean, DifferentialGeometry/Geometry/Geodesic/Chart/TransitionJacobian.lean, DifferentialGeometry/Geometry/Connection/MetricCompatibility/Chart/Transition.lean, DifferentialGeometry/Bundle/VelocityLift.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/AlongCurve.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Derivative/CovariantDerivativeAlong.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Submission.DG.Geometry.Geodesic.Equation.Basic
import Submission.DG.Geometry.Connection.MetricCompatibility.Chart.GramChristoffel
import Submission.DG.Analysis.Integration.Measure.Riemannian.Invariance
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Geodesic/Chart/TransitionMap.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartTransitionSource (α β : M) : Set E :=
  ((extChartAt I α).symm ≫ extChartAt I β).source

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionSource_def (α β : M) :
    chartTransitionSource (I := I) α β =
      ((extChartAt I α).symm ≫ extChartAt I β).source := rfl

def chartTransitionMap (α β : M) : E → E :=
  extChartAt I β ∘ (extChartAt I α).symm

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionMap_def (α β : M) :
    chartTransitionMap (I := I) α β =
      extChartAt I β ∘ (extChartAt I α).symm := rfl

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionMap_apply (α β : M) (x : E) :
    chartTransitionMap (I := I) α β x =
      extChartAt I β ((extChartAt I α).symm x) := rfl

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionMap_apply_extChartAt
    (α β : M) {x : M} (hx_α : x ∈ (chartAt H α).source) :
    chartTransitionMap (I := I) α β ((extChartAt I α) x) = extChartAt I β x := by
  unfold chartTransitionMap
  have hx_source : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]
    exact hx_α
  change extChartAt I β ((extChartAt I α).symm ((extChartAt I α) x)) = extChartAt I β x
  rw [(extChartAt I α).left_inv hx_source]

omit [Module.Finite ℝ E] in
theorem chartTransitionMap_contDiffOn (α β : M) :
    ContDiffOn ℝ ∞ (chartTransitionMap (I := I) α β)
      (chartTransitionSource (I := I) α β) := by
  have h := (contDiffOn_ext_coord_change (I := I) (n := ∞) β α)
  exact h

omit [IsManifold I ∞ M] in
omit [Module.Finite ℝ E] in
lemma extChartAt_mem_chartTransitionSource
    (α β : M) {x : M}
    (hx_α : x ∈ (chartAt H α).source) (hx_β : x ∈ (chartAt H β).source) :
    (extChartAt I α) x ∈ chartTransitionSource (I := I) α β := by
  unfold chartTransitionSource
  have hx_α_source : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]; exact hx_α
  have hx_β_source : x ∈ (extChartAt I β).source := by
    rw [extChartAt_source (I := I)]; exact hx_β
  refine ⟨?_, ?_⟩
  · exact (extChartAt I α).map_source hx_α_source
  · have h_inv : (extChartAt I α).symm ((extChartAt I α) x) = x :=
      (extChartAt I α).left_inv hx_α_source
    change (extChartAt I α).symm ((extChartAt I α) x) ∈ (extChartAt I β).source
    rw [h_inv]
    exact hx_β_source

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
theorem chartTransitionSource_isOpen [I.Boundaryless] (α β : M) :
    IsOpen (chartTransitionSource (I := I) α β) := by
  unfold chartTransitionSource
  have : ((extChartAt I α).symm ≫ extChartAt I β).source =
      ((chartAt H α).extend I).symm.source ∩
        ((chartAt H α).extend I).symm ⁻¹' ((chartAt H β).extend I).source := by
    rfl
  rw [this]
  have h1 : IsOpen (((chartAt H α).extend I).symm.source) := by
    change IsOpen ((chartAt H α).extend I).target
    exact (chartAt H α).isOpen_extend_target (I := I)
  have h2_cont : ContinuousOn ((chartAt H α).extend I).symm
      ((chartAt H α).extend I).symm.source := by
    change ContinuousOn ((chartAt H α).extend I).symm ((chartAt H α).extend I).target
    exact (chartAt H α).continuousOn_extend_symm (I := I)
  have h3 : IsOpen ((chartAt H β).extend I).source :=
    (chartAt H β).isOpen_extend_source (I := I)
  exact h2_cont.isOpen_inter_preimage h1 h3

def chartTransitionAt (α β : M) (x : E) : E →L[ℝ] E :=
  fderiv ℝ (chartTransitionMap (I := I) α β) x

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionAt_def (α β : M) (x : E) :
    chartTransitionAt (I := I) α β x =
      fderiv ℝ (chartTransitionMap (I := I) α β) x := rfl

omit [Module.Finite ℝ E] in
theorem chartTransitionMap_contDiffAt [I.Boundaryless]
    (α β : M) {x : E}
    (hx : x ∈ chartTransitionSource (I := I) α β) :
    ContDiffAt ℝ ∞ (chartTransitionMap (I := I) α β) x := by
  have h_open : IsOpen (chartTransitionSource (I := I) α β) :=
    chartTransitionSource_isOpen (I := I) α β
  have h_on : ContDiffOn ℝ ∞ (chartTransitionMap (I := I) α β)
      (chartTransitionSource (I := I) α β) :=
    chartTransitionMap_contDiffOn (I := I) α β
  exact (h_on.contDiffAt (h_open.mem_nhds hx))

omit [Module.Finite ℝ E] in
theorem chartTransitionMap_differentiableAt [I.Boundaryless]
    (α β : M) {x : E}
    (hx : x ∈ chartTransitionSource (I := I) α β) :
    DifferentiableAt ℝ (chartTransitionMap (I := I) α β) x :=
  (chartTransitionMap_contDiffAt (I := I) α β hx).differentiableAt (by
    decide)

omit [Module.Finite ℝ E] in
theorem chartTransitionAt_smooth [I.Boundaryless] (α β : M) :
    ContDiffOn ℝ ∞
      (fun x => (chartTransitionAt (I := I) α β x : E →L[ℝ] E))
      (chartTransitionSource (I := I) α β) := by
  have h_open : IsOpen (chartTransitionSource (I := I) α β) :=
    chartTransitionSource_isOpen (I := I) α β
  have h_smooth :
      ContDiffOn ℝ ∞ (chartTransitionMap (I := I) α β)
        (chartTransitionSource (I := I) α β) :=
    chartTransitionMap_contDiffOn (I := I) α β
  have h_top : (∞ + 1) ≤ ∞ := by
    simp
  refine h_smooth.fderiv_of_isOpen h_open ?_
  exact h_top

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
@[simp] lemma chartTransitionAt_apply_eq_fderiv (α β : M) (x : E) (v : E) :
    chartTransitionAt (I := I) α β x v =
      fderiv ℝ (chartTransitionMap (I := I) α β) x v := rfl

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionMap_self_apply
    (α : M) {x : E}
    (hx : x ∈ (extChartAt I α).target) :
    chartTransitionMap (I := I) α α x = x := by
  unfold chartTransitionMap
  change extChartAt I α ((extChartAt I α).symm x) = x
  exact (extChartAt I α).right_inv hx

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionMap_value_on_overlap
    (α β : M) {x : M}
    (hx_α : x ∈ (chartAt H α).source) :
    chartTransitionMap (I := I) α β ((extChartAt I α) x) = extChartAt I β x :=
  chartTransitionMap_apply_extChartAt (I := I) α β hx_α

omit [Module.Finite ℝ E] in
theorem chartTransitionMap_continuousOn (α β : M) :
    ContinuousOn (chartTransitionMap (I := I) α β)
      (chartTransitionSource (I := I) α β) :=
  (chartTransitionMap_contDiffOn (I := I) α β).continuousOn

omit [Module.Finite ℝ E] in
theorem chartTransitionMap_continuousAt [I.Boundaryless]
    (α β : M) {x : E}
    (hx : x ∈ chartTransitionSource (I := I) α β) :
    ContinuousAt (chartTransitionMap (I := I) α β) x := by
  have h_open : IsOpen (chartTransitionSource (I := I) α β) :=
    chartTransitionSource_isOpen (I := I) α β
  exact (chartTransitionMap_continuousOn (I := I) α β).continuousAt (h_open.mem_nhds hx)

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionMap_comp_self_extChartAt
    (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source)
    (hp_β : p ∈ (chartAt H β).source) :
    chartTransitionMap (I := I) β α
        (chartTransitionMap (I := I) α β ((extChartAt I α) p)) =
      (extChartAt I α) p := by
  have h1 : chartTransitionMap (I := I) α β ((extChartAt I α) p) =
      extChartAt I β p :=
    chartTransitionMap_apply_extChartAt (I := I) α β hp_α
  rw [h1]
  exact chartTransitionMap_apply_extChartAt (I := I) β α hp_β

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionMap_comp_self_of_mem_source
    (α β : M) {y : E} (hy : y ∈ chartTransitionSource (I := I) α β) :
    chartTransitionMap (I := I) β α (chartTransitionMap (I := I) α β y) = y := by
  obtain ⟨hy_target, hy_pre⟩ := hy
  have hy_pre' : (extChartAt I α).symm y ∈ (extChartAt I β).source := hy_pre
  change extChartAt I α
      ((extChartAt I β).symm (extChartAt I β ((extChartAt I α).symm y))) = y
  rw [(extChartAt I β).left_inv hy_pre']
  exact (extChartAt I α).right_inv hy_target

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionMap_mapsTo_source
    (α β : M) :
    Set.MapsTo (chartTransitionMap (I := I) α β)
      (chartTransitionSource (I := I) α β)
      (chartTransitionSource (I := I) β α) := by
  intro y hy
  obtain ⟨hy_target, hy_pre⟩ := hy
  have hy_pre' : (extChartAt I α).symm y ∈ (extChartAt I β).source := hy_pre
  refine ⟨?_, ?_⟩
  · change extChartAt I β ((extChartAt I α).symm y) ∈ (extChartAt I β).target
    exact (extChartAt I β).map_source hy_pre'
  · change (extChartAt I β).symm
        (extChartAt I β ((extChartAt I α).symm y)) ∈ (extChartAt I α).source
    rw [(extChartAt I β).left_inv hy_pre']
    exact (extChartAt I α).map_target hy_target

omit [Module.Finite ℝ E] in
theorem chartTransitionAt_comp_chartTransitionAt [I.Boundaryless]
    (α β : M) {y : E} (hy : y ∈ chartTransitionSource (I := I) α β) :
    (chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y)).comp
        (chartTransitionAt (I := I) α β y) =
      ContinuousLinearMap.id ℝ E := by
  classical
  have h_open : IsOpen (chartTransitionSource (I := I) α β) :=
    chartTransitionSource_isOpen (I := I) α β
  have h_nhds : chartTransitionSource (I := I) α β ∈ nhds y :=
    h_open.mem_nhds hy
  have h_eq : (chartTransitionMap (I := I) β α ∘ chartTransitionMap (I := I) α β)
      =ᶠ[nhds y] id := by
    filter_upwards [h_nhds] with z hz
    simp only [Function.comp_apply, id_eq]
    exact chartTransitionMap_comp_self_of_mem_source (I := I) α β hz
  have hdiff_f : DifferentiableAt ℝ (chartTransitionMap (I := I) α β) y :=
    chartTransitionMap_differentiableAt (I := I) α β hy
  have hy' : chartTransitionMap (I := I) α β y ∈ chartTransitionSource (I := I) β α :=
    chartTransitionMap_mapsTo_source (I := I) α β hy
  have hdiff_g : DifferentiableAt ℝ (chartTransitionMap (I := I) β α)
      (chartTransitionMap (I := I) α β y) :=
    chartTransitionMap_differentiableAt (I := I) β α hy'
  have h_fderiv_comp :
      fderiv ℝ (chartTransitionMap (I := I) β α ∘ chartTransitionMap (I := I) α β) y =
        (fderiv ℝ (chartTransitionMap (I := I) β α)
            (chartTransitionMap (I := I) α β y)).comp
          (fderiv ℝ (chartTransitionMap (I := I) α β) y) :=
    fderiv_comp y hdiff_g hdiff_f
  have h_fderiv_id : fderiv ℝ (id : E → E) y = ContinuousLinearMap.id ℝ E :=
    fderiv_id
  have h_chain : fderiv ℝ
      (chartTransitionMap (I := I) β α ∘ chartTransitionMap (I := I) α β) y =
      ContinuousLinearMap.id ℝ E := by
    rw [h_eq.fderiv_eq, h_fderiv_id]
  rw [chartTransitionAt_def, chartTransitionAt_def]
  rw [← h_fderiv_comp, h_chain]

omit [Module.Finite ℝ E] in
theorem chartTransitionAt_reverse_comp [I.Boundaryless]
    (α β : M) {y : E} (hy : y ∈ chartTransitionSource (I := I) α β) :
    (chartTransitionAt (I := I) α β y).comp
        (chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y)) =
      ContinuousLinearMap.id ℝ E := by
  have hy' : chartTransitionMap (I := I) α β y ∈ chartTransitionSource (I := I) β α :=
    chartTransitionMap_mapsTo_source (I := I) α β hy
  have hback : chartTransitionMap (I := I) β α (chartTransitionMap (I := I) α β y) = y :=
    chartTransitionMap_comp_self_of_mem_source (I := I) α β hy
  have h := chartTransitionAt_comp_chartTransitionAt (I := I) β α hy'
  rw [hback] at h
  exact h

end Geodesic
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Geodesic/Chart/TransitionMap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Geodesic/Chart/TransitionJacobian.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartTransitionJacobianEntry (α β : M) (x : E)
    (i a : Fin (Module.finrank ℝ E)) : ℝ :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
    (chartTransitionAt (I := I) α β x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)) i

omit [IsManifold I ∞ M] in
@[simp] lemma chartTransitionJacobianEntry_def (α β : M) (x : E)
    (i a : Fin (Module.finrank ℝ E)) :
    chartTransitionJacobianEntry (I := I) α β x i a =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (chartTransitionAt (I := I) α β x
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)) i := rfl

theorem chartTransitionJacobianEntry_mul_sum [I.Boundaryless]
    (α β : M) {y : E} (hy : y ∈ chartTransitionSource (I := I) α β)
    (c i : Fin (Module.finrank ℝ E)) :
    ∑ a : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) α β y a i *
        chartTransitionJacobianEntry (I := I) β α
          (chartTransitionMap (I := I) α β y) c a =
      (if c = i then (1 : ℝ) else 0) := by
  classical
  have hcomp := chartTransitionAt_comp_chartTransitionAt (I := I) α β hy
  have happly :
      (chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y))
          (chartTransitionAt (I := I) α β y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i := by
    have := congrArg (fun L : E →L[ℝ] E => L ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) hcomp
    simpa using this
  have hexpand :
      chartTransitionAt (I := I) α β y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) =
        ∑ a : Fin (Module.finrank ℝ E),
          chartTransitionJacobianEntry (I := I) α β y a i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a := by
    conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr
      (chartTransitionAt (I := I) α β y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))]
    rfl
  rw [hexpand, map_sum] at happly
  have hcoord : (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
      (∑ a, chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y)
          (chartTransitionJacobianEntry (I := I) α β y a i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)) c =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) c :=
    congrArg (fun w => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w c) happly
  have hlhs :
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (∑ a, chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y)
            (chartTransitionJacobianEntry (I := I) α β y a i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)) c =
      ∑ a, chartTransitionJacobianEntry (I := I) α β y a i *
        chartTransitionJacobianEntry (I := I) β α
          (chartTransitionMap (I := I) α β y) c a := by
    rw [map_sum]
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [map_smul, map_smul]
    simp only [Finsupp.smul_apply, smul_eq_mul, chartTransitionJacobianEntry_def]
  rw [hlhs] at hcoord
  rw [hcoord]
  have hrepr : (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) c =
      (if c = i then (1 : ℝ) else 0) := by
    rw [(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr_self i, Finsupp.single_apply]
    by_cases h : c = i
    · subst h; simp
    · rw [ite_eq_right (fun hh : i = c => h hh.symm), ite_eq_right h]
  exact hrepr

theorem chartTransitionJacobianEntry_reverse_mul_sum [I.Boundaryless]
    (α β : M) {y : E} (hy : y ∈ chartTransitionSource (I := I) α β)
    (b i : Fin (Module.finrank ℝ E)) :
    ∑ m : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) α β y b m *
        chartTransitionJacobianEntry (I := I) β α
          (chartTransitionMap (I := I) α β y) m i =
      (if b = i then (1 : ℝ) else 0) := by
  classical
  have hcomp := chartTransitionAt_reverse_comp (I := I) α β hy
  have happly :
      (chartTransitionAt (I := I) α β y)
          (chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y)
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i := by
    have := congrArg (fun L : E →L[ℝ] E => L ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) hcomp
    simpa using this
  have hexpand :
      chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y)
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) =
        ∑ m : Fin (Module.finrank ℝ E),
          chartTransitionJacobianEntry (I := I) β α
            (chartTransitionMap (I := I) α β y) m i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m := by
    conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr
      (chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y)
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))]
    rfl
  rw [hexpand, map_sum] at happly
  have hcoord : (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
      (∑ m, chartTransitionAt (I := I) α β y
          (chartTransitionJacobianEntry (I := I) β α
            (chartTransitionMap (I := I) α β y) m i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m)) b =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) b :=
    congrArg (fun w => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w b) happly
  have hlhs :
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (∑ m, chartTransitionAt (I := I) α β y
            (chartTransitionJacobianEntry (I := I) β α
              (chartTransitionMap (I := I) α β y) m i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m)) b =
      ∑ m, chartTransitionJacobianEntry (I := I) α β y b m *
        chartTransitionJacobianEntry (I := I) β α
          (chartTransitionMap (I := I) α β y) m i := by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [map_smul, map_smul]
    simp only [Finsupp.smul_apply, smul_eq_mul, chartTransitionJacobianEntry_def]
    ring
  rw [hlhs] at hcoord
  rw [hcoord]
  rw [(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr_self i, Finsupp.single_apply]
  by_cases h : b = i
  · subst h; simp
  · rw [ite_eq_right (fun hh : i = b => h hh.symm), ite_eq_right h]

lemma chartTransitionJacobianEntry_forward_reverse_collapse [I.Boundaryless]
    (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (a d : Fin (Module.finrank ℝ E)) :
    ∑ l : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) α β (extChartAt I α p) a l *
        chartTransitionJacobianEntry (I := I) β α
          (chartTransitionMap (I := I) α β (extChartAt I α p)) l d =
      (if a = d then (1 : ℝ) else 0) := by
  have hx_source : extChartAt I α p ∈ chartTransitionSource (I := I) α β :=
    extChartAt_mem_chartTransitionSource (I := I) α β hp_α hp_β
  exact chartTransitionJacobianEntry_reverse_mul_sum (I := I) α β hx_source a d

lemma chartTransitionJacobianEntry_reverse_forward_collapse [I.Boundaryless]
    (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (c i : Fin (Module.finrank ℝ E)) :
    ∑ a : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) α β (extChartAt I α p) a i *
        chartTransitionJacobianEntry (I := I) β α
          (chartTransitionMap (I := I) α β (extChartAt I α p)) c a =
      (if c = i then (1 : ℝ) else 0) := by
  have hx_source : extChartAt I α p ∈ chartTransitionSource (I := I) α β :=
    extChartAt_mem_chartTransitionSource (I := I) α β hp_α hp_β
  exact chartTransitionJacobianEntry_mul_sum (I := I) α β hx_source c i

end Geodesic
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Geodesic/Chart/TransitionJacobian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricCompatibility/Chart/Transition.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [Module.Finite ℝ E] in
private lemma fderivWithin_range_I_eq_fderiv' [I.Boundaryless]
    (f : E → E) (y : E) :
    fderivWithin ℝ f (Set.range I) y = fderiv ℝ f y := by
  have h : (Set.range I : Set E) = Set.univ :=
    ModelWithCorners.Boundaryless.range_eq_univ (I := I)
  rw [h, fderivWithin_univ]

omit [Module.Finite ℝ E] in
private lemma tangentCoordChange_eq_chartTransitionAt' [I.Boundaryless]
    (α β : M) (p : M) :
    tangentCoordChange I α β p =
      chartTransitionAt (I := I) α β (extChartAt I α p) := by
  rw [tangentCoordChange_def]
  rw [chartTransitionAt_def]
  rw [chartTransitionMap_def]
  exact fderivWithin_range_I_eq_fderiv' (I := I)
    (extChartAt I β ∘ (extChartAt I α).symm) (extChartAt I α p)

private theorem chartGramOnE_eq_sum_chartTransition' [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) (x : E)
    (hx : x ∈ (extChartAt I α) ''
              ((chartAt H α).source ∩ (chartAt H β).source))
    (i j : Fin (Module.finrank ℝ E)) :
    chartGramOnE (I := I) g α i j x =
      ∑ a : Fin (Module.finrank ℝ E),
      ∑ b : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) α β x a i *
        chartTransitionJacobianEntry (I := I) α β x b j *
        chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β x) := by
  classical
  obtain ⟨p, ⟨hp_α_source, hp_β_source⟩, hp_eq⟩ := hx
  have hp_ext_α : p ∈ (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]; exact hp_α_source
  have hp_ext_β : p ∈ (extChartAt I β).source := by
    rw [extChartAt_source (I := I)]; exact hp_β_source
  have hx_eq : extChartAt I α p = x := hp_eq
  have hp_symm : (extChartAt I α).symm x = p := by
    rw [← hx_eq, (extChartAt I α).left_inv hp_ext_α]
  have h_tβ : chartTransitionMap (I := I) α β x = extChartAt I β p := by
    change extChartAt I β ((extChartAt I α).symm x) = extChartAt I β p
    rw [hp_symm]
  have hp_triv_α : p ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    change p ∈ (chartAt H α).source; exact hp_α_source
  have hp_triv_β : p ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    change p ∈ (chartAt H β).source; exact hp_β_source
  have h_lhs :
      chartGramOnE (I := I) g α i j x =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α p i j := by
    change DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α ((extChartAt I α).symm x) i j =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α p i j
    rw [hp_symm]
  have h_rhs_inner : ∀ a b : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g β a b
        (chartTransitionMap (I := I) α β x) =
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g β p a b := by
    intro a b
    change DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g β
        ((extChartAt I β).symm (chartTransitionMap (I := I) α β x)) a b =
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g β p a b
    rw [h_tβ, (extChartAt I β).left_inv hp_ext_β]
  rw [h_lhs]
  rw [chartGramMatrix_pullback_eq_sum (I := I) g β α
        hp_triv_β hp_triv_α i j]
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [h_rhs_inner k l]
  congr 1
  congr 1
  · rw [transitionMatrix_apply]
    rw [tangentCoordChange_eq_chartTransitionAt' (I := I) α β p]
    simp only [chartTransitionJacobianEntry_def, hx_eq]
  · rw [transitionMatrix_apply]
    rw [tangentCoordChange_eq_chartTransitionAt' (I := I) α β p]
    simp only [chartTransitionJacobianEntry_def, hx_eq]

private def invGramPullback
    (g : SmoothRiemannianMetric I M) (α β : M) (p : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j =>
    ∑ a : Fin (Module.finrank ℝ E),
    ∑ b : Fin (Module.finrank ℝ E),
      chartTransitionJacobianEntry (I := I) β α
        (chartTransitionMap (I := I) α β (extChartAt I α p)) i a *
      chartTransitionJacobianEntry (I := I) β α
        (chartTransitionMap (I := I) α β (extChartAt I α p)) j b *
      chartInvGramMatrix (I := I) g β p a b

private theorem chartGramMatrix_mul_invGramPullback [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source) :
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α p *
        invGramPullback (I := I) g α β p = 1 := by
  classical
  set x := extChartAt I α p with hx_def
  set Tx := chartTransitionMap (I := I) α β x with hTx_def
  have hp_triv_β : p ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    change p ∈ (chartAt H β).source; exact hp_β
  set J : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a i => chartTransitionJacobianEntry (I := I) α β x a i with hJ_def
  set K : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i a => chartTransitionJacobianEntry (I := I) β α Tx i a with hK_def
  set Gβinv : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a b => chartInvGramMatrix (I := I) g β p a b with hGβinv_def
  have hx_mem : x ∈ (extChartAt I α) ''
      ((chartAt H α).source ∩ (chartAt H β).source) := by
    refine ⟨p, ⟨hp_α, hp_β⟩, rfl⟩
  have hGram : ∀ k m : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α p k m =
        ∑ a, ∑ b, J a k * J b m *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b := by
    intro k m
    have h := chartGramOnE_eq_sum_chartTransition' (I := I) g α β x hx_mem k m
    have hp_ext_α : p ∈ (extChartAt I α).source := by
      rw [extChartAt_source (I := I)]; exact hp_α
    have hsymm : (extChartAt I α).symm x = p := by
      rw [hx_def, (extChartAt I α).left_inv hp_ext_α]
    have hp_ext_β : p ∈ (extChartAt I β).source := by
      rw [extChartAt_source (I := I)]; exact hp_β
    have hTx_eq : Tx = extChartAt I β p := by
      rw [hTx_def, hx_def]
      change extChartAt I β ((extChartAt I α).symm (extChartAt I α p)) = _
      rw [(extChartAt I α).left_inv hp_ext_α]
    have hLHS : chartGramOnE (I := I) g α k m x = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α p k m := by
      rw [chartGramOnE_def (I := I) g α k m x, hsymm]
    rw [hLHS] at h
    rw [h]
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    have hGβ : chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β x) =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b := by
      rw [chartGramOnE_def (I := I) g β a b (chartTransitionMap (I := I) α β x),
        ← hTx_def, hTx_eq, (extChartAt I β).left_inv hp_ext_β]
    rw [hGβ]
  have hx_source : x ∈ chartTransitionSource (I := I) α β :=
    extChartAt_mem_chartTransitionSource (I := I) α β hp_α hp_β
  have hMut : ∀ c i : Fin (Module.finrank ℝ E),
      ∑ a, J a i * K c a = (if c = i then (1 : ℝ) else 0) := by
    intro c i
    have h := chartTransitionJacobianEntry_mul_sum (I := I) α β hx_source c i
    rw [← hTx_def] at h
    exact h
  have hGβinvR : ∀ a d : Fin (Module.finrank ℝ E),
      ∑ b, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b * Gβinv b d =
        (if a = d then (1 : ℝ) else 0) := by
    intro a d
    have hmul := chartGramMatrix_mul_chartInvGramMatrix (I := I) g β hp_triv_β
    have := congrFun (congrFun hmul a) d
    rw [Matrix.mul_apply] at this
    rw [hGβinv_def]
    rw [show (∑ b, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b *
        chartInvGramMatrix (I := I) g β p b d) =
        (1 : Matrix _ _ ℝ) a d from this]
    rw [Matrix.one_apply]
  have hMut' : ∀ b i : Fin (Module.finrank ℝ E),
      ∑ m, J b m * K m i = (if b = i then (1 : ℝ) else 0) := by
    intro b i
    have h := chartTransitionJacobianEntry_reverse_mul_sum (I := I) α β hx_source b i
    rw [← hTx_def] at h
    exact h
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hH : ∀ m : Fin (Module.finrank ℝ E),
      invGramPullback (I := I) g α β p m l =
        ∑ i, ∑ j, K m i * K l j * Gβinv i j := by
    intro m
    rfl
  set Φ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ :=
    fun a b i j m =>
      (J a k * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b) * (K l j * Gβinv i j) *
        (J b m * K m i) with hΦ_def
  calc ∑ m, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α p k m *
          invGramPullback (I := I) g α β p m l
      = ∑ m, (∑ a, ∑ b, J a k * J b m *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b) *
          (∑ i, ∑ j, K m i * K l j * Gβinv i j) := by
        refine Finset.sum_congr rfl ?_
        intro m _
        rw [hGram k m, hH m]
    _ = ∑ m, ∑ a, ∑ b, ∑ i, ∑ j, Φ a b i j m := by
        refine Finset.sum_congr rfl ?_
        intro m _
        rw [Fintype.sum_mul_sum]
        rw [Finset.sum_congr rfl (fun a _ =>
          Finset.sum_congr rfl (fun i _ => by
            rw [Finset.sum_mul_sum]))]
        refine Finset.sum_congr rfl ?_; intro a _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro b _
        refine Finset.sum_congr rfl ?_; intro i _
        refine Finset.sum_congr rfl ?_; intro j _
        rw [hΦ_def]; ring
    _ = ∑ a, ∑ b, ∑ i, ∑ j, ∑ m, Φ a b i j m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro a _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro b _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro i _
        rw [Finset.sum_comm]
    _ = ∑ a, ∑ b, ∑ i, ∑ j,
          (J a k * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b) * (K l j * Gβinv i j) *
            (if b = i then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl ?_; intro a _
        refine Finset.sum_congr rfl ?_; intro b _
        refine Finset.sum_congr rfl ?_; intro i _
        refine Finset.sum_congr rfl ?_; intro j _
        rw [hΦ_def, ← Finset.mul_sum, hMut' b i]
    _ = ∑ a, ∑ b, ∑ j,
          (J a k * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b) * (K l j * Gβinv b j) := by
        refine Finset.sum_congr rfl ?_; intro a _
        refine Finset.sum_congr rfl ?_; intro b _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro j _
        rw [show (∑ i, (J a k * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b) *
                (K l j * Gβinv i j) * (if b = i then (1 : ℝ) else 0)) =
              ∑ i, (if b = i then
                (J a k * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b) * (K l j * Gβinv i j)
                else 0) from by
          refine Finset.sum_congr rfl ?_; intro i _
          by_cases h : b = i
          · rw [ite_eq_left h, ite_eq_left h, mul_one]
          · rw [ite_eq_right h, ite_eq_right h, mul_zero]]
        rw [Finset.sum_ite_eq Finset.univ b
          (fun i => (J a k * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b) * (K l j * Gβinv i j))]
        rw [ite_eq_left (Finset.mem_univ b)]
    _ = ∑ a, J a k * K l a := by
        refine Finset.sum_congr rfl ?_; intro a _
        rw [Finset.sum_comm]
        have hstep : ∀ j : Fin (Module.finrank ℝ E),
            (∑ b, (J a k * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b) * (K l j * Gβinv b j)) =
              (if a = j then J a k * K l j else 0) := by
          intro j
          have : (∑ b, (J a k * DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b) *
                (K l j * Gβinv b j)) =
              J a k * K l j *
                (∑ b, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p a b * Gβinv b j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_; intro b _
            ring
          rw [this, hGβinvR a j]
          by_cases h : a = j
          · rw [ite_eq_left h, ite_eq_left h, mul_one]
          · rw [ite_eq_right h, ite_eq_right h, mul_zero]
        rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hstep j)]
        rw [Finset.sum_ite_eq Finset.univ a (fun j => J a k * K l j)]
        rw [ite_eq_left (Finset.mem_univ a)]
    _ = (if k = l then (1 : ℝ) else 0) := by
        rw [hMut l k]
        by_cases h : k = l
        · rw [ite_eq_left h, ite_eq_left h.symm]
        · rw [ite_eq_right h, ite_eq_right (fun hh : l = k => h hh.symm)]

theorem chartInvGramMatrix_eq_sum_chartTransition [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (i j : Fin (Module.finrank ℝ E)) :
    chartInvGramMatrix (I := I) g α p i j =
      ∑ a : Fin (Module.finrank ℝ E),
      ∑ b : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) β α
          (chartTransitionMap (I := I) α β (extChartAt I α p)) i a *
        chartTransitionJacobianEntry (I := I) β α
          (chartTransitionMap (I := I) α β (extChartAt I α p)) j b *
        chartInvGramMatrix (I := I) g β p a b := by
  have hright := chartGramMatrix_mul_invGramPullback (I := I) g α β hp_α hp_β
  have hinv : chartInvGramMatrix (I := I) g α p =
      invGramPullback (I := I) g α β p := by
    unfold chartInvGramMatrix
    exact Matrix.inv_eq_right_inv hright
  have hentry := congrFun (congrFun hinv i) j
  rw [hentry]
  rfl

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma mem_overlap_image_of_mem_chartTransitionSource
    (α β : M) {y : E} (hy : y ∈ chartTransitionSource (I := I) α β) :
    y ∈ (extChartAt I α) ''
      ((chartAt H α).source ∩ (chartAt H β).source) := by
  obtain ⟨hy_target, hy_pre⟩ := hy
  have hy_pre' : (extChartAt I α).symm y ∈ (extChartAt I β).source := hy_pre
  set p := (extChartAt I α).symm y with hp_def
  have hp_α_ext : p ∈ (extChartAt I α).source := (extChartAt I α).map_target hy_target
  have hp_β_ext : p ∈ (extChartAt I β).source := hy_pre'
  have hp_α : p ∈ (chartAt H α).source := by
    rw [← extChartAt_source (I := I)]; exact hp_α_ext
  have hp_β : p ∈ (chartAt H β).source := by
    rw [← extChartAt_source (I := I)]; exact hp_β_ext
  refine ⟨p, ⟨hp_α, hp_β⟩, ?_⟩
  rw [hp_def]
  exact (extChartAt I α).right_inv hy_target

lemma chartGramOnE_eq_sum_chartTransition_on_source [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) {y : E}
    (hy : y ∈ chartTransitionSource (I := I) α β)
    (i j : Fin (Module.finrank ℝ E)) :
    chartGramOnE (I := I) g α i j y =
      ∑ a : Fin (Module.finrank ℝ E),
      ∑ b : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) α β y a i *
        chartTransitionJacobianEntry (I := I) α β y b j *
        chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β y) :=
  chartGramOnE_eq_sum_chartTransition' (I := I) g α β y
    (mem_overlap_image_of_mem_chartTransitionSource (I := I) α β hy) i j

lemma chartTransitionJacobianEntry_contDiffOn [I.Boundaryless]
    (α β : M) (a i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y => chartTransitionJacobianEntry (I := I) α β y a i)
      (chartTransitionSource (I := I) α β) := by
  set coordCLM : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a) with hcoordCLM
  set evalCoord : (E →L[ℝ] E) →L[ℝ] ℝ :=
    coordCLM.comp
      (ContinuousLinearMap.apply ℝ E ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) with hevalCoord
  have hfun : (fun y => chartTransitionJacobianEntry (I := I) α β y a i) =
      evalCoord ∘ (fun y => (chartTransitionAt (I := I) α β y : E →L[ℝ] E)) := by
    funext y
    rw [chartTransitionJacobianEntry_def, hevalCoord, hcoordCLM]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  rw [hfun]
  exact evalCoord.contDiff.comp_contDiffOn (chartTransitionAt_smooth (I := I) α β)

lemma chartTransitionJacobianEntry_differentiableAt [I.Boundaryless]
    (α β : M) (a i : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ chartTransitionSource (I := I) α β) :
    DifferentiableAt ℝ
      (fun z => chartTransitionJacobianEntry (I := I) α β z a i) y := by
  have h_open : IsOpen (chartTransitionSource (I := I) α β) :=
    chartTransitionSource_isOpen (I := I) α β
  have hcd : ContDiffOn ℝ ∞
      (fun z => chartTransitionJacobianEntry (I := I) α β z a i)
      (chartTransitionSource (I := I) α β) :=
    chartTransitionJacobianEntry_contDiffOn (I := I) α β a i
  exact (hcd.contDiffAt (h_open.mem_nhds hy)).differentiableAt (by simp)

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionMap_mem_interior_target [I.Boundaryless]
    (α β : M) {y : E} (hy : y ∈ chartTransitionSource (I := I) α β) :
    chartTransitionMap (I := I) α β y ∈ interior (extChartAt I β).target := by
  have hTy : chartTransitionMap (I := I) α β y ∈ chartTransitionSource (I := I) β α :=
    chartTransitionMap_mapsTo_source (I := I) α β hy
  have hTy_target : chartTransitionMap (I := I) α β y ∈ (extChartAt I β).target :=
    hTy.1
  rw [(isOpen_extChartAt_target (I := I) β).interior_eq]
  exact hTy_target

lemma partialDeriv_chartGramOnE_comp_chartTransitionMap [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (a b k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ chartTransitionSource (I := I) α β) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (fun z => chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β z)) y =
      ∑ c : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) α β y c k *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c (chartGramOnE (I := I) g β a b)
            (chartTransitionMap (I := I) α β y) := by
  classical
  set T := chartTransitionMap (I := I) α β with hT_def
  set Ty := T y with hTy_def
  have hTy_int : Ty ∈ interior (extChartAt I β).target := by
    rw [hTy_def, hT_def]
    exact chartTransitionMap_mem_interior_target (I := I) α β hy
  have hGβ_diff : DifferentiableAt ℝ (chartGramOnE (I := I) g β a b) Ty := by
    have hcd : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g β a b)
        (extChartAt I β).target := chartGramOnE_contDiffOn (I := I) g β a b
    have hcd_int : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g β a b)
        (interior (extChartAt I β).target) := hcd.mono interior_subset
    exact (hcd_int.contDiffAt
      (isOpen_interior.mem_nhds hTy_int)).differentiableAt (by simp)
  have hT_diff : DifferentiableAt ℝ T y := by
    rw [hT_def]; exact chartTransitionMap_differentiableAt (I := I) α β hy
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  have hcomp_eq :
      (fun z => chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β z)) =
        (chartGramOnE (I := I) g β a b) ∘ T := by
    funext z; rw [hT_def]; rfl
  rw [hcomp_eq]
  rw [fderiv_comp y hGβ_diff hT_diff]
  rw [ContinuousLinearMap.comp_apply]
  have hTk : fderiv ℝ T y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) =
      ∑ c : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) α β y c k • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c := by
    have hexp : chartTransitionAt (I := I) α β y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) =
        ∑ c : Fin (Module.finrank ℝ E),
          chartTransitionJacobianEntry (I := I) α β y c k • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c := by
      conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr
        (chartTransitionAt (I := I) α β y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k))]
      rfl
    rw [chartTransitionAt_def] at hexp
    rw [hT_def]
    exact hexp
  rw [hTk]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro c _
  rw [map_smul]
  rw [smul_eq_mul]

omit [IsManifold I ∞ M] in
lemma partialDeriv_mul (k : Fin (Module.finrank ℝ E)) (u v : E → ℝ) {y : E}
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (fun z => u z * v z) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k u y * v y + u y * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k v y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  have hmul : fderiv ℝ (fun z => u z * v z) y =
      u y • fderiv ℝ v y + v y • fderiv ℝ u y := fderiv_mul hu hv
  rw [hmul]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma partialDeriv_chartTransition_pullback_summand [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (a b i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ chartTransitionSource (I := I) α β) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (fun z => chartTransitionJacobianEntry (I := I) α β z a i *
          chartTransitionJacobianEntry (I := I) α β z b j *
          chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β z)) y =
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
          (fun z => chartTransitionJacobianEntry (I := I) α β z a i) y) *
        chartTransitionJacobianEntry (I := I) α β y b j *
        chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β y) +
      chartTransitionJacobianEntry (I := I) α β y a i *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
          (fun z => chartTransitionJacobianEntry (I := I) α β z b j) y) *
        chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β y) +
      chartTransitionJacobianEntry (I := I) α β y a i *
        chartTransitionJacobianEntry (I := I) α β y b j *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
          (fun z => chartGramOnE (I := I) g β a b
            (chartTransitionMap (I := I) α β z)) y) := by
  classical
  have hJa : DifferentiableAt ℝ
      (fun z => chartTransitionJacobianEntry (I := I) α β z a i) y :=
    chartTransitionJacobianEntry_differentiableAt (I := I) α β a i hy
  have hJb : DifferentiableAt ℝ
      (fun z => chartTransitionJacobianEntry (I := I) α β z b j) y :=
    chartTransitionJacobianEntry_differentiableAt (I := I) α β b j hy
  have hG : DifferentiableAt ℝ
      (fun z => chartGramOnE (I := I) g β a b
        (chartTransitionMap (I := I) α β z)) y := by
    set T := chartTransitionMap (I := I) α β with hT_def
    have hTy_int : T y ∈ interior (extChartAt I β).target := by
      rw [hT_def]; exact chartTransitionMap_mem_interior_target (I := I) α β hy
    have hGβ_diff : DifferentiableAt ℝ (chartGramOnE (I := I) g β a b) (T y) := by
      have hcd : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g β a b)
          (extChartAt I β).target := chartGramOnE_contDiffOn (I := I) g β a b
      have hcd_int : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g β a b)
          (interior (extChartAt I β).target) := hcd.mono interior_subset
      exact (hcd_int.contDiffAt
        (isOpen_interior.mem_nhds hTy_int)).differentiableAt (by simp)
    have hT_diff : DifferentiableAt ℝ T y := by
      rw [hT_def]; exact chartTransitionMap_differentiableAt (I := I) α β hy
    exact hGβ_diff.comp y hT_diff
  have hJab : DifferentiableAt ℝ
      (fun z => chartTransitionJacobianEntry (I := I) α β z a i *
        chartTransitionJacobianEntry (I := I) α β z b j) y := hJa.mul hJb
  rw [partialDeriv_mul k _ _ hJab hG]
  rw [partialDeriv_mul k _ _ hJa hJb]
  ring

omit [IsManifold I ∞ M] in
lemma partialDeriv_finset_sum {ι : Type*} (s : Finset ι)
    (k : Fin (Module.finrank ℝ E)) (f : ι → E → ℝ) {y : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (fun z => ∑ i ∈ s, f i z) y =
      ∑ i ∈ s, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (f i) y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [fderiv_fun_sum hf]
  rw [sum_apply]

omit [IsManifold I ∞ M] in
lemma partialDeriv_double_finset_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (k : Fin (Module.finrank ℝ E)) (f : ι → κ → E → ℝ) {y : E}
    (hf : ∀ a ∈ s, ∀ b ∈ t, DifferentiableAt ℝ (f a b) y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (fun z => ∑ a ∈ s, ∑ b ∈ t, f a b z) y =
      ∑ a ∈ s, ∑ b ∈ t, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (f a b) y := by
  rw [partialDeriv_finset_sum s k (fun a z => ∑ b ∈ t, f a b z)
    (fun a ha => DifferentiableAt.fun_sum (fun b hb => hf a ha b hb))]
  refine Finset.sum_congr rfl ?_
  intro a ha
  exact partialDeriv_finset_sum t k (fun b z => f a b z) (fun b hb => hf a ha b hb)

theorem partialDeriv_chartGramOnE_eq_sum_chartTransition [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ chartTransitionSource (I := I) α β) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) y =
      ∑ a : Fin (Module.finrank ℝ E),
      ∑ b : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (fun z => chartTransitionJacobianEntry (I := I) α β z a i) y) *
          chartTransitionJacobianEntry (I := I) α β y b j *
          chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β y) +
        chartTransitionJacobianEntry (I := I) α β y a i *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (fun z => chartTransitionJacobianEntry (I := I) α β z b j) y) *
          chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β y) +
        chartTransitionJacobianEntry (I := I) α β y a i *
          chartTransitionJacobianEntry (I := I) α β y b j *
          (∑ c : Fin (Module.finrank ℝ E),
            chartTransitionJacobianEntry (I := I) α β y c k *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c (chartGramOnE (I := I) g β a b)
                (chartTransitionMap (I := I) α β y))) := by
  classical
  have h_open : IsOpen (chartTransitionSource (I := I) α β) :=
    chartTransitionSource_isOpen (I := I) α β
  have h_nhds : chartTransitionSource (I := I) α β ∈ nhds y := h_open.mem_nhds hy
  have h_eventually :
      chartGramOnE (I := I) g α i j =ᶠ[nhds y]
        (fun z => ∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            chartTransitionJacobianEntry (I := I) α β z a i *
            chartTransitionJacobianEntry (I := I) α β z b j *
            chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β z)) := by
    filter_upwards [h_nhds] with z hz
    exact chartGramOnE_eq_sum_chartTransition_on_source (I := I) g α β hz i j
  have h_pd_eq : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (fun z => ∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            chartTransitionJacobianEntry (I := I) α β z a i *
            chartTransitionJacobianEntry (I := I) α β z b j *
            chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β z)) y := by
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    rw [h_eventually.fderiv_eq]
  rw [h_pd_eq]
  have hdiff : ∀ a ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
      ∀ b ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
      DifferentiableAt ℝ
        (fun z => chartTransitionJacobianEntry (I := I) α β z a i *
          chartTransitionJacobianEntry (I := I) α β z b j *
          chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β z)) y := by
    intro a _ b _
    have hJa : DifferentiableAt ℝ
        (fun z => chartTransitionJacobianEntry (I := I) α β z a i) y :=
      chartTransitionJacobianEntry_differentiableAt (I := I) α β a i hy
    have hJb : DifferentiableAt ℝ
        (fun z => chartTransitionJacobianEntry (I := I) α β z b j) y :=
      chartTransitionJacobianEntry_differentiableAt (I := I) α β b j hy
    have hG : DifferentiableAt ℝ
        (fun z => chartGramOnE (I := I) g β a b
          (chartTransitionMap (I := I) α β z)) y := by
      set T := chartTransitionMap (I := I) α β with hT_def
      have hTy_int : T y ∈ interior (extChartAt I β).target := by
        rw [hT_def]; exact chartTransitionMap_mem_interior_target (I := I) α β hy
      have hGβ_diff : DifferentiableAt ℝ (chartGramOnE (I := I) g β a b) (T y) := by
        have hcd : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g β a b)
            (extChartAt I β).target := chartGramOnE_contDiffOn (I := I) g β a b
        have hcd_int : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g β a b)
            (interior (extChartAt I β).target) := hcd.mono interior_subset
        exact (hcd_int.contDiffAt
          (isOpen_interior.mem_nhds hTy_int)).differentiableAt (by simp)
      have hT_diff : DifferentiableAt ℝ T y := by
        rw [hT_def]; exact chartTransitionMap_differentiableAt (I := I) α β hy
      exact hGβ_diff.comp y hT_diff
    exact (hJa.mul hJb).mul hG
  rw [partialDeriv_double_finset_sum Finset.univ Finset.univ k
    (fun a b z => chartTransitionJacobianEntry (I := I) α β z a i *
      chartTransitionJacobianEntry (I := I) α β z b j *
      chartGramOnE (I := I) g β a b (chartTransitionMap (I := I) α β z)) hdiff]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [partialDeriv_chartTransition_pullback_summand (I := I) g α β a b i j k hy]
  rw [partialDeriv_chartGramOnE_comp_chartTransitionMap (I := I) g α β a b k hy]

omit [IsManifold I ∞ M] in
lemma chartCoord_chartTransitionAt (α β : M) (x : E) (v : E)
    (a : Fin (Module.finrank ℝ E)) :
    chartCoord (E := E) a (chartTransitionAt (I := I) α β x v) =
      ∑ i : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) α β x a i * chartCoord (E := E) i v := by
  classical
  unfold chartCoord chartTransitionJacobianEntry
  have hexp : chartTransitionAt (I := I) α β x v =
      ∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr v i •
          chartTransitionAt (I := I) α β x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) := by
    conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_smul]
  rw [hexp, map_sum]
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

def chartTransitionSecondDerivCorrection (α β : M) (v w : E) (x : E) : E :=
  ∑ k : Fin (Module.finrank ℝ E),
    (∑ c : Fin (Module.finrank ℝ E),
      chartTransitionJacobianEntry (I := I) β α (chartTransitionMap (I := I) α β x) k c *
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun z => chartTransitionJacobianEntry (I := I) α β z c j) x *
            chartCoord (E := E) i v * chartCoord (E := E) j w)) •
      DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k

omit [IsManifold I ∞ M] in
@[simp] lemma chartTransitionSecondDerivCorrection_def
    (α β : M) (v w : E) (x : E) :
    chartTransitionSecondDerivCorrection (I := I) α β v w x =
      ∑ k : Fin (Module.finrank ℝ E),
        (∑ c : Fin (Module.finrank ℝ E),
          chartTransitionJacobianEntry (I := I) β α
            (chartTransitionMap (I := I) α β x) k c *
            (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (fun z => chartTransitionJacobianEntry (I := I) α β z c j) x *
                chartCoord (E := E) i v * chartCoord (E := E) j w)) •
          DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k := rfl

lemma partialDeriv_chartTransitionJacobianEntry_swap [I.Boundaryless]
    (α β : M) (a i l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ chartTransitionSource (I := I) α β) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (fun z => chartTransitionJacobianEntry (I := I) α β z a l) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
        (fun z => chartTransitionJacobianEntry (I := I) α β z a i) y := by
  classical
  set T := chartTransitionMap (I := I) α β with hT_def
  set coordCLM : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a) with hcoordCLM
  have h_open : IsOpen (chartTransitionSource (I := I) α β) :=
    chartTransitionSource_isOpen (I := I) α β
  have hcontDiffAt : ContDiffAt ℝ ∞ T y := by
    rw [hT_def]; exact chartTransitionMap_contDiffAt (I := I) α β hy
  have hsymm : IsSymmSndFDerivAt ℝ T y := by
    refine ContDiffAt.isSymmSndFDerivAt hcontDiffAt ?_
    rw [minSmoothness_of_isRCLikeNormedField]
    decide
  have hsmooth_on : ContDiffOn ℝ ∞ T (chartTransitionSource (I := I) α β) := by
    rw [hT_def]; exact chartTransitionMap_contDiffOn (I := I) α β
  have hT_diff : DifferentiableAt ℝ (fderiv ℝ T) y := by
    have hfderiv_smooth : ContDiffOn ℝ ∞ (fderiv ℝ T)
        (chartTransitionSource (I := I) α β) :=
      hsmooth_on.fderiv_of_isOpen h_open (by rw [ENat.coe_top_add_one])
    exact (hfderiv_smooth.contDiffAt (h_open.mem_nhds hy)).differentiableAt (by simp)
  have hkey : ∀ p q : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
          (fun z => chartTransitionJacobianEntry (I := I) α β z a q) y =
        coordCLM ((fderiv ℝ (fderiv ℝ T) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p))
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q)) := by
    intro p q
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    set L : (E →L[ℝ] E) →L[ℝ] ℝ :=
      coordCLM.comp (ContinuousLinearMap.apply ℝ E ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q)) with hL
    have hcomp_eq : (fun z : E =>
          chartTransitionJacobianEntry (I := I) α β z a q) = L ∘ (fderiv ℝ T) := by
      funext z
      rw [chartTransitionJacobianEntry_def, hL, hcoordCLM]
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, LinearMap.coe_toContinuousLinearMap',
        Module.Basis.coord_apply, chartTransitionAt_def, hT_def]
    rw [hcomp_eq, fderiv_comp y L.differentiableAt hT_diff]
    rw [ContinuousLinearMap.comp_apply, L.fderiv]
    rw [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [hkey i l, hkey l i]
  rw [hsymm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l)]

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma chartTransitionMap_extChartAt_symm
    (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source) :
    (extChartAt I β).symm
        (chartTransitionMap (I := I) α β (extChartAt I α p)) = p := by
  rw [chartTransitionMap_apply_extChartAt (I := I) α β hp_α]
  have hp_β_source : p ∈ (extChartAt I β).source := by
    rw [extChartAt_source (I := I)]; exact hp_β
  exact (extChartAt I β).left_inv hp_β_source

lemma chartInvGramBeta_mul_chartGramOnE_diag
    (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (c b : Fin (Module.finrank ℝ E)) :
    ∑ d : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g β p c d *
        chartGramOnE (I := I) g β d b
          (chartTransitionMap (I := I) α β (extChartAt I α p)) =
      (if c = b then (1 : ℝ) else 0) := by
  classical
  have hp_triv_β : p ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    change p ∈ (chartAt H β).source; exact hp_β
  have hsymm : (extChartAt I β).symm
      (chartTransitionMap (I := I) α β (extChartAt I α p)) = p :=
    chartTransitionMap_extChartAt_symm (I := I) α β hp_α hp_β
  have hG : ∀ d : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g β d b
          (chartTransitionMap (I := I) α β (extChartAt I α p)) =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g β p d b := by
    intro d
    rw [chartGramOnE_def, hsymm]
  rw [Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) =>
    congrArg (fun t => chartInvGramMatrix (I := I) g β p c d * t) (hG d))]
  have hmul := chartInvGramMatrix_mul_chartGramMatrix (I := I) g β hp_triv_β
  have := congrFun (congrFun hmul c) b
  rw [Matrix.mul_apply] at this
  rw [this, Matrix.one_apply]

lemma chartChristoffelNumerator_transitionIdentity [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (i j d : Fin (Module.finrank ℝ E)) :
    ∑ l : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) β α
            (chartTransitionMap (I := I) α β (extChartAt I α p)) l d *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (chartGramOnE (I := I) g α l j) (extChartAt I α p) +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (chartGramOnE (I := I) g α l i) (extChartAt I α p) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
              (chartGramOnE (I := I) g α i j) (extChartAt I α p)) =
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a
              (chartGramOnE (I := I) g β d b)
              (chartTransitionMap (I := I) α β (extChartAt I α p)) +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b
              (chartGramOnE (I := I) g β d a)
              (chartTransitionMap (I := I) α β (extChartAt I α p)) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (chartGramOnE (I := I) g β a b)
              (chartTransitionMap (I := I) α β (extChartAt I α p))) *
            chartTransitionJacobianEntry (I := I) α β (extChartAt I α p) a i *
            chartTransitionJacobianEntry (I := I) α β (extChartAt I α p) b j) +
      2 * ∑ b : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g β d b
            (chartTransitionMap (I := I) α β (extChartAt I α p)) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun z => chartTransitionJacobianEntry (I := I) α β z b j)
              (extChartAt I α p) := by
  classical
  set x := extChartAt I α p with hx_def
  set Tx := chartTransitionMap (I := I) α β x with hTx_def
  have hx_source : x ∈ chartTransitionSource (I := I) α β :=
    extChartAt_mem_chartTransitionSource (I := I) α β hp_α hp_β
  set J : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a r => chartTransitionJacobianEntry (I := I) α β x a r with hJ
  set K : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun l c => chartTransitionJacobianEntry (I := I) β α Tx l c with hK
  set dJ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ :=
    fun t a r => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) t
      (fun z => chartTransitionJacobianEntry (I := I) α β z a r) x with hdJ
  set Gb : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a b => chartGramOnE (I := I) g β a b Tx with hGb
  set dGb : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ :=
    fun t a b => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) t (chartGramOnE (I := I) g β a b) Tx with hdGb
  have hFR : ∀ a d : Fin (Module.finrank ℝ E),
      ∑ l, J a l * K l d = (if a = d then (1 : ℝ) else 0) := by
    intro a d
    have h := chartTransitionJacobianEntry_forward_reverse_collapse (I := I) α β hp_α hp_β a d
    simpa [hJ, hK, hx_def, hTx_def] using h
  have hGbsymm : ∀ a b : Fin (Module.finrank ℝ E), Gb a b = Gb b a := by
    intro a b; rw [hGb]; exact chartGramOnE_symm (I := I) g β a b Tx
  have hSchwarz : ∀ t a r : Fin (Module.finrank ℝ E), dJ t a r = dJ r a t := by
    intro t a r
    rw [hdJ]
    exact partialDeriv_chartTransitionJacobianEntry_swap (I := I) α β a t r hx_source
  have hDG : ∀ t r s : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) t (chartGramOnE (I := I) g α r s) x =
        ∑ a, ∑ b, (dJ t a r * J b s * Gb a b
          + J a r * dJ t b s * Gb a b
          + J a r * J b s * (∑ c, J c t * dGb c a b)) := by
    intro t r s
    have h := partialDeriv_chartGramOnE_eq_sum_chartTransition (I := I) g α β r s t hx_source
    rw [h]
  have hCol : ∀ (W : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ),
      ∑ l, ∑ a, ∑ b, (K l d * J a l) * W a b = ∑ b, W d b := by
    intro W
    have hreorder :
        (∑ l, ∑ a, ∑ b, (K l d * J a l) * W a b) =
          ∑ a, ∑ b, ∑ l, (K l d * J a l) * W a b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.sum_comm]
    rw [hreorder]
    have hinner : ∀ a b : Fin (Module.finrank ℝ E),
        (∑ l, (K l d * J a l) * W a b) =
          (if a = d then (1 : ℝ) else 0) * W a b := by
      intro a b
      rw [← Finset.sum_mul]
      congr 1
      rw [← hFR a d]
      refine Finset.sum_congr rfl ?_; intro l _
      ring
    rw [Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun b _ => hinner a b))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_; intro b _
    rw [Finset.sum_eq_single d]
    · rw [ite_eq_left rfl, one_mul]
    · intro a _ ha; rw [ite_eq_right ha, zero_mul]
    · intro hd; exact absurd (Finset.mem_univ d) hd
  set Acoef : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun t a => ∑ l, K l d * dJ t a l with hAcoef
  set A1 : ℝ := ∑ a, ∑ b, Acoef i a * J b j * Gb a b with hA1
  set A2 : ℝ := ∑ a, ∑ b, Acoef j a * J b i * Gb a b with hA2
  set BB : ℝ := ∑ b, Gb d b * dJ i b j with hBB
  set C1 : ℝ := ∑ a, ∑ b, J a i * J b j * dGb a d b with hC1
  set C2 : ℝ := ∑ a, ∑ b, J a i * J b j * dGb b d a with hC2
  set C3 : ℝ := ∑ a, ∑ b, J a i * J b j * dGb d a b with hC3
  have hTerm1 :
      (∑ l, K l d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) x) =
        A1 + BB + C1 := by
    have hstep : ∀ l, K l d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) x =
        (∑ a, ∑ b, K l d * (dJ i a l * J b j * Gb a b))
          + (∑ a, ∑ b, (K l d * J a l) * (dJ i b j * Gb a b))
          + (∑ a, ∑ b, (K l d * J a l) * (J b j * (∑ c, J c i * dGb c a b))) := by
      intro l
      rw [hDG i l j, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro b _
      ring
    rw [Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => hstep l)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
    · rw [hA1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro b _
      rw [hAcoef]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_; intro l _
      ring
    · rw [hBB]
      have := hCol (fun a b => dJ i b j * Gb a b)
      rw [this]
      refine Finset.sum_congr rfl ?_; intro b _
      ring
    · rw [hC1]
      have := hCol (fun a b => J b j * (∑ c, J c i * dGb c a b))
      rw [this]
      rw [show (∑ b, J b j * (∑ c, J c i * dGb c d b)) =
            ∑ b, ∑ c, J c i * J b j * dGb c d b from by
        refine Finset.sum_congr rfl ?_; intro b _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_; intro c _
        ring]
      rw [Finset.sum_comm]
  have hTerm2 :
      (∑ l, K l d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i) x) =
        A2 + BB + C2 := by
    have hstep : ∀ l, K l d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i) x =
        (∑ a, ∑ b, K l d * (dJ j a l * J b i * Gb a b))
          + (∑ a, ∑ b, (K l d * J a l) * (dJ j b i * Gb a b))
          + (∑ a, ∑ b, (K l d * J a l) * (J b i * (∑ c, J c j * dGb c a b))) := by
      intro l
      rw [hDG j l i, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro b _
      ring
    rw [Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => hstep l)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
    · rw [hA2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro b _
      rw [hAcoef]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_; intro l _
      ring
    · rw [hBB]
      have := hCol (fun a b => dJ j b i * Gb a b)
      rw [this]
      refine Finset.sum_congr rfl ?_; intro b _
      rw [hSchwarz j b i]
      ring
    · rw [hC2]
      have := hCol (fun a b => J b i * (∑ c, J c j * dGb c a b))
      rw [this]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_; intro b _
      ring
  have hTerm3 :
      (∑ l, K l d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) x) =
        A1 + A2 + C3 := by
    have hstep : ∀ l, K l d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) x =
        (∑ a, ∑ b, K l d * (dJ l a i * J b j * Gb a b))
          + (∑ a, ∑ b, K l d * (J a i * dJ l b j * Gb a b))
          + (∑ a, ∑ b, J a i * J b j * (∑ c, (K l d * J c l) * dGb c a b)) := by
      intro l
      rw [hDG l i j, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro b _
      rw [show J a i * J b j * (∑ c, (K l d * J c l) * dGb c a b) =
            K l d * (J a i * J b j * (∑ c, J c l * dGb c a b)) from by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_; intro c _
        ring]
      ring
    rw [Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => hstep l)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
    · rw [hA1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro b _
      rw [hAcoef]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_; intro l _
      rw [hSchwarz l a i]
      ring
    · rw [hA2]
      rw [show (∑ l, ∑ a, ∑ b, K l d * (J a i * dJ l b j * Gb a b)) =
            ∑ a, ∑ b, (∑ l, K l d * dJ j b l) * J a i * Gb a b from by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro a _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro b _
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_; intro l _
        rw [hSchwarz l b j]; ring]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      refine Finset.sum_congr rfl ?_; intro b _
      rw [hAcoef, hGbsymm b a]
    · rw [hC3]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro b _
      rw [show (∑ l, J a i * J b j * (∑ c, (K l d * J c l) * dGb c a b)) =
            J a i * J b j * (∑ c, (∑ l, K l d * J c l) * dGb c a b) from by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro c _
        rw [Finset.sum_mul]]
      congr 1
      rw [Finset.sum_eq_single d]
      · rw [show (∑ l, K l d * J d l) = (if d = d then (1 : ℝ) else 0) from by
          rw [← hFR d d]; refine Finset.sum_congr rfl ?_; intro l _; ring]
        rw [ite_eq_left rfl, one_mul]
      · intro c _ hc
        rw [show (∑ l, K l d * J c l) = (if c = d then (1 : ℝ) else 0) from by
          rw [← hFR c d]; refine Finset.sum_congr rfl ?_; intro l _; ring]
        rw [ite_eq_right hc, zero_mul]
      · intro hd; exact absurd (Finset.mem_univ d) hd
  have hSigma :
      (∑ l, K l d *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) x +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i) x -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) x)) =
        2 * BB + (C1 + C2 - C3) := by
    rw [show (∑ l, K l d *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) x +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i) x -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) x)) =
        (∑ l, K l d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) x)
          + (∑ l, K l d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i) x)
          - (∑ l, K l d * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) x) from by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_; intro l _; ring]
    rw [hTerm1, hTerm2, hTerm3]
    ring
  rw [show (∑ l, chartTransitionJacobianEntry (I := I) β α Tx l d *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) x +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i) x -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) x)) =
      (∑ l, K l d *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) x +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i) x -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) x)) from rfl]
  rw [hSigma]
  have hRHS_S :
      (∑ a, ∑ b, (dGb a d b + dGb b d a - dGb d a b) * J a i * J b j) =
        C1 + C2 - C3 := by
    rw [hC1, hC2, hC3]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_; intro a _
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_; intro b _
    ring
  rw [show (∑ a, ∑ b,
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) g β d b) Tx +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (chartGramOnE (I := I) g β d a) Tx -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g β a b) Tx) *
          chartTransitionJacobianEntry (I := I) α β x a i *
          chartTransitionJacobianEntry (I := I) α β x b j) =
      (∑ a, ∑ b, (dGb a d b + dGb b d a - dGb d a b) * J a i * J b j) from rfl]
  rw [hRHS_S]
  rw [show (2 * ∑ b, chartGramOnE (I := I) g β d b Tx *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (fun z => chartTransitionJacobianEntry (I := I) α β z b j) x) =
      2 * BB from rfl]
  ring

theorem chartChristoffel_transform [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (i j k : Fin (Module.finrank ℝ E)) :
    chartChristoffel (I := I) g α i j k (extChartAt I α p) =
      (∑ c : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) β α
            (chartTransitionMap (I := I) α β (extChartAt I α p)) k c *
          (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g β a b c
                (chartTransitionMap (I := I) α β (extChartAt I α p)) *
              chartTransitionJacobianEntry (I := I) α β (extChartAt I α p) a i *
              chartTransitionJacobianEntry (I := I) α β (extChartAt I α p) b j)) +
      (∑ c : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) β α
            (chartTransitionMap (I := I) α β (extChartAt I α p)) k c *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun z => chartTransitionJacobianEntry (I := I) α β z c j)
            (extChartAt I α p)) := by
  classical
  set x := extChartAt I α p with hx_def
  set Tx := chartTransitionMap (I := I) α β x with hTx_def
  have hsymm_α : (extChartAt I α).symm x = p := by
    rw [hx_def]
    have hp_ext_α : p ∈ (extChartAt I α).source := by
      rw [extChartAt_source (I := I)]; exact hp_α
    exact (extChartAt I α).left_inv hp_ext_α
  have hsymm_β : (extChartAt I β).symm Tx = p := by
    rw [hTx_def, hx_def]
    exact chartTransitionMap_extChartAt_symm (I := I) α β hp_α hp_β
  set K : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun l c => chartTransitionJacobianEntry (I := I) β α Tx l c with hK
  set J : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a r => chartTransitionJacobianEntry (I := I) α β x a r with hJ
  set Gbinv : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun c d => chartInvGramMatrix (I := I) g β p c d with hGbinv
  set Gb : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a b => chartGramOnE (I := I) g β a b Tx with hGb
  set S : Fin (Module.finrank ℝ E) → ℝ :=
    fun l => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) x +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i) x -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) x with hS
  set Sbar : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ :=
    fun a b d => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) g β d b) Tx +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (chartGramOnE (I := I) g β d a) Tx -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartGramOnE (I := I) g β a b) Tx with hSbar
  set dJ : Fin (Module.finrank ℝ E) → ℝ :=
    fun c => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
      (fun z => chartTransitionJacobianEntry (I := I) α β z c j) x with hdJ
  have hGammaBar : ∀ a b c : Fin (Module.finrank ℝ E),
      chartChristoffel (I := I) g β a b c Tx =
        (1 / 2 : ℝ) * ∑ d, Gbinv c d * Sbar a b d := by
    intro a b c
    rw [chartChristoffel_def, hsymm_β]
  have hDiag : ∀ c b : Fin (Module.finrank ℝ E),
      ∑ d, Gbinv c d * Gb d b = (if c = b then (1 : ℝ) else 0) := by
    intro c b
    have h := chartInvGramBeta_mul_chartGramOnE_diag (I := I) g α β hp_α hp_β c b
    simpa [hGbinv, hGb, hx_def, hTx_def] using h
  have hRaw : ∀ d : Fin (Module.finrank ℝ E),
      ∑ l, K l d * S l =
        (∑ a, ∑ b, Sbar a b d * J a i * J b j)
          + 2 * ∑ b, Gb d b *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (fun z => chartTransitionJacobianEntry (I := I) α β z b j) x := by
    intro d
    have h := chartChristoffelNumerator_transitionIdentity (I := I) g α β hp_α hp_β i j d
    rw [hK, hS]
    rw [show (∑ l, chartTransitionJacobianEntry (I := I) β α Tx l d *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) x +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i) x -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) x)) =
        ∑ l, chartTransitionJacobianEntry (I := I) β α
            (chartTransitionMap (I := I) α β (extChartAt I α p)) l d *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (chartGramOnE (I := I) g α l j) (extChartAt I α p) +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (chartGramOnE (I := I) g α l i) (extChartAt I α p) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
              (chartGramOnE (I := I) g α i j) (extChartAt I α p)) from rfl]
    rw [h, hSbar, hGb]
  have hMaster : ∀ c : Fin (Module.finrank ℝ E),
      (1 / 2 : ℝ) * ∑ d, Gbinv c d * (∑ l, K l d * S l) =
        (∑ a, ∑ b, chartChristoffel (I := I) g β a b c Tx * J a i * J b j)
          + dJ c := by
    intro c
    rw [Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) =>
      congrArg (fun t => Gbinv c d * t) (hRaw d))]
    rw [show (∑ d, Gbinv c d * ((∑ a, ∑ b, Sbar a b d * J a i * J b j)
          + 2 * ∑ b, Gb d b *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (fun z => chartTransitionJacobianEntry (I := I) α β z b j) x)) =
        (∑ d, Gbinv c d * (∑ a, ∑ b, Sbar a b d * J a i * J b j))
          + (∑ d, Gbinv c d * (2 * ∑ b, Gb d b *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (fun z => chartTransitionJacobianEntry (I := I) α β z b j) x)) from by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_; intro d _; ring]
    rw [mul_add]
    congr 1
    · have hLHS : (1 / 2 : ℝ) * ∑ d, Gbinv c d * (∑ a, ∑ b, Sbar a b d * J a i * J b j) =
          ∑ d, ∑ a, ∑ b, (1 / 2 : ℝ) * (Gbinv c d * Sbar a b d * J a i * J b j) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_; intro d _
        refine Finset.sum_congr rfl ?_; intro a _
        refine Finset.sum_congr rfl ?_; intro b _
        ring
      have hRHS : (∑ a, ∑ b, chartChristoffel (I := I) g β a b c Tx * J a i * J b j) =
          ∑ a, ∑ b, ∑ d, (1 / 2 : ℝ) * (Gbinv c d * Sbar a b d * J a i * J b j) := by
        refine Finset.sum_congr rfl ?_; intro a _
        refine Finset.sum_congr rfl ?_; intro b _
        rw [hGammaBar a b c]
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_; intro d _
        ring
      rw [hLHS, hRHS]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_; intro a _
      rw [Finset.sum_comm]
    · rw [hdJ]
      rw [show (∑ d, Gbinv c d * (2 * ∑ b, Gb d b *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun z => chartTransitionJacobianEntry (I := I) α β z b j) x)) =
          2 * ∑ b, (∑ d, Gbinv c d * Gb d b) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun z => chartTransitionJacobianEntry (I := I) α β z b j) x from by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_; intro b _
        refine Finset.sum_congr rfl ?_; intro d _
        ring]
      rw [Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) =>
        show (∑ d, Gbinv c d * Gb d b) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun z => chartTransitionJacobianEntry (I := I) α β z b j) x =
          (if c = b then DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun z => chartTransitionJacobianEntry (I := I) α β z b j) x else 0) from by
          rw [hDiag c b]
          by_cases h : c = b
          · rw [ite_eq_left h, ite_eq_left h, one_mul]
          · rw [ite_eq_right h, ite_eq_right h, zero_mul])]
      rw [Finset.sum_ite_eq Finset.univ c
        (fun b => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (fun z => chartTransitionJacobianEntry (I := I) α β z b j) x)]
      rw [ite_eq_left (Finset.mem_univ c)]
      ring
  rw [chartChristoffel_def, hsymm_α]
  rw [show ((1 / 2 : ℝ) * ∑ l, chartInvGramMatrix (I := I) g α p k l *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) x +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i) x -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) x)) =
      ∑ c, K k c * ((1 / 2 : ℝ) * ∑ d, Gbinv c d * (∑ l, K l d * S l)) from by
    rw [Finset.mul_sum]
    have hExpand : ∀ l, (1 / 2 : ℝ) * (chartInvGramMatrix (I := I) g α p k l * S l) =
        ∑ c, ∑ d, (1 / 2 : ℝ) * (K k c * (K l d * Gbinv c d)) * S l := by
      intro l
      rw [chartInvGramMatrix_eq_sum_chartTransition (I := I) g α β hp_α hp_β k l]
      rw [← hx_def, ← hTx_def]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_; intro c _
      refine Finset.sum_congr rfl ?_; intro d _
      rw [hK, hGbinv]
      ring
    rw [show (∑ l, (1 / 2 : ℝ) * (chartInvGramMatrix (I := I) g α p k l *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) x +
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i) x -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) x))) =
          ∑ l, ∑ c, ∑ d, (1 / 2 : ℝ) * (K k c * (K l d * Gbinv c d)) * S l from by
      refine Finset.sum_congr rfl ?_; intro l _
      rw [show chartInvGramMatrix (I := I) g α p k l *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) x +
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g α l i) x -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) x) =
          chartInvGramMatrix (I := I) g α p k l * S l from rfl]
      rw [hExpand l]]
    rw [show (∑ c, K k c * ((1 / 2 : ℝ) * ∑ d, Gbinv c d * (∑ l, K l d * S l))) =
          ∑ c, ∑ d, ∑ l, (1 / 2 : ℝ) * (K k c * (K l d * Gbinv c d)) * S l from by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_; intro c _
      refine Finset.sum_congr rfl ?_; intro d _
      refine Finset.sum_congr rfl ?_; intro l _
      ring]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_; intro c _
    rw [Finset.sum_comm]]
  rw [Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) =>
    congrArg (fun t => K k c * t) (hMaster c))]
  rw [show (∑ c, K k c *
        ((∑ a, ∑ b, chartChristoffel (I := I) g β a b c Tx * J a i * J b j) + dJ c)) =
      (∑ c, K k c * (∑ a, ∑ b, chartChristoffel (I := I) g β a b c Tx * J a i * J b j))
        + (∑ c, K k c * dJ c) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_; intro c _; ring]

lemma chartCoord_chartChristoffelContraction
    (g : SmoothRiemannianMetric I M) (α : M) (v w y : E)
    (l : Fin (Module.finrank ℝ E)) :
    chartCoord (E := E) l
        (chartChristoffelContraction (I := I) g α v w y) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g α i j l y *
          chartCoord (E := E) i v * chartCoord (E := E) j w := by
  classical
  rw [chartChristoffelContraction_def, chartCoord, map_sum, Finsupp.finsetSum_apply]
  have hbasis : ∀ k : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) l = if k = l then 1 else 0 :=
    fun k => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr_self_apply k l
  calc
    ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          ((∑ i, ∑ j, chartChristoffel (I := I) g α i j k y *
            chartCoord (E := E) i v * chartCoord (E := E) j w) •
            DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)) l
      = ∑ k : Fin (Module.finrank ℝ E),
          (∑ i, ∑ j, chartChristoffel (I := I) g α i j k y *
            chartCoord (E := E) i v * chartCoord (E := E) j w) *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k) l) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α i j l y *
            chartCoord (E := E) i v * chartCoord (E := E) j w := by
        rw [Finset.sum_eq_single l]
        · rw [hbasis l]; simp
        · intro k _ hkl; rw [hbasis k, ite_eq_right hkl]; ring
        · intro hl; exact absurd (Finset.mem_univ l) hl

private lemma sum5_reorder {n : ℕ}
    (F : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ c, ∑ a, ∑ b, ∑ i, ∑ j, F c a b i j) =
      ∑ i, ∑ j, ∑ c, ∑ a, ∑ b, F c a b i j := by
  classical
  have hi : (∑ c, ∑ a, ∑ b, ∑ i, ∑ j, F c a b i j)
      = ∑ i, ∑ c, ∑ a, ∑ b, ∑ j, F c a b i j := by
    have s1 : (∑ c, ∑ a, ∑ b, ∑ i, ∑ j, F c a b i j)
        = ∑ c, ∑ a, ∑ i, ∑ b, ∑ j, F c a b i j := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
    have s2 : (∑ c, ∑ a, ∑ i, ∑ b, ∑ j, F c a b i j)
        = ∑ c, ∑ i, ∑ a, ∑ b, ∑ j, F c a b i j := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.sum_comm]
    have s3 : (∑ c, ∑ i, ∑ a, ∑ b, ∑ j, F c a b i j)
        = ∑ i, ∑ c, ∑ a, ∑ b, ∑ j, F c a b i j := by
      rw [Finset.sum_comm]
    rw [s1, s2, s3]
  rw [hi]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have t1 : (∑ c, ∑ a, ∑ b, ∑ j, F c a b i j)
      = ∑ c, ∑ a, ∑ j, ∑ b, F c a b i j := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
  have t2 : (∑ c, ∑ a, ∑ j, ∑ b, F c a b i j)
      = ∑ c, ∑ j, ∑ a, ∑ b, F c a b i j := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_comm]
  have t3 : (∑ c, ∑ j, ∑ a, ∑ b, F c a b i j)
      = ∑ j, ∑ c, ∑ a, ∑ b, F c a b i j := by
    rw [Finset.sum_comm]
  rw [t1, t2, t3]

private lemma sum3_reorder {n : ℕ} (F : Fin n → Fin n → Fin n → ℝ) :
    (∑ c, ∑ i, ∑ j, F c i j) = ∑ i, ∑ j, ∑ c, F c i j := by
  classical
  have hi : (∑ c, ∑ i, ∑ j, F c i j) = ∑ i, ∑ c, ∑ j, F c i j := by
    rw [Finset.sum_comm]
  rw [hi]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

private lemma chartTransitionContractionReorderMain
    {n : ℕ} (K : Fin n → ℝ) (Γ : Fin n → Fin n → Fin n → ℝ)
    (J : Fin n → Fin n → ℝ) (vi wj : Fin n → ℝ) :
    (∑ c, K c *
        (∑ a, ∑ b, Γ a b c *
          (∑ i, J a i * vi i) * (∑ j, J b j * wj j))) =
      ∑ i, ∑ j, (∑ c, K c *
        (∑ a, ∑ b, Γ a b c * J a i * J b j)) * vi i * wj j := by
  classical
  have hLHS : (∑ c, K c *
        (∑ a, ∑ b, Γ a b c *
          (∑ i, J a i * vi i) * (∑ j, J b j * wj j))) =
      ∑ c, ∑ a, ∑ b, ∑ i, ∑ j,
        K c * (Γ a b c * (J a i * vi i) * (J b j * wj j)) := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [mul_assoc (Γ a b c), Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hRHS : (∑ i, ∑ j, (∑ c, K c *
        (∑ a, ∑ b, Γ a b c * J a i * J b j)) * vi i * wj j) =
      ∑ i, ∑ j, ∑ c, ∑ a, ∑ b,
        K c * (Γ a b c * (J a i * vi i) * (J b j * wj j)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  rw [hLHS, hRHS]
  exact sum5_reorder
    (fun c a b i j => K c * (Γ a b c * (J a i * vi i) * (J b j * wj j)))

private lemma chartTransitionContractionReorderCorrection
    {n : ℕ} (K : Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    (vi wj : Fin n → ℝ) :
    (∑ c, K c *
        (∑ i, ∑ j, D c i j * vi i * wj j)) =
      ∑ i, ∑ j, (∑ c, K c * D c i j) * vi i * wj j := by
  classical
  have hLHS : (∑ c, K c *
        (∑ i, ∑ j, D c i j * vi i * wj j)) =
      ∑ c, ∑ i, ∑ j, K c * (D c i j * vi i * wj j) := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
  have hRHS : (∑ i, ∑ j, (∑ c, K c * D c i j) * vi i * wj j) =
      ∑ i, ∑ j, ∑ c, K c * (D c i j * vi i * wj j) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  rw [hLHS, hRHS]
  exact sum3_reorder (fun c i j => K c * (D c i j * vi i * wj j))

theorem chartChristoffelContraction_transform [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (v w : E) :
    chartChristoffelContraction (I := I) g α v w (extChartAt I α p) =
      chartTransitionAt (I := I) β α
          (chartTransitionMap (I := I) α β (extChartAt I α p))
          (chartChristoffelContraction (I := I) g β
            (chartTransitionAt (I := I) α β (extChartAt I α p) v)
            (chartTransitionAt (I := I) α β (extChartAt I α p) w)
            (chartTransitionMap (I := I) α β (extChartAt I α p)))
        + chartTransitionSecondDerivCorrection (I := I) α β v w
            (extChartAt I α p) := by
  classical
  set x := extChartAt I α p with hx_def
  set Tx := chartTransitionMap (I := I) α β x with hTx_def
  set Jv := chartTransitionAt (I := I) α β x v with hJv
  set Jw := chartTransitionAt (I := I) α β x w with hJw
  refine (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).ext_elem (fun l => ?_)
  change chartCoord (E := E) l
      (chartChristoffelContraction (I := I) g α v w x) =
    chartCoord (E := E) l
      (chartTransitionAt (I := I) β α Tx
          (chartChristoffelContraction (I := I) g β Jv Jw Tx)
        + chartTransitionSecondDerivCorrection (I := I) α β v w x)
  rw [chartCoord_chartChristoffelContraction (I := I) g α v w x l]
  have hcoord_add : ∀ a b : E,
      chartCoord (E := E) l (a + b) =
        chartCoord (E := E) l a + chartCoord (E := E) l b := by
    intro a b; simp [chartCoord, map_add]
  rw [hcoord_add]
  rw [chartCoord_chartTransitionAt (I := I) β α Tx
    (chartChristoffelContraction (I := I) g β Jv Jw Tx) l]
  have hcorr : chartCoord (E := E) l
      (chartTransitionSecondDerivCorrection (I := I) α β v w x) =
      ∑ c : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) β α Tx l c *
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun z => chartTransitionJacobianEntry (I := I) α β z c j) x *
              chartCoord (E := E) i v * chartCoord (E := E) j w) := by
    rw [chartTransitionSecondDerivCorrection_def, chartCoord, map_sum,
      Finsupp.finsetSum_apply]
    rw [← hTx_def]
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr_self_apply l l, ite_eq_left rfl, mul_one]
    · intro k _ hkl
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr_self_apply k l, ite_eq_right hkl, mul_zero]
  rw [hcorr]
  have hinner : ∀ c : Fin (Module.finrank ℝ E),
      chartCoord (E := E) c
          (chartChristoffelContraction (I := I) g β Jv Jw Tx) =
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g β a b c Tx *
            (∑ i, chartTransitionJacobianEntry (I := I) α β x a i *
              chartCoord (E := E) i v) *
            (∑ j, chartTransitionJacobianEntry (I := I) α β x b j *
              chartCoord (E := E) j w) := by
    intro c
    rw [chartCoord_chartChristoffelContraction (I := I) g β Jv Jw Tx c]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hJv, hJw,
      chartCoord_chartTransitionAt (I := I) α β x v a,
      chartCoord_chartTransitionAt (I := I) α β x w b]
  rw [Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) =>
    congrArg (fun t => chartTransitionJacobianEntry (I := I) β α Tx l c * t)
      (hinner c))]
  have htrans : ∀ i j : Fin (Module.finrank ℝ E),
      chartChristoffel (I := I) g α i j l x =
        (∑ c, chartTransitionJacobianEntry (I := I) β α Tx l c *
          (∑ a, ∑ b, chartChristoffel (I := I) g β a b c Tx *
            chartTransitionJacobianEntry (I := I) α β x a i *
            chartTransitionJacobianEntry (I := I) α β x b j)) +
        (∑ c, chartTransitionJacobianEntry (I := I) β α Tx l c *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun z => chartTransitionJacobianEntry (I := I) α β z c j) x) := by
    intro i j
    rw [hx_def, hTx_def]
    exact chartChristoffel_transform (I := I) g α β hp_α hp_β i j l
  calc
    (∑ i, ∑ j, chartChristoffel (I := I) g α i j l x *
        chartCoord (E := E) i v * chartCoord (E := E) j w)
      = ∑ i, ∑ j,
          (((∑ c, chartTransitionJacobianEntry (I := I) β α Tx l c *
            (∑ a, ∑ b, chartChristoffel (I := I) g β a b c Tx *
              chartTransitionJacobianEntry (I := I) α β x a i *
              chartTransitionJacobianEntry (I := I) α β x b j)) +
          (∑ c, chartTransitionJacobianEntry (I := I) β α Tx l c *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun z => chartTransitionJacobianEntry (I := I) α β z c j) x))
            * chartCoord (E := E) i v * chartCoord (E := E) j w) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [htrans i j]
    _ = (∑ c, chartTransitionJacobianEntry (I := I) β α Tx l c *
            (∑ a, ∑ b, chartChristoffel (I := I) g β a b c Tx *
              (∑ i, chartTransitionJacobianEntry (I := I) α β x a i *
                chartCoord (E := E) i v) *
              (∑ j, chartTransitionJacobianEntry (I := I) α β x b j *
                chartCoord (E := E) j w)))
        + (∑ c, chartTransitionJacobianEntry (I := I) β α Tx l c *
            (∑ i, ∑ j,
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (fun z => chartTransitionJacobianEntry (I := I) α β z c j) x *
                chartCoord (E := E) i v * chartCoord (E := E) j w)) := by
        rw [chartTransitionContractionReorderMain
              (fun c => chartTransitionJacobianEntry (I := I) β α Tx l c)
              (fun a b c => chartChristoffel (I := I) g β a b c Tx)
              (fun a i => chartTransitionJacobianEntry (I := I) α β x a i)
              (fun i => chartCoord (E := E) i v)
              (fun j => chartCoord (E := E) j w)]
        rw [chartTransitionContractionReorderCorrection
              (fun c => chartTransitionJacobianEntry (I := I) β α Tx l c)
              (fun c i j => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (fun z => chartTransitionJacobianEntry (I := I) α β z c j) x)
              (fun i => chartCoord (E := E) i v)
              (fun j => chartCoord (E := E) j w)]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring

omit [IsManifold I ∞ M] in
lemma fderiv_chartTransitionJacobianEntry_eq_sum_partialDeriv
    (α β : M) (a i : Fin (Module.finrank ℝ E)) (y v : E) :
    fderiv ℝ (fun z => chartTransitionJacobianEntry (I := I) α β z a i) y v =
      ∑ k : Fin (Module.finrank ℝ E),
        chartCoord (E := E) k v *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (fun z => chartTransitionJacobianEntry (I := I) α β z a i) y := by
  classical
  have hv : v = ∑ k : Fin (Module.finrank ℝ E),
      chartCoord (E := E) k v • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k := by
    conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr v]
    rfl
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, smul_eq_mul]
  rfl

theorem chartTransitionJacobianEntry_comp_hasDerivAt [I.Boundaryless]
    (α β : M) (a i : Fin (Module.finrank ℝ E))
    {cE : ℝ → E} {cE' : ℝ → E} {t : ℝ}
    (hc : HasDerivAt cE (cE' t) t)
    (hmem : cE t ∈ chartTransitionSource (I := I) α β) :
    HasDerivAt (fun s => chartTransitionJacobianEntry (I := I) α β (cE s) a i)
      (∑ k : Fin (Module.finrank ℝ E),
        chartCoord (E := E) k (cE' t) *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (fun z => chartTransitionJacobianEntry (I := I) α β z a i) (cE t)) t := by
  classical
  have hdiff : DifferentiableAt ℝ
      (fun z => chartTransitionJacobianEntry (I := I) α β z a i) (cE t) :=
    chartTransitionJacobianEntry_differentiableAt (I := I) α β a i hmem
  have hchain : HasDerivAt
      (fun s => chartTransitionJacobianEntry (I := I) α β (cE s) a i)
      (fderiv ℝ (fun z => chartTransitionJacobianEntry (I := I) α β z a i) (cE t)
        (cE' t)) t :=
    hdiff.hasFDerivAt.comp_hasDerivAt t hc
  rw [fderiv_chartTransitionJacobianEntry_eq_sum_partialDeriv (I := I) α β a i] at hchain
  exact hchain

theorem chartCoord_chartTransitionAt_comp_hasDerivAt [I.Boundaryless]
    (α β : M) (a : Fin (Module.finrank ℝ E)) (v : E)
    {cE : ℝ → E} {cE' : ℝ → E} {t : ℝ}
    (hc : HasDerivAt cE (cE' t) t)
    (hmem : cE t ∈ chartTransitionSource (I := I) α β) :
    HasDerivAt
      (fun s => chartCoord (E := E) a (chartTransitionAt (I := I) α β (cE s) v))
      (∑ i : Fin (Module.finrank ℝ E),
        (∑ k : Fin (Module.finrank ℝ E),
          chartCoord (E := E) k (cE' t) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
              (fun z => chartTransitionJacobianEntry (I := I) α β z a i) (cE t)) *
          chartCoord (E := E) i v) t := by
  classical
  have hfun : (fun s => chartCoord (E := E) a
        (chartTransitionAt (I := I) α β (cE s) v)) =
      (fun s => ∑ i : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) α β (cE s) a i *
          chartCoord (E := E) i v) := by
    funext s
    rw [chartCoord_chartTransitionAt (I := I) α β (cE s) v a]
  rw [hfun]
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  have hJ : HasDerivAt (fun s => chartTransitionJacobianEntry (I := I) α β (cE s) a i)
      (∑ k : Fin (Module.finrank ℝ E),
        chartCoord (E := E) k (cE' t) *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (fun z => chartTransitionJacobianEntry (I := I) α β z a i) (cE t)) t :=
    chartTransitionJacobianEntry_comp_hasDerivAt (I := I) α β a i hc hmem
  simpa using hJ.mul_const (chartCoord (E := E) i v)

lemma chartCoord_fderiv_chartTransitionAt [I.Boundaryless]
    (α β : M) {x : E} (hx : x ∈ chartTransitionSource (I := I) α β)
    (a : Fin (Module.finrank ℝ E)) (v w : E) :
    chartCoord (E := E) a
        ((fderiv ℝ (fun z => chartTransitionAt (I := I) α β z) x v) w) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (fun z => chartTransitionJacobianEntry (I := I) α β z a j) x *
          chartCoord (E := E) i v * chartCoord (E := E) j w := by
  classical
  set A : E → (E →L[ℝ] E) := fun z => chartTransitionAt (I := I) α β z with hA
  have hcA : DifferentiableAt ℝ A x := by
    have h_open : IsOpen (chartTransitionSource (I := I) α β) :=
      chartTransitionSource_isOpen (I := I) α β
    have hcd : ContDiffOn ℝ ∞
        (fun z => (chartTransitionAt (I := I) α β z : E →L[ℝ] E))
        (chartTransitionSource (I := I) α β) :=
      chartTransitionAt_smooth (I := I) α β
    exact (hcd.contDiffAt (h_open.mem_nhds hx)).differentiableAt (by simp)
  set coordCLM : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord a) with hcoordCLM
  set eval : (E →L[ℝ] E) →L[ℝ] ℝ :=
    coordCLM.comp (ContinuousLinearMap.apply ℝ E w) with heval
  have hstep1 :
      chartCoord (E := E) a ((fderiv ℝ A x v) w) = eval (fderiv ℝ A x v) := by
    rw [heval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      hcoordCLM]
    simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    rfl
  have hstep2 : eval (fderiv ℝ A x v) = fderiv ℝ (fun z => eval (A z)) x v := by
    have hcomp_hasD : HasFDerivAt (fun z => eval (A z))
        (eval.comp (fderiv ℝ A x)) x :=
      eval.hasFDerivAt.comp x hcA.hasFDerivAt
    rw [hcomp_hasD.fderiv]
    rfl
  have heval_eq : (fun z => eval (A z)) =
      (fun z => ∑ j : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) α β z a j * chartCoord (E := E) j w) := by
    funext z
    rw [heval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hA,
      hcoordCLM]
    simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    change chartCoord (E := E) a (chartTransitionAt (I := I) α β z w) = _
    exact chartCoord_chartTransitionAt (I := I) α β z w a
  rw [hstep1, hstep2, heval_eq]
  have hsum_fderiv :
      fderiv ℝ (fun z => ∑ j : Fin (Module.finrank ℝ E),
          chartTransitionJacobianEntry (I := I) α β z a j * chartCoord (E := E) j w) x v =
        ∑ j : Fin (Module.finrank ℝ E),
          fderiv ℝ (fun z => chartTransitionJacobianEntry (I := I) α β z a j *
            chartCoord (E := E) j w) x v := by
    have hdiff : ∀ j : Fin (Module.finrank ℝ E),
        DifferentiableAt ℝ (fun z => chartTransitionJacobianEntry (I := I) α β z a j *
          chartCoord (E := E) j w) x := by
      intro j
      exact (chartTransitionJacobianEntry_differentiableAt (I := I) α β a j hx).mul_const _
    rw [fderiv_fun_sum (fun j _ => hdiff j)]
    rw [sum_apply]
  rw [hsum_fderiv]
  have hLHS_expand :
      (∑ j : Fin (Module.finrank ℝ E),
          fderiv ℝ (fun z => chartTransitionJacobianEntry (I := I) α β z a j *
            chartCoord (E := E) j w) x v) =
        ∑ j : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun z => chartTransitionJacobianEntry (I := I) α β z a j) x *
            chartCoord (E := E) i v * chartCoord (E := E) j w := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [fderiv_mul_const (chartTransitionJacobianEntry_differentiableAt (I := I) α β a j hx) _]
    rw [smul_apply, smul_eq_mul]
    rw [fderiv_chartTransitionJacobianEntry_eq_sum_partialDeriv (I := I) α β a j x v]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hLHS_expand]
  rw [Finset.sum_comm]

lemma fderiv_chartTransitionAt_apply_eq_pushCorrection [I.Boundaryless]
    (α β : M) {x : E} (hx : x ∈ chartTransitionSource (I := I) α β) (v w : E) :
    (fderiv ℝ (fun z => chartTransitionAt (I := I) α β z) x v) w =
      chartTransitionAt (I := I) α β x
        (chartTransitionSecondDerivCorrection (I := I) α β v w x) := by
  classical
  refine (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).ext_elem (fun a => ?_)
  change chartCoord (E := E) a
      ((fderiv ℝ (fun z => chartTransitionAt (I := I) α β z) x v) w) =
    chartCoord (E := E) a
      (chartTransitionAt (I := I) α β x
        (chartTransitionSecondDerivCorrection (I := I) α β v w x))
  rw [chartCoord_fderiv_chartTransitionAt (I := I) α β hx a v w]
  rw [chartCoord_chartTransitionAt (I := I) α β x
    (chartTransitionSecondDerivCorrection (I := I) α β v w x) a]
  have hcorrCoord : ∀ c : Fin (Module.finrank ℝ E),
      chartCoord (E := E) c
          (chartTransitionSecondDerivCorrection (I := I) α β v w x) =
        ∑ d : Fin (Module.finrank ℝ E),
          chartTransitionJacobianEntry (I := I) β α
            (chartTransitionMap (I := I) α β x) c d *
            (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (fun z => chartTransitionJacobianEntry (I := I) α β z d j) x *
                chartCoord (E := E) i v * chartCoord (E := E) j w) := by
    intro c
    rw [chartTransitionSecondDerivCorrection_def, chartCoord, map_sum,
      Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr_self_apply c c, ite_eq_left rfl, mul_one]
    · intro k _ hkc
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr_self_apply k c, ite_eq_right hkc, mul_zero]
  rw [Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) =>
    congrArg (fun t => chartTransitionJacobianEntry (I := I) α β x a c * t) (hcorrCoord c))]
  set D : Fin (Module.finrank ℝ E) → ℝ := fun d =>
    ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (fun z => chartTransitionJacobianEntry (I := I) α β z d j) x *
        chartCoord (E := E) i v * chartCoord (E := E) j w with hD_def
  symm
  calc
    (∑ c : Fin (Module.finrank ℝ E),
        chartTransitionJacobianEntry (I := I) α β x a c *
          (∑ d : Fin (Module.finrank ℝ E),
            chartTransitionJacobianEntry (I := I) β α
              (chartTransitionMap (I := I) α β x) c d * D d))
        = ∑ d : Fin (Module.finrank ℝ E),
            (∑ c : Fin (Module.finrank ℝ E),
              chartTransitionJacobianEntry (I := I) α β x a c *
                chartTransitionJacobianEntry (I := I) β α
                  (chartTransitionMap (I := I) α β x) c d) * D d := by
          rw [show (∑ c : Fin (Module.finrank ℝ E),
                chartTransitionJacobianEntry (I := I) α β x a c *
                  (∑ d : Fin (Module.finrank ℝ E),
                    chartTransitionJacobianEntry (I := I) β α
                      (chartTransitionMap (I := I) α β x) c d * D d)) =
              ∑ c : Fin (Module.finrank ℝ E), ∑ d : Fin (Module.finrank ℝ E),
                chartTransitionJacobianEntry (I := I) α β x a c *
                  (chartTransitionJacobianEntry (I := I) β α
                    (chartTransitionMap (I := I) α β x) c d * D d) from by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [Finset.mul_sum]]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          ring
    _ = ∑ d : Fin (Module.finrank ℝ E),
            (if a = d then (1 : ℝ) else 0) * D d := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [chartTransitionJacobianEntry_reverse_mul_sum (I := I) α β hx a d]
    _ = D a := by
          rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
          · rw [ite_eq_left rfl, one_mul]
          · intro k _ hka
            rw [ite_eq_right (fun h => hka h.symm), zero_mul]

end Geodesic
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricCompatibility/Chart/Transition.lean ======

-- ====== begin DifferentialGeometry/Bundle/VelocityLift.lean ======
section


open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

noncomputable def velocityLift (γ : 𝕜 → M) (t : 𝕜) : TangentBundle I M :=
  tangentMap 𝓘(𝕜, 𝕜) I γ ⟨t, (1 : 𝕜)⟩

@[simp] theorem velocityLift_proj (γ : 𝕜 → M) (t : 𝕜) :
    (velocityLift (I := I) γ t).proj = γ t := rfl

@[simp] theorem velocityLift_snd (γ : 𝕜 → M) (t : 𝕜) :
    (velocityLift (I := I) γ t).snd = mfderiv 𝓘(𝕜, 𝕜) I γ t (1 : 𝕜) := rfl

theorem velocityLift_eq_tangentMap (γ : 𝕜 → M) (t : 𝕜) :
    velocityLift (I := I) γ t = tangentMap 𝓘(𝕜, 𝕜) I γ ⟨t, (1 : 𝕜)⟩ := rfl

variable [IsManifold I 1 M] {m n : ℕ∞ω}

theorem _root_.ContMDiffAt.velocityLift {γ : 𝕜 → M} {t : 𝕜}
    (hγ : ContMDiffAt 𝓘(𝕜, 𝕜) I n γ t) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜) I.tangent m (velocityLift (I := I) γ) t := by
  have hv : ContMDiffAt 𝓘(𝕜, 𝕜) (𝓘(𝕜, 𝕜)).tangent m
      (fun s : 𝕜 => (⟨s, (1 : 𝕜)⟩ : TangentBundle 𝓘(𝕜, 𝕜) 𝕜)) t := by
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa using (contMDiffAt_const (I := 𝓘(𝕜, 𝕜)) (I' := 𝓘(𝕜, 𝕜))
      (n := m) (c := (1 : 𝕜)) (x := t))
  exact (hγ.mfderiv_const hmn).clm_apply_of_inCoordinates hv
    (hγ.of_le (le_self_add.trans hmn))

end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Bundle/VelocityLift.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/AlongCurve.lean ======
section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace AlongCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Geodesic

@[ext] structure SectionAlongCurve (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (_γ : ℝ → M) where
  toFun : ℝ → E

namespace SectionAlongCurve

variable {γ : ℝ → M}

def zero : SectionAlongCurve I M γ := ⟨fun _ => 0⟩

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma zero_toFun (t : ℝ) : (zero : SectionAlongCurve I M γ).toFun t = 0 := rfl

def add (X Y : SectionAlongCurve I M γ) : SectionAlongCurve I M γ :=
  ⟨fun t => X.toFun t + Y.toFun t⟩

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma add_toFun (X Y : SectionAlongCurve I M γ) (t : ℝ) :
    (add X Y).toFun t = X.toFun t + Y.toFun t := rfl

def neg (X : SectionAlongCurve I M γ) : SectionAlongCurve I M γ :=
  ⟨fun t => - X.toFun t⟩

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma neg_toFun (X : SectionAlongCurve I M γ) (t : ℝ) :
    (neg X).toFun t = - X.toFun t := rfl

def sub (X Y : SectionAlongCurve I M γ) : SectionAlongCurve I M γ :=
  ⟨fun t => X.toFun t - Y.toFun t⟩

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma sub_toFun (X Y : SectionAlongCurve I M γ) (t : ℝ) :
    (sub X Y).toFun t = X.toFun t - Y.toFun t := rfl

def smul (a : ℝ) (X : SectionAlongCurve I M γ) : SectionAlongCurve I M γ :=
  ⟨fun t => a • X.toFun t⟩

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma smul_toFun (a : ℝ) (X : SectionAlongCurve I M γ) (t : ℝ) :
    (smul a X).toFun t = a • X.toFun t := rfl

omit [Module.Finite ℝ E] in
def smulFun (f : ℝ → ℝ) (X : SectionAlongCurve I M γ) : SectionAlongCurve I M γ :=
  ⟨fun t => f t • X.toFun t⟩

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma smulFun_toFun (f : ℝ → ℝ) (X : SectionAlongCurve I M γ) (t : ℝ) :
    (smulFun f X).toFun t = f t • X.toFun t := rfl

instance : CoeFun (SectionAlongCurve I M γ) (fun _ => ℝ → E) := ⟨toFun⟩

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma coe_zero : ((zero : SectionAlongCurve I M γ) : ℝ → E) = fun _ => 0 := rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma coe_add (X Y : SectionAlongCurve I M γ) :
    ((add X Y : SectionAlongCurve I M γ) : ℝ → E) = fun t => X.toFun t + Y.toFun t := rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma coe_smul (a : ℝ) (X : SectionAlongCurve I M γ) :
    ((smul a X : SectionAlongCurve I M γ) : ℝ → E) = fun t => a • X.toFun t := rfl

def ContMDiffOnInChart (n : WithTop ℕ∞) (X : SectionAlongCurve I M γ) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ n X.toFun s

def ContMDiffAtInChart (n : WithTop ℕ∞) (X : SectionAlongCurve I M γ) (t : ℝ) : Prop :=
  ContDiffAt ℝ n X.toFun t

def DifferentiableOnAlong (X : SectionAlongCurve I M γ) (s : Set ℝ) : Prop :=
  DifferentiableOn ℝ X.toFun s

def DifferentiableAtAlong (X : SectionAlongCurve I M γ) (t : ℝ) : Prop :=
  DifferentiableAt ℝ X.toFun t

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma contMDiffOnInChart_def (n : WithTop ℕ∞) (X : SectionAlongCurve I M γ) (s : Set ℝ) :
    ContMDiffOnInChart (I := I) (M := M) n X s = ContDiffOn ℝ n X.toFun s := rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma contMDiffAtInChart_def (n : WithTop ℕ∞) (X : SectionAlongCurve I M γ) (t : ℝ) :
    ContMDiffAtInChart (I := I) (M := M) n X t = ContDiffAt ℝ n X.toFun t := rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma zero_contMDiffOnInChart (n : WithTop ℕ∞) (s : Set ℝ) :
    ContMDiffOnInChart (I := I) (M := M) (γ := γ) n zero s := by
  unfold ContMDiffOnInChart
  exact contDiffOn_const

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma zero_contMDiffAtInChart (n : WithTop ℕ∞) (t : ℝ) :
    ContMDiffAtInChart (I := I) (M := M) (γ := γ) n zero t := by
  unfold ContMDiffAtInChart
  exact contDiffAt_const

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma add_contMDiffOnInChart {n : WithTop ℕ∞} {X Y : SectionAlongCurve I M γ} {s : Set ℝ}
    (hX : ContMDiffOnInChart (I := I) (M := M) n X s)
    (hY : ContMDiffOnInChart (I := I) (M := M) n Y s) :
    ContMDiffOnInChart (I := I) (M := M) n (add X Y) s := by
  unfold ContMDiffOnInChart at *
  exact hX.add hY

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma add_contMDiffAtInChart {n : WithTop ℕ∞} {X Y : SectionAlongCurve I M γ} {t : ℝ}
    (hX : ContMDiffAtInChart (I := I) (M := M) n X t)
    (hY : ContMDiffAtInChart (I := I) (M := M) n Y t) :
    ContMDiffAtInChart (I := I) (M := M) n (add X Y) t := by
  unfold ContMDiffAtInChart at *
  exact hX.add hY

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma neg_contMDiffOnInChart {n : WithTop ℕ∞} {X : SectionAlongCurve I M γ} {s : Set ℝ}
    (hX : ContMDiffOnInChart (I := I) (M := M) n X s) :
    ContMDiffOnInChart (I := I) (M := M) n (neg X) s := by
  unfold ContMDiffOnInChart at *
  exact hX.neg

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma sub_contMDiffOnInChart {n : WithTop ℕ∞} {X Y : SectionAlongCurve I M γ} {s : Set ℝ}
    (hX : ContMDiffOnInChart (I := I) (M := M) n X s)
    (hY : ContMDiffOnInChart (I := I) (M := M) n Y s) :
    ContMDiffOnInChart (I := I) (M := M) n (sub X Y) s := by
  unfold ContMDiffOnInChart at *
  exact hX.sub hY

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma smul_contMDiffOnInChart {n : WithTop ℕ∞} {a : ℝ} {X : SectionAlongCurve I M γ} {s : Set ℝ}
    (hX : ContMDiffOnInChart (I := I) (M := M) n X s) :
    ContMDiffOnInChart (I := I) (M := M) n (smul a X) s := by
  unfold ContMDiffOnInChart at *
  exact hX.const_smul a

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma smulFun_contMDiffOnInChart {n : WithTop ℕ∞} {f : ℝ → ℝ}
    {X : SectionAlongCurve I M γ} {s : Set ℝ}
    (hf : ContDiffOn ℝ n f s)
    (hX : ContMDiffOnInChart (I := I) (M := M) n X s) :
    ContMDiffOnInChart (I := I) (M := M) n (smulFun f X) s := by
  unfold ContMDiffOnInChart at *
  exact hf.smul hX

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma add_differentiableOnAlong {X Y : SectionAlongCurve I M γ} {s : Set ℝ}
    (hX : DifferentiableOnAlong (I := I) (M := M) X s)
    (hY : DifferentiableOnAlong (I := I) (M := M) Y s) :
    DifferentiableOnAlong (I := I) (M := M) (add X Y) s := by
  unfold DifferentiableOnAlong at *
  exact hX.add hY

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma smul_differentiableOnAlong {a : ℝ} {X : SectionAlongCurve I M γ} {s : Set ℝ}
    (hX : DifferentiableOnAlong (I := I) (M := M) X s) :
    DifferentiableOnAlong (I := I) (M := M) (smul a X) s := by
  unfold DifferentiableOnAlong at *
  exact hX.const_smul a

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma smulFun_differentiableOnAlong {f : ℝ → ℝ} {X : SectionAlongCurve I M γ} {s : Set ℝ}
    (hf : DifferentiableOn ℝ f s)
    (hX : DifferentiableOnAlong (I := I) (M := M) X s) :
    DifferentiableOnAlong (I := I) (M := M) (smulFun f X) s := by
  unfold DifferentiableOnAlong at *
  exact hf.smul hX

end SectionAlongCurve

def chartCurve (α : M) (γ : ℝ → M) : ℝ → E :=
  fun t => extChartAt I α (γ t)

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
@[simp] lemma chartCurve_def (α : M) (γ : ℝ → M) (t : ℝ) :
    chartCurve (I := I) α γ t = extChartAt I α (γ t) := rfl

def chartCovDerivAlong (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (X : ℝ → E) (t : ℝ) : E :=
  deriv X t +
    chartChristoffelContraction (I := I) g α
      (deriv (chartCurve (I := I) α γ) t) (X t)
      (chartCurve (I := I) α γ t)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartCovDerivAlong_def
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (X : ℝ → E) (t : ℝ) :
    chartCovDerivAlong (I := I) g α γ X t =
      deriv X t +
        chartChristoffelContraction (I := I) g α
          (deriv (chartCurve (I := I) α γ) t) (X t)
          (chartCurve (I := I) α γ t) := rfl

namespace ChartChristoffel

variable {g : SmoothRiemannianMetric I M} {α : M} {y : E}

omit [NeZero (Module.finrank ℝ E)] in
lemma contraction_add_right (v w₁ w₂ : E) :
    chartChristoffelContraction (I := I) g α v (w₁ + w₂) y =
      chartChristoffelContraction (I := I) g α v w₁ y +
        chartChristoffelContraction (I := I) g α v w₂ y := by
  classical
  unfold chartChristoffelContraction
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← add_smul]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show chartCoord (E := E) j (w₁ + w₂) =
      chartCoord (E := E) j w₁ + chartCoord (E := E) j w₂ from by
    unfold chartCoord; simp]
  ring

omit [NeZero (Module.finrank ℝ E)] in
lemma contraction_add_left (v₁ v₂ w : E) :
    chartChristoffelContraction (I := I) g α (v₁ + v₂) w y =
      chartChristoffelContraction (I := I) g α v₁ w y +
        chartChristoffelContraction (I := I) g α v₂ w y := by
  rw [chartChristoffelContraction_symm, contraction_add_right,
    chartChristoffelContraction_symm (v := v₁) (w := w),
    chartChristoffelContraction_symm (v := v₂) (w := w)]

omit [NeZero (Module.finrank ℝ E)] in
lemma contraction_smul_right (a : ℝ) (v w : E) :
    chartChristoffelContraction (I := I) g α v (a • w) y =
      a • chartChristoffelContraction (I := I) g α v w y := by
  classical
  unfold chartChristoffelContraction
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [smul_smul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [chartCoord_smul]
  ring

omit [NeZero (Module.finrank ℝ E)] in
lemma contraction_smul_left (a : ℝ) (v w : E) :
    chartChristoffelContraction (I := I) g α (a • v) w y =
      a • chartChristoffelContraction (I := I) g α v w y := by
  rw [chartChristoffelContraction_symm, contraction_smul_right,
    chartChristoffelContraction_symm (v := v) (w := w)]

omit [NeZero (Module.finrank ℝ E)] in
lemma contraction_zero_right (v : E) :
    chartChristoffelContraction (I := I) g α v (0 : E) y = 0 := by
  rw [chartChristoffelContraction_symm, chartChristoffelContraction_zero_left]

end ChartChristoffel

def chartChristoffelContractionRightCLM
    (g : SmoothRiemannianMetric I M) (α : M) (v : E) (y : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => chartChristoffelContraction (I := I) g α v w y
      map_add' := fun w₁ w₂ => ChartChristoffel.contraction_add_right v w₁ w₂
      map_smul' := fun a w => ChartChristoffel.contraction_smul_right a v w }

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartChristoffelContractionRightCLM_apply
    (g : SmoothRiemannianMetric I M) (α : M) (v : E) (y : E) (w : E) :
    chartChristoffelContractionRightCLM (I := I) g α v y w =
      chartChristoffelContraction (I := I) g α v w y := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma chartCovDerivAlong_eq_add_clm
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (X : ℝ → E) (t : ℝ) :
    chartCovDerivAlong (I := I) g α γ X t =
      deriv X t +
        chartChristoffelContractionRightCLM (I := I) g α
          (deriv (chartCurve (I := I) α γ) t)
          (chartCurve (I := I) α γ t) (X t) := rfl

def IsCovDerivAlongChart (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (uPrime : ℝ → E) (Y W : ℝ → E) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, HasDerivAt (chartCurve (I := I) α γ) (uPrime t) t) ∧
    ∀ t ∈ s, HasDerivAt Y
      (W t - chartChristoffelContraction (I := I) g α (uPrime t) (Y t)
          (chartCurve (I := I) α γ t)) t

omit [NeZero (Module.finrank ℝ E)] in
lemma IsCovDerivAlongChart.hasDerivAt_eq
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime Y W : ℝ → E} {s : Set ℝ}
    (h : IsCovDerivAlongChart (I := I) g α γ uPrime Y W s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt Y
      (W t - chartChristoffelContraction (I := I) g α (uPrime t) (Y t)
          (chartCurve (I := I) α γ t)) t :=
  h.2 t ht

omit [NeZero (Module.finrank ℝ E)] in
theorem IsCovDerivAlongChart.add
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime : ℝ → E}
    {Y₁ Y₂ W₁ W₂ : ℝ → E} {s : Set ℝ}
    (h₁ : IsCovDerivAlongChart (I := I) g α γ uPrime Y₁ W₁ s)
    (h₂ : IsCovDerivAlongChart (I := I) g α γ uPrime Y₂ W₂ s) :
    IsCovDerivAlongChart (I := I) g α γ uPrime
      (fun t => Y₁ t + Y₂ t) (fun t => W₁ t + W₂ t) s := by
  refine ⟨h₁.1, ?_⟩
  intro t ht
  have hY₁ := h₁.2 t ht
  have hY₂ := h₂.2 t ht
  have hadd := hY₁.add hY₂
  have hΓadd :
      chartChristoffelContraction (I := I) g α (uPrime t) (Y₁ t + Y₂ t)
          (chartCurve (I := I) α γ t)
        = chartChristoffelContraction (I := I) g α (uPrime t) (Y₁ t)
              (chartCurve (I := I) α γ t)
          + chartChristoffelContraction (I := I) g α (uPrime t) (Y₂ t)
              (chartCurve (I := I) α γ t) :=
    ChartChristoffel.contraction_add_right (uPrime t) (Y₁ t) (Y₂ t)
  convert hadd using 1
  rw [hΓadd]
  module

omit [NeZero (Module.finrank ℝ E)] in
theorem IsCovDerivAlongChart.smul
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime : ℝ → E}
    {Y W : ℝ → E} {s : Set ℝ}
    (h : IsCovDerivAlongChart (I := I) g α γ uPrime Y W s) (c : ℝ) :
    IsCovDerivAlongChart (I := I) g α γ uPrime
      (fun t => c • Y t) (fun t => c • W t) s := by
  refine ⟨h.1, ?_⟩
  intro t ht
  have hY := h.2 t ht
  have hcY := hY.const_smul c
  have hΓsmul :
      chartChristoffelContraction (I := I) g α (uPrime t) (c • Y t)
          (chartCurve (I := I) α γ t)
        = c • chartChristoffelContraction (I := I) g α (uPrime t) (Y t)
              (chartCurve (I := I) α γ t) :=
    ChartChristoffel.contraction_smul_right c (uPrime t) (Y t)
  convert hcY using 1
  rw [hΓsmul, smul_sub]

omit [NeZero (Module.finrank ℝ E)] in
theorem IsCovDerivAlongChart.neg
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime : ℝ → E}
    {Y W : ℝ → E} {s : Set ℝ}
    (h : IsCovDerivAlongChart (I := I) g α γ uPrime Y W s) :
    IsCovDerivAlongChart (I := I) g α γ uPrime
      (fun t => - Y t) (fun t => - W t) s := by
  have hsmul := IsCovDerivAlongChart.smul (h := h) (-1 : ℝ)
  have hYeq : (fun t : ℝ => (-1 : ℝ) • Y t) = (fun t : ℝ => - Y t) := by
    funext t; rw [neg_one_smul]
  have hWeq : (fun t : ℝ => (-1 : ℝ) • W t) = (fun t : ℝ => - W t) := by
    funext t; rw [neg_one_smul]
  rw [hYeq, hWeq] at hsmul
  exact hsmul

omit [NeZero (Module.finrank ℝ E)] in
theorem IsCovDerivAlongChart.zero
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M) (uPrime : ℝ → E) (s : Set ℝ)
    (hu : ∀ t ∈ s, HasDerivAt (chartCurve (I := I) α γ) (uPrime t) t) :
    IsCovDerivAlongChart (I := I) g α γ uPrime (fun _ => (0 : E)) (fun _ => (0 : E)) s := by
  refine ⟨hu, ?_⟩
  intro t _
  have hΓ0 : chartChristoffelContraction (I := I) g α (uPrime t) (0 : E)
        (chartCurve (I := I) α γ t) = 0 :=
    ChartChristoffel.contraction_zero_right (uPrime t)
  rw [hΓ0]; simpa using (hasDerivAt_const t (0 : E))

omit [NeZero (Module.finrank ℝ E)] in
theorem IsCovDerivAlongChart.smulFun
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime : ℝ → E}
    {Y W : ℝ → E} {s : Set ℝ}
    (h : IsCovDerivAlongChart (I := I) g α γ uPrime Y W s)
    {f : ℝ → ℝ} {fPrime : ℝ → ℝ}
    (hf : ∀ t ∈ s, HasDerivAt f (fPrime t) t) :
    IsCovDerivAlongChart (I := I) g α γ uPrime
      (fun t => f t • Y t)
      (fun t => fPrime t • Y t + f t • W t) s := by
  refine ⟨h.1, ?_⟩
  intro t ht
  have hY := h.2 t ht
  have hft := hf t ht
  have hfY := hft.smul hY
  have hΓsmul :
      chartChristoffelContraction (I := I) g α (uPrime t) (f t • Y t)
          (chartCurve (I := I) α γ t)
        = f t • chartChristoffelContraction (I := I) g α (uPrime t) (Y t)
              (chartCurve (I := I) α γ t) :=
    ChartChristoffel.contraction_smul_right (f t) (uPrime t) (Y t)
  convert hfY using 1
  rw [hΓsmul, smul_sub]
  module

def IsParallelChart (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (uPrime : ℝ → E) (Y : ℝ → E) (s : Set ℝ) : Prop :=
  IsCovDerivAlongChart (I := I) g α γ uPrime Y (fun _ => (0 : E)) s

omit [NeZero (Module.finrank ℝ E)] in
lemma IsParallelChart.hasDerivAt
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime Y : ℝ → E} {s : Set ℝ}
    (h : IsParallelChart (I := I) g α γ uPrime Y s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt Y
      (- chartChristoffelContraction (I := I) g α (uPrime t) (Y t)
          (chartCurve (I := I) α γ t)) t := by
  have := h.2 t ht
  simpa using this

omit [NeZero (Module.finrank ℝ E)] in
lemma IsParallelChart.chartCurve_hasDerivAt
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime Y : ℝ → E} {s : Set ℝ}
    (h : IsParallelChart (I := I) g α γ uPrime Y s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (chartCurve (I := I) α γ) (uPrime t) t :=
  h.1 t ht

omit [NeZero (Module.finrank ℝ E)] in
theorem IsParallelChart.smul
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime Y : ℝ → E} {s : Set ℝ}
    (h : IsParallelChart (I := I) g α γ uPrime Y s) (c : ℝ) :
    IsParallelChart (I := I) g α γ uPrime (fun t => c • Y t) s := by
  have hsmul := IsCovDerivAlongChart.smul (h := h) c
  have hzero : (fun t : ℝ => c • (0 : E)) = (fun _ : ℝ => (0 : E)) := by
    funext; simp
  rw [IsParallelChart]
  convert hsmul using 1
  exact hzero.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem IsParallelChart.add
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime Y₁ Y₂ : ℝ → E} {s : Set ℝ}
    (h₁ : IsParallelChart (I := I) g α γ uPrime Y₁ s)
    (h₂ : IsParallelChart (I := I) g α γ uPrime Y₂ s) :
    IsParallelChart (I := I) g α γ uPrime (fun t => Y₁ t + Y₂ t) s := by
  have hadd := IsCovDerivAlongChart.add h₁ h₂
  have hzero : (fun t : ℝ => (0 : E) + 0) = (fun _ : ℝ => (0 : E)) := by
    funext; simp
  rw [IsParallelChart]
  convert hadd using 1
  exact hzero.symm

def ParallelTransportLipschitzBound (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (uPrime : ℝ → E) (K : NNReal) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    ‖chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
        (chartCurve (I := I) α γ t)‖₊ ≤ K

omit [NeZero (Module.finrank ℝ E)] in
theorem IsParallelChart.unique_of_initial
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime Y₁ Y₂ : ℝ → E}
    {a b t₀ : ℝ} {K : NNReal}
    (h₁ : IsParallelChart (I := I) g α γ uPrime Y₁ (Set.Ioo a b))
    (h₂ : IsParallelChart (I := I) g α γ uPrime Y₂ (Set.Ioo a b))
    (hK : ParallelTransportLipschitzBound (I := I) g α γ uPrime K (Set.Ioo a b))
    (ht₀ : t₀ ∈ Set.Ioo a b) (hinit : Y₁ t₀ = Y₂ t₀) :
    Set.EqOn Y₁ Y₂ (Set.Ioo a b) := by
  classical
  set v : ℝ → E → E :=
    fun t Y => - chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
                  (chartCurve (I := I) α γ t) Y with hv_def
  have hLip : ∀ t ∈ Set.Ioo a b,
      LipschitzOnWith K (v t) (Set.univ : Set E) := by
    intro t ht
    have hclm : LipschitzWith ‖chartChristoffelContractionRightCLM (I := I) g α
        (uPrime t) (chartCurve (I := I) α γ t)‖₊
        (chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
          (chartCurve (I := I) α γ t)) :=
      (chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
          (chartCurve (I := I) α γ t)).lipschitzWith
    have hclm_neg : LipschitzWith ‖chartChristoffelContractionRightCLM (I := I) g α
        (uPrime t) (chartCurve (I := I) α γ t)‖₊
        (fun Y => - chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
          (chartCurve (I := I) α γ t) Y) :=
      hclm.neg
    have hweak : LipschitzWith K
        (fun Y => - chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
          (chartCurve (I := I) α γ t) Y) :=
      hclm_neg.weaken (hK t ht)
    exact hweak.lipschitzOnWith
  have hY₁ : ∀ t ∈ Set.Ioo a b, HasDerivAt Y₁ (v t (Y₁ t)) t ∧ Y₁ t ∈ (Set.univ : Set E) := by
    intro t ht
    refine ⟨?_, Set.mem_univ _⟩
    change HasDerivAt Y₁ (- chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
      (chartCurve (I := I) α γ t) (Y₁ t)) t
    exact h₁.hasDerivAt ht
  have hY₂ : ∀ t ∈ Set.Ioo a b, HasDerivAt Y₂ (v t (Y₂ t)) t ∧ Y₂ t ∈ (Set.univ : Set E) := by
    intro t ht
    refine ⟨?_, Set.mem_univ _⟩
    change HasDerivAt Y₂ (- chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
      (chartCurve (I := I) α γ t) (Y₂ t)) t
    exact h₂.hasDerivAt ht
  exact ODE_solution_unique_of_mem_Ioo hLip ht₀ hY₁ hY₂ hinit

omit [NeZero (Module.finrank ℝ E)] in
theorem IsParallelChart.unique_eventually
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime Y₁ Y₂ : ℝ → E}
    {t₀ : ℝ} {K : NNReal}
    (hLip : ∀ᶠ t in 𝓝 t₀, LipschitzOnWith K
      (fun Y : E => - chartChristoffelContractionRightCLM (I := I) g α (uPrime t)
        (chartCurve (I := I) α γ t) Y) (Set.univ : Set E))
    (h₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y₁
      (- chartChristoffelContraction (I := I) g α (uPrime t) (Y₁ t)
        (chartCurve (I := I) α γ t)) t)
    (h₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y₂
      (- chartChristoffelContraction (I := I) g α (uPrime t) (Y₂ t)
        (chartCurve (I := I) α γ t)) t)
    (hinit : Y₁ t₀ = Y₂ t₀) : Y₁ =ᶠ[𝓝 t₀] Y₂ := by
  classical
  have hYY₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y₁
      ((fun s : ℝ => - chartChristoffelContractionRightCLM (I := I) g α (uPrime s)
          (chartCurve (I := I) α γ s)) t (Y₁ t)) t ∧ Y₁ t ∈ (Set.univ : Set E) := by
    refine h₁.mono ?_
    intro t ht
    refine ⟨?_, Set.mem_univ _⟩
    simpa using ht
  have hYY₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y₂
      ((fun s : ℝ => - chartChristoffelContractionRightCLM (I := I) g α (uPrime s)
          (chartCurve (I := I) α γ s)) t (Y₂ t)) t ∧ Y₂ t ∈ (Set.univ : Set E) := by
    refine h₂.mono ?_
    intro t ht
    refine ⟨?_, Set.mem_univ _⟩
    simpa using ht
  exact ODE_solution_unique_of_eventually hLip hYY₁ hYY₂ hinit

def HasParallelTransportChart (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (uPrime : ℝ → E) (t₀ : ℝ) (v₀ : E) (Y : ℝ → E) (s : Set ℝ) : Prop :=
  IsParallelChart (I := I) g α γ uPrime Y s ∧ Y t₀ = v₀

omit [NeZero (Module.finrank ℝ E)] in
theorem HasParallelTransportChart.unique_of_lipschitz
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime Y₁ Y₂ : ℝ → E}
    {a b t₀ : ℝ} {v₀ : E} {K : NNReal}
    (h₁ : HasParallelTransportChart (I := I) g α γ uPrime t₀ v₀ Y₁ (Set.Ioo a b))
    (h₂ : HasParallelTransportChart (I := I) g α γ uPrime t₀ v₀ Y₂ (Set.Ioo a b))
    (hK : ParallelTransportLipschitzBound (I := I) g α γ uPrime K (Set.Ioo a b))
    (ht₀ : t₀ ∈ Set.Ioo a b) :
    Set.EqOn Y₁ Y₂ (Set.Ioo a b) :=
  IsParallelChart.unique_of_initial h₁.1 h₂.1 hK ht₀
    (h₁.2.trans h₂.2.symm)

omit [NeZero (Module.finrank ℝ E)] in
theorem HasParallelTransportChart.zero
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M) (uPrime : ℝ → E)
    (t₀ : ℝ) (s : Set ℝ)
    (hu : ∀ t ∈ s, HasDerivAt (chartCurve (I := I) α γ) (uPrime t) t) :
    HasParallelTransportChart (I := I) g α γ uPrime t₀ (0 : E) (fun _ => (0 : E)) s := by
  refine ⟨?_, rfl⟩
  exact IsCovDerivAlongChart.zero g α γ uPrime s hu

omit [NeZero (Module.finrank ℝ E)] in
theorem HasParallelTransportChart.linear_combination
    {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M} {uPrime Y₁ Y₂ : ℝ → E}
    {t₀ : ℝ} {v₁ v₂ : E} (a c : ℝ) {s : Set ℝ}
    (h₁ : HasParallelTransportChart (I := I) g α γ uPrime t₀ v₁ Y₁ s)
    (h₂ : HasParallelTransportChart (I := I) g α γ uPrime t₀ v₂ Y₂ s) :
    HasParallelTransportChart (I := I) g α γ uPrime t₀ (a • v₁ + c • v₂)
      (fun t => a • Y₁ t + c • Y₂ t) s := by
  refine ⟨?_, ?_⟩
  · have hY₁ := IsParallelChart.smul h₁.1 a
    have hY₂ := IsParallelChart.smul h₂.1 c
    exact IsParallelChart.add hY₁ hY₂
  · simp [h₁.2, h₂.2]

section MetricCompatibilityAlongCurve

open DifferentialGeometry.Integral.DivergenceTheorem

variable {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M}

def chartSectionCoord (X : ℝ → E) (i : Fin (Module.finrank ℝ E)) : ℝ → ℝ :=
  fun t => chartCoord (E := E) i (X t)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartSectionCoord_def (X : ℝ → E) (i : Fin (Module.finrank ℝ E)) (t : ℝ) :
    chartSectionCoord (E := E) X i t = chartCoord (E := E) i (X t) := rfl

def chartGramAlongCurve (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (V W : ℝ → E) (t : ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
      chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartGramAlongCurve_def
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M) (V W : ℝ → E) (t : ℝ) :
    chartGramAlongCurve (I := I) g α γ V W t =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
          chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t) := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma symmL_eq_sum_chartBasisVecFiber
    (α : M) {x : M}
    (v : E) :
    (trivializationAt E (TangentSpace I) α).symmL ℝ x v =
      ∑ i : Fin (Module.finrank ℝ E),
        chartCoord (E := E) i v • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x := by
  classical
  have hv : v = ∑ i : Fin (Module.finrank ℝ E),
      chartCoord (E := E) i v • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i := by
    conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr v]
    rfl
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem inner_eq_chartGramOnE_bilinear_on_baseSet
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (V W : E) :
    g.inner x
        ((trivializationAt E (TangentSpace I) α).symmL ℝ x V)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ x W) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j *
          chartCoord (E := E) i V * chartCoord (E := E) j W := by
  classical
  rw [symmL_eq_sum_chartBasisVecFiber (I := I) α V,
      symmL_eq_sum_chartBasisVecFiber (I := I) α W]
  set vfib : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x with hvfib
  have hL :
      g.inner x (∑ i, chartCoord (E := E) i V • vfib i)
        = ∑ i, chartCoord (E := E) i V • g.inner x (vfib i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul]
  rw [hL, sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_apply, smul_eq_mul]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, smul_eq_mul, hvfib, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] in
lemma chartSectionCoord_hasDerivAt
    {X : ℝ → E} {Xprime : ℝ → E} {t : ℝ} (i : Fin (Module.finrank ℝ E))
    (hX : HasDerivAt X (Xprime t) t) :
    HasDerivAt (chartSectionCoord (E := E) X i)
      (chartCoord (E := E) i (Xprime t)) t := by
  set L : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i) with hL_def
  have hLapply : ∀ v : E, L v = chartCoord (E := E) i v := by
    intro v
    rw [hL_def]
    simp only [LinearMap.coe_toContinuousLinearMap']
    rfl
  have hcomp : HasDerivAt (fun s : ℝ => L (X s)) (L (Xprime t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hX
  have hfun : (fun s : ℝ => L (X s)) = chartSectionCoord (E := E) X i := by
    funext s; rw [hLapply, chartSectionCoord_def]
  rw [hfun, hLapply] at hcomp
  exact hcomp

omit [NeZero (Module.finrank ℝ E)] in
lemma fderiv_chartGramOnE_eq_sum_partialDeriv
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y v : E) :
    fderiv ℝ (chartGramOnE (I := I) g α i j) y v =
      ∑ k : Fin (Module.finrank ℝ E),
        chartCoord (E := E) k v *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) y := by
  classical
  have hv : v = ∑ k : Fin (Module.finrank ℝ E),
      chartCoord (E := E) k v • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k := by
    conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr v]
    rfl
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, smul_eq_mul]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma chartGramOnE_comp_chartCurve_hasDerivAt
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (i j : Fin (Module.finrank ℝ E)) {uPrime : ℝ → E} {t : ℝ}
    (huPrime : HasDerivAt (chartCurve (I := I) α γ) (uPrime t) t)
    (hmem : chartCurve (I := I) α γ t ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s))
      (∑ k : Fin (Module.finrank ℝ E),
        chartCoord (E := E) k (uPrime t) *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j)
            (chartCurve (I := I) α γ t)) t := by
  classical
  have hG_cd : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α i j)
      (extChartAt I α).target := chartGramOnE_contDiffOn (I := I) g α i j
  have hG_diff : DifferentiableAt ℝ (chartGramOnE (I := I) g α i j)
      (chartCurve (I := I) α γ t) := by
    have hint : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α i j)
        (interior (extChartAt I α).target) := hG_cd.mono interior_subset
    have hnhd : interior (extChartAt I α).target ∈
        𝓝 (chartCurve (I := I) α γ t) := isOpen_interior.mem_nhds hmem
    exact (hint.contDiffAt hnhd).differentiableAt (by simp)
  have hchain : HasDerivAt
      (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s))
      (fderiv ℝ (chartGramOnE (I := I) g α i j) (chartCurve (I := I) α γ t)
        (uPrime t)) t :=
    (hG_diff.hasFDerivAt.comp_hasDerivAt t huPrime)
  rw [fderiv_chartGramOnE_eq_sum_partialDeriv (I := I) g α i j] at hchain
  exact hchain

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramAlongCurve_hasDerivAt
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M) (V W : ℝ → E)
    {uPrime Vprime Wprime : ℝ → E} {t : ℝ}
    (huPrime : HasDerivAt (chartCurve (I := I) α γ) (uPrime t) t)
    (hmem : chartCurve (I := I) α γ t ∈ interior (extChartAt I α).target)
    (hV : HasDerivAt V (Vprime t) t) (hW : HasDerivAt W (Wprime t) t) :
    HasDerivAt (fun s => chartGramAlongCurve (I := I) g α γ V W s)
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((∑ k : Fin (Module.finrank ℝ E),
              chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j)
                  (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (Vprime t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t)))
      t := by
  classical
  have hterm : ∀ i j : Fin (Module.finrank ℝ E),
      HasDerivAt
        (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
          chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s))
        ((∑ k : Fin (Module.finrank ℝ E),
              chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j)
                  (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (Vprime t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t))
        t := by
    intro i j
    have hG := chartGramOnE_comp_chartCurve_hasDerivAt (I := I) g α γ i j huPrime hmem
    have hVi : HasDerivAt (fun s => chartCoord (E := E) i (V s))
        (chartCoord (E := E) i (Vprime t)) t :=
      chartSectionCoord_hasDerivAt (X := V) (Xprime := Vprime) i hV
    have hWj : HasDerivAt (fun s => chartCoord (E := E) j (W s))
        (chartCoord (E := E) j (Wprime t)) t :=
      chartSectionCoord_hasDerivAt (X := W) (Xprime := Wprime) j hW
    have hGV := hG.mul hVi
    have hGVW := hGV.mul hWj
    refine (hGVW.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun s => by
        change chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
            chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s) =
          chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
            chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s)
        rfl
    · change
        ((∑ k : Fin (Module.finrank ℝ E),
              chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j)
                  (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) i (V t) +
          chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
            chartCoord (E := E) i (Vprime t)) * chartCoord (E := E) j (W t) +
          chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
            chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t) = _
      ring
  have hsum : HasDerivAt
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
          chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s)))
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((∑ k : Fin (Module.finrank ℝ E),
              chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j)
                  (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (Vprime t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t)))
      t :=
    HasDerivAt.sum (fun i _ => HasDerivAt.sum (fun j _ => hterm i j))
  have hfun : (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
          chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s)))
      = (fun s => chartGramAlongCurve (I := I) g α γ V W s) := by
    funext s
    rw [chartGramAlongCurve_def]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_apply]
  rw [hfun] at hsum
  exact hsum

omit [NeZero (Module.finrank ℝ E)] in
lemma chartCoord_chartChristoffelContraction
    (g : SmoothRiemannianMetric I M) (α : M) (v w y : E)
    (l : Fin (Module.finrank ℝ E)) :
    chartCoord (E := E) l
        (chartChristoffelContraction (I := I) g α v w y) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g α i j l y *
          chartCoord (E := E) i v * chartCoord (E := E) j w := by
  classical
  rw [chartChristoffelContraction_def, chartCoord, map_sum, Finsupp.finsetSum_apply]
  have hbasis : ∀ k : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) l = if k = l then 1 else 0 := by
    intro k
    classical
    exact (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr_self_apply k l
  calc
    ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          ((∑ i, ∑ j, chartChristoffel (I := I) g α i j k y *
            chartCoord (E := E) i v * chartCoord (E := E) j w) •
            DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)) l
      = ∑ k : Fin (Module.finrank ℝ E),
          (∑ i, ∑ j, chartChristoffel (I := I) g α i j k y *
            chartCoord (E := E) i v * chartCoord (E := E) j w) *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k) l) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    _ = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α i j l y *
            chartCoord (E := E) i v * chartCoord (E := E) j w := by
        rw [Finset.sum_eq_single l]
        · rw [hbasis l]; simp
        · intro k _ hkl; rw [hbasis k, ite_eq_right hkl]; ring
        · intro hl; exact absurd (Finset.mem_univ l) hl

private lemma sum4_swap_outer_inner {ι : Type*} [Fintype ι]
    (f : ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
  classical
  have e1 : (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))
  have e2 : (∑ a, ∑ b, ∑ d, ∑ c, f a b c d)
      = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  have e3 : (∑ a, ∑ d, ∑ b, ∑ c, f a b c d)
      = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
  have e4 : (∑ d, ∑ a, ∑ b, ∑ c, f a b c d)
      = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have g1 : (∑ a, ∑ b, ∑ c, f a b c d) = ∑ b, ∑ a, ∑ c, f a b c d := Finset.sum_comm
    have g2 : (∑ b, ∑ a, ∑ c, f a b c d) = ∑ b, ∑ c, ∑ a, f a b c d :=
      Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
    exact g1.trans g2
  exact e1.trans (e2.trans (e3.trans e4))

private lemma sum3_swap_outer_inner {ι : Type*} [Fintype ι]
    (f : ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ b, ∑ a, f a b c := by
  classical
  have e1 : (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  have e2 : (∑ a, ∑ c, ∑ b, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
  have e3 : (∑ c, ∑ a, ∑ b, f a b c) = ∑ c, ∑ b, ∑ a, f a b c :=
    Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
  exact e1.trans (e2.trans e3)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramAlongCurve_hasDerivAt_covariant
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M) (V W : ℝ → E)
    {uPrime Vprime Wprime : ℝ → E} {t : ℝ}
    (huPrime : HasDerivAt (chartCurve (I := I) α γ) (uPrime t) t)
    (hmem : chartCurve (I := I) α γ t ∈ interior (extChartAt I α).target)
    (hV : HasDerivAt V (Vprime t) t) (hW : HasDerivAt W (Wprime t) t) :
    HasDerivAt (fun s => chartGramAlongCurve (I := I) g α γ V W s)
      ((∑ l : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α l j (chartCurve (I := I) α γ t) *
            chartCoord (E := E) l
              (Vprime t + chartChristoffelContraction (I := I) g α
                (uPrime t) (V t) (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) j (W t))
        + (∑ i : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α i l (chartCurve (I := I) α γ t) *
            chartCoord (E := E) i (V t) *
            chartCoord (E := E) l
              (Wprime t + chartChristoffelContraction (I := I) g α
                (uPrime t) (W t) (chartCurve (I := I) α γ t))))
      t := by
  classical
  have hbase := chartGramAlongCurve_hasDerivAt (I := I) g α γ V W
    huPrime hmem hV hW
  set u := chartCurve (I := I) α γ t with hu_def
  set G : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => chartGramOnE (I := I) g α i j u with hG_def
  set Γ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ :=
    fun i j l => chartChristoffel (I := I) g α i j l u with hΓ_def
  set Vc : Fin (Module.finrank ℝ E) → ℝ := fun i => chartCoord (E := E) i (V t) with hVc
  set Wc : Fin (Module.finrank ℝ E) → ℝ := fun j => chartCoord (E := E) j (W t) with hWc
  set uc : Fin (Module.finrank ℝ E) → ℝ := fun k => chartCoord (E := E) k (uPrime t) with huc
  set Vpc : Fin (Module.finrank ℝ E) → ℝ := fun i => chartCoord (E := E) i (Vprime t) with hVpc
  set Wpc : Fin (Module.finrank ℝ E) → ℝ := fun j => chartCoord (E := E) j (Wprime t) with hWpc
  have hGsymm : ∀ a b : Fin (Module.finrank ℝ E), G a b = G b a := by
    intro a b; simp only [hG_def]; exact chartGramOnE_symm (I := I) g α a b u
  have hmc : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) u =
        (∑ l, Γ k i l * G l j) + (∑ l, Γ k j l * G l i) := by
    intro i j k
    exact DifferentialGeometry.Geometry.chartGramOnE_partialDeriv_eq_christoffel_sum_split
      (I := I) g α i j k hmem
  have hcovV : ∀ l : Fin (Module.finrank ℝ E),
      chartCoord (E := E) l
          (Vprime t + chartChristoffelContraction (I := I) g α (uPrime t) (V t) u)
        = Vpc l + ∑ k, ∑ i, Γ k i l * uc k * Vc i := by
    intro l
    rw [chartCoord, map_add, Finsupp.add_apply, ← chartCoord, ← chartCoord,
      chartCoord_chartChristoffelContraction (I := I) g α (uPrime t) (V t) u]
  have hcovW : ∀ l : Fin (Module.finrank ℝ E),
      chartCoord (E := E) l
          (Wprime t + chartChristoffelContraction (I := I) g α (uPrime t) (W t) u)
        = Wpc l + ∑ k, ∑ j, Γ k j l * uc k * Wc j := by
    intro l
    rw [chartCoord, map_add, Finsupp.add_apply, ← chartCoord, ← chartCoord,
      chartCoord_chartChristoffelContraction (I := I) g α (uPrime t) (W t) u]
  have hval :
      (∑ l, ∑ j, G l j * chartCoord (E := E) l
          (Vprime t + chartChristoffelContraction (I := I) g α (uPrime t) (V t) u) * Wc j)
        + (∑ i, ∑ l, G i l * Vc i *
            chartCoord (E := E) l
              (Wprime t + chartChristoffelContraction (I := I) g α (uPrime t) (W t) u))
      = (∑ i, ∑ j,
          ((∑ k, uc k * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) u) *
              Vc i * Wc j
            + G i j * Vpc i * Wc j
            + G i j * Vc i * Wpc j)) := by
    rw [show
        (∑ l, ∑ j, G l j * chartCoord (E := E) l
            (Vprime t + chartChristoffelContraction (I := I) g α (uPrime t) (V t) u) * Wc j)
          = ∑ l, ∑ j, G l j * (Vpc l + ∑ k, ∑ i, Γ k i l * uc k * Vc i) * Wc j from
      Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun j _ => by rw [hcovV l]))]
    rw [show
        (∑ i, ∑ l, G i l * Vc i * chartCoord (E := E) l
            (Wprime t + chartChristoffelContraction (I := I) g α (uPrime t) (W t) u))
          = ∑ i, ∑ l, G i l * Vc i * (Wpc l + ∑ k, ∑ j, Γ k j l * uc k * Wc j) from
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by rw [hcovW l]))]
    rw [show
        (∑ i, ∑ j,
          ((∑ k, uc k * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) u) *
              Vc i * Wc j + G i j * Vpc i * Wc j + G i j * Vc i * Wpc j))
          = ∑ i, ∑ j,
            ((∑ k, uc k * ((∑ l, Γ k i l * G l j) + (∑ l, Γ k j l * G l i))) *
                Vc i * Wc j + G i j * Vpc i * Wc j + G i j * Vc i * Wpc j) from
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
        simp only [hmc i j]))]
    have hLHS :
        (∑ l, ∑ j, G l j * (Vpc l + ∑ k, ∑ i, Γ k i l * uc k * Vc i) * Wc j)
          + (∑ i, ∑ l, G i l * Vc i * (Wpc l + ∑ k, ∑ j, Γ k j l * uc k * Wc j))
        = (∑ l, ∑ j, G l j * Vpc l * Wc j)
          + (∑ i, ∑ l, G i l * Vc i * Wpc l)
          + (∑ l, ∑ j, ∑ k, ∑ i, G l j * (Γ k i l * uc k * Vc i) * Wc j)
          + (∑ i, ∑ l, ∑ k, ∑ j, G i l * Vc i * (Γ k j l * uc k * Wc j)) := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      ring_nf
    have hRHS :
        (∑ i, ∑ j,
          ((∑ k, uc k * ((∑ l, Γ k i l * G l j) + (∑ l, Γ k j l * G l i))) *
              Vc i * Wc j + G i j * Vpc i * Wc j + G i j * Vc i * Wpc j))
        = (∑ i, ∑ j, G i j * Vpc i * Wc j)
          + (∑ i, ∑ j, G i j * Vc i * Wpc j)
          + (∑ i, ∑ j, ∑ k, ∑ l, uc k * (Γ k i l * G l j) * Vc i * Wc j)
          + (∑ i, ∑ j, ∑ k, ∑ l, uc k * (Γ k j l * G l i) * Vc i * Wc j) := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      ring_nf
    rw [hLHS, hRHS]
    have hCV : (∑ l, ∑ j, ∑ k, ∑ i, G l j * (Γ k i l * uc k * Vc i) * Wc j)
        = ∑ i, ∑ j, ∑ k, ∑ l, uc k * (Γ k i l * G l j) * Vc i * Wc j := by
      rw [sum4_swap_outer_inner (fun l j k i => G l j * (Γ k i l * uc k * Vc i) * Wc j)]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))))
    have hCW : (∑ i, ∑ l, ∑ k, ∑ j, G i l * Vc i * (Γ k j l * uc k * Wc j))
        = ∑ i, ∑ j, ∑ k, ∑ l, uc k * (Γ k j l * G l i) * Vc i * Wc j := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sum3_swap_outer_inner (fun l k j => G i l * Vc i * (Γ k j l * uc k * Wc j))]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
        Finset.sum_congr rfl (fun l _ => ?_)))
      rw [hGsymm i l]; ring
    rw [hCV, hCW]
  rw [show (∑ l, ∑ j, chartGramOnE (I := I) g α l j u *
        chartCoord (E := E) l
          (Vprime t + chartChristoffelContraction (I := I) g α (uPrime t) (V t) u) *
        chartCoord (E := E) j (W t))
      + (∑ i, ∑ l, chartGramOnE (I := I) g α i l u *
          chartCoord (E := E) i (V t) *
          chartCoord (E := E) l
            (Wprime t + chartChristoffelContraction (I := I) g α (uPrime t) (W t) u))
      = (∑ i, ∑ j,
          ((∑ k, chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) u) *
              chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)
            + chartGramOnE (I := I) g α i j u *
                chartCoord (E := E) i (Vprime t) * chartCoord (E := E) j (W t)
            + chartGramOnE (I := I) g α i j u *
                chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t))) from hval]
  exact hbase

end MetricCompatibilityAlongCurve


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
lemma chartSectionCoord_hasDerivWithinAt
    {X : ℝ → E} {Xprime : ℝ → E} {t : ℝ} (i : Fin (Module.finrank ℝ E))
    {J : Set ℝ} (hX : HasDerivWithinAt X (Xprime t) J t) :
    HasDerivWithinAt (chartSectionCoord (E := E) X i)
      (chartCoord (E := E) i (Xprime t)) J t := by
  set L : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i) with hL_def
  have hLapply : ∀ v : E, L v = chartCoord (E := E) i v := by
    intro v
    rw [hL_def]
    simp only [LinearMap.coe_toContinuousLinearMap']
    rfl
  have hcomp : HasDerivWithinAt (fun s : ℝ => L (X s)) (L (Xprime t)) J t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t hX
  have hfun : (fun s : ℝ => L (X s)) = chartSectionCoord (E := E) X i := by
    funext s; rw [hLapply, chartSectionCoord_def]
  rw [hfun, hLapply] at hcomp
  exact hcomp

omit [NeZero (Module.finrank ℝ E)] in
lemma chartGramOnE_comp_chartCurve_hasDerivWithinAt
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (i j : Fin (Module.finrank ℝ E)) {uPrime : ℝ → E} {t : ℝ} {J : Set ℝ}
    (huPrime : HasDerivWithinAt (chartCurve (I := I) α γ) (uPrime t) J t)
    (hmem : chartCurve (I := I) α γ t ∈ interior (extChartAt I α).target) :
    HasDerivWithinAt (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s))
      (∑ k : Fin (Module.finrank ℝ E),
        chartCoord (E := E) k (uPrime t) *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j)
            (chartCurve (I := I) α γ t)) J t := by
  classical
  have hG_cd : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α i j)
      (extChartAt I α).target := chartGramOnE_contDiffOn (I := I) g α i j
  have hG_diff : DifferentiableAt ℝ (chartGramOnE (I := I) g α i j)
      (chartCurve (I := I) α γ t) := by
    have hint : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α i j)
        (interior (extChartAt I α).target) := hG_cd.mono interior_subset
    have hnhd : interior (extChartAt I α).target ∈
        𝓝 (chartCurve (I := I) α γ t) := isOpen_interior.mem_nhds hmem
    exact (hint.contDiffAt hnhd).differentiableAt (by simp)
  have hchain : HasDerivWithinAt
      (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s))
      (fderiv ℝ (chartGramOnE (I := I) g α i j) (chartCurve (I := I) α γ t)
        (uPrime t)) J t :=
    (hG_diff.hasFDerivAt.comp_hasDerivWithinAt t huPrime)
  rw [fderiv_chartGramOnE_eq_sum_partialDeriv (I := I) g α i j] at hchain
  exact hchain

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramAlongCurve_hasDerivWithinAt
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M) (V W : ℝ → E)
    {uPrime Vprime Wprime : ℝ → E} {t : ℝ} {J : Set ℝ}
    (huPrime : HasDerivWithinAt (chartCurve (I := I) α γ) (uPrime t) J t)
    (hmem : chartCurve (I := I) α γ t ∈ interior (extChartAt I α).target)
    (hV : HasDerivWithinAt V (Vprime t) J t) (hW : HasDerivWithinAt W (Wprime t) J t) :
    HasDerivWithinAt (fun s => chartGramAlongCurve (I := I) g α γ V W s)
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((∑ k : Fin (Module.finrank ℝ E),
              chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j)
                  (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (Vprime t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t)))
      J t := by
  classical
  have hterm : ∀ i j : Fin (Module.finrank ℝ E),
      HasDerivWithinAt
        (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
          chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s))
        ((∑ k : Fin (Module.finrank ℝ E),
              chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j)
                  (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (Vprime t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t))
        J t := by
    intro i j
    have hG := chartGramOnE_comp_chartCurve_hasDerivWithinAt (I := I) g α γ i j huPrime hmem
    have hVi : HasDerivWithinAt (fun s => chartCoord (E := E) i (V s))
        (chartCoord (E := E) i (Vprime t)) J t :=
      chartSectionCoord_hasDerivWithinAt (X := V) (Xprime := Vprime) i hV
    have hWj : HasDerivWithinAt (fun s => chartCoord (E := E) j (W s))
        (chartCoord (E := E) j (Wprime t)) J t :=
      chartSectionCoord_hasDerivWithinAt (X := W) (Xprime := Wprime) j hW
    have hGV := hG.mul hVi
    have hGVW := hGV.mul hWj
    refine (hGVW.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      change chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
          chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s) =
        chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
          chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s)
      rfl) rfl).congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  have hsum : HasDerivWithinAt
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
          chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s)))
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((∑ k : Fin (Module.finrank ℝ E),
              chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j)
                  (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (Vprime t) * chartCoord (E := E) j (W t)
          + chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
              chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t)))
      J t :=
    HasDerivWithinAt.sum (fun i _ => HasDerivWithinAt.sum (fun j _ => hterm i j))
  have hfun : (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (fun s => chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ s) *
          chartCoord (E := E) i (V s) * chartCoord (E := E) j (W s)))
      = (fun s => chartGramAlongCurve (I := I) g α γ V W s) := by
    funext s
    rw [chartGramAlongCurve_def]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_apply]
  rw [hfun] at hsum
  exact hsum



omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramAlongCurve_hasDerivWithinAt_covariant
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M) (V W : ℝ → E)
    {uPrime Vprime Wprime : ℝ → E} {t : ℝ} {J : Set ℝ}
    (huPrime : HasDerivWithinAt (chartCurve (I := I) α γ) (uPrime t) J t)
    (hmem : chartCurve (I := I) α γ t ∈ interior (extChartAt I α).target)
    (hV : HasDerivWithinAt V (Vprime t) J t) (hW : HasDerivWithinAt W (Wprime t) J t) :
    HasDerivWithinAt (fun s => chartGramAlongCurve (I := I) g α γ V W s)
      ((∑ l : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α l j (chartCurve (I := I) α γ t) *
            chartCoord (E := E) l
              (Vprime t + chartChristoffelContraction (I := I) g α
                (uPrime t) (V t) (chartCurve (I := I) α γ t)) *
            chartCoord (E := E) j (W t))
        + (∑ i : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α i l (chartCurve (I := I) α γ t) *
            chartCoord (E := E) i (V t) *
            chartCoord (E := E) l
              (Wprime t + chartChristoffelContraction (I := I) g α
                (uPrime t) (W t) (chartCurve (I := I) α γ t))))
      J t := by
  classical
  have hbase := chartGramAlongCurve_hasDerivWithinAt (I := I) g α γ V W
    huPrime hmem hV hW
  set u := chartCurve (I := I) α γ t with hu_def
  set G : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => chartGramOnE (I := I) g α i j u with hG_def
  set Γ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ :=
    fun i j l => chartChristoffel (I := I) g α i j l u with hΓ_def
  set Vc : Fin (Module.finrank ℝ E) → ℝ := fun i => chartCoord (E := E) i (V t) with hVc
  set Wc : Fin (Module.finrank ℝ E) → ℝ := fun j => chartCoord (E := E) j (W t) with hWc
  set uc : Fin (Module.finrank ℝ E) → ℝ := fun k => chartCoord (E := E) k (uPrime t) with huc
  set Vpc : Fin (Module.finrank ℝ E) → ℝ := fun i => chartCoord (E := E) i (Vprime t) with hVpc
  set Wpc : Fin (Module.finrank ℝ E) → ℝ := fun j => chartCoord (E := E) j (Wprime t) with hWpc
  have hGsymm : ∀ a b : Fin (Module.finrank ℝ E), G a b = G b a := by
    intro a b; simp only [hG_def]; exact chartGramOnE_symm (I := I) g α a b u
  have hmc : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) u =
        (∑ l, Γ k i l * G l j) + (∑ l, Γ k j l * G l i) := by
    intro i j k
    exact DifferentialGeometry.Geometry.chartGramOnE_partialDeriv_eq_christoffel_sum_split
      (I := I) g α i j k hmem
  have hcovV : ∀ l : Fin (Module.finrank ℝ E),
      chartCoord (E := E) l
          (Vprime t + chartChristoffelContraction (I := I) g α (uPrime t) (V t) u)
        = Vpc l + ∑ k, ∑ i, Γ k i l * uc k * Vc i := by
    intro l
    rw [chartCoord, map_add, Finsupp.add_apply, ← chartCoord, ← chartCoord,
      chartCoord_chartChristoffelContraction (I := I) g α (uPrime t) (V t) u]
  have hcovW : ∀ l : Fin (Module.finrank ℝ E),
      chartCoord (E := E) l
          (Wprime t + chartChristoffelContraction (I := I) g α (uPrime t) (W t) u)
        = Wpc l + ∑ k, ∑ j, Γ k j l * uc k * Wc j := by
    intro l
    rw [chartCoord, map_add, Finsupp.add_apply, ← chartCoord, ← chartCoord,
      chartCoord_chartChristoffelContraction (I := I) g α (uPrime t) (W t) u]
  have hval :
      (∑ l, ∑ j, G l j * chartCoord (E := E) l
          (Vprime t + chartChristoffelContraction (I := I) g α (uPrime t) (V t) u) * Wc j)
        + (∑ i, ∑ l, G i l * Vc i *
            chartCoord (E := E) l
              (Wprime t + chartChristoffelContraction (I := I) g α (uPrime t) (W t) u))
      = (∑ i, ∑ j,
          ((∑ k, uc k * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) u) *
              Vc i * Wc j
            + G i j * Vpc i * Wc j
            + G i j * Vc i * Wpc j)) := by
    rw [show
        (∑ l, ∑ j, G l j * chartCoord (E := E) l
            (Vprime t + chartChristoffelContraction (I := I) g α (uPrime t) (V t) u) * Wc j)
          = ∑ l, ∑ j, G l j * (Vpc l + ∑ k, ∑ i, Γ k i l * uc k * Vc i) * Wc j from
      Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun j _ => by rw [hcovV l]))]
    rw [show
        (∑ i, ∑ l, G i l * Vc i * chartCoord (E := E) l
            (Wprime t + chartChristoffelContraction (I := I) g α (uPrime t) (W t) u))
          = ∑ i, ∑ l, G i l * Vc i * (Wpc l + ∑ k, ∑ j, Γ k j l * uc k * Wc j) from
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by rw [hcovW l]))]
    rw [show
        (∑ i, ∑ j,
          ((∑ k, uc k * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) u) *
              Vc i * Wc j + G i j * Vpc i * Wc j + G i j * Vc i * Wpc j))
          = ∑ i, ∑ j,
            ((∑ k, uc k * ((∑ l, Γ k i l * G l j) + (∑ l, Γ k j l * G l i))) *
                Vc i * Wc j + G i j * Vpc i * Wc j + G i j * Vc i * Wpc j) from
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
        simp only [hmc i j]))]
    have hLHS :
        (∑ l, ∑ j, G l j * (Vpc l + ∑ k, ∑ i, Γ k i l * uc k * Vc i) * Wc j)
          + (∑ i, ∑ l, G i l * Vc i * (Wpc l + ∑ k, ∑ j, Γ k j l * uc k * Wc j))
        = (∑ l, ∑ j, G l j * Vpc l * Wc j)
          + (∑ i, ∑ l, G i l * Vc i * Wpc l)
          + (∑ l, ∑ j, ∑ k, ∑ i, G l j * (Γ k i l * uc k * Vc i) * Wc j)
          + (∑ i, ∑ l, ∑ k, ∑ j, G i l * Vc i * (Γ k j l * uc k * Wc j)) := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      ring_nf
    have hRHS :
        (∑ i, ∑ j,
          ((∑ k, uc k * ((∑ l, Γ k i l * G l j) + (∑ l, Γ k j l * G l i))) *
              Vc i * Wc j + G i j * Vpc i * Wc j + G i j * Vc i * Wpc j))
        = (∑ i, ∑ j, G i j * Vpc i * Wc j)
          + (∑ i, ∑ j, G i j * Vc i * Wpc j)
          + (∑ i, ∑ j, ∑ k, ∑ l, uc k * (Γ k i l * G l j) * Vc i * Wc j)
          + (∑ i, ∑ j, ∑ k, ∑ l, uc k * (Γ k j l * G l i) * Vc i * Wc j) := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      ring_nf
    rw [hLHS, hRHS]
    have hCV : (∑ l, ∑ j, ∑ k, ∑ i, G l j * (Γ k i l * uc k * Vc i) * Wc j)
        = ∑ i, ∑ j, ∑ k, ∑ l, uc k * (Γ k i l * G l j) * Vc i * Wc j := by
      rw [sum4_swap_outer_inner (fun l j k i => G l j * (Γ k i l * uc k * Vc i) * Wc j)]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))))
    have hCW : (∑ i, ∑ l, ∑ k, ∑ j, G i l * Vc i * (Γ k j l * uc k * Wc j))
        = ∑ i, ∑ j, ∑ k, ∑ l, uc k * (Γ k j l * G l i) * Vc i * Wc j := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sum3_swap_outer_inner (fun l k j => G i l * Vc i * (Γ k j l * uc k * Wc j))]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
        Finset.sum_congr rfl (fun l _ => ?_)))
      rw [hGsymm i l]; ring
    rw [hCV, hCW]
  rw [show (∑ l, ∑ j, chartGramOnE (I := I) g α l j u *
        chartCoord (E := E) l
          (Vprime t + chartChristoffelContraction (I := I) g α (uPrime t) (V t) u) *
        chartCoord (E := E) j (W t))
      + (∑ i, ∑ l, chartGramOnE (I := I) g α i l u *
          chartCoord (E := E) i (V t) *
          chartCoord (E := E) l
            (Wprime t + chartChristoffelContraction (I := I) g α (uPrime t) (W t) u))
      = (∑ i, ∑ j,
          ((∑ k, chartCoord (E := E) k (uPrime t) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) u) *
              chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)
            + chartGramOnE (I := I) g α i j u *
                chartCoord (E := E) i (Vprime t) * chartCoord (E := E) j (W t)
            + chartGramOnE (I := I) g α i j u *
                chartCoord (E := E) i (V t) * chartCoord (E := E) j (Wprime t))) from hval]
  exact hbase

end AlongCurve
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/AlongCurve.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Derivative/CovariantDerivativeAlong.lean ======
section


noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.AlongCurve

namespace CovariantDerivativeAlong

def chartRepAt (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) : ℝ → E :=
  fun s => (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ (γ s) (V s)

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartRepAt_apply (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (t s : ℝ) :
    chartRepAt (I := I) γ V t s =
      (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ (γ s) (V s) := rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem trivialization_eventuallyEq_chartRepAt
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hγ : ContinuousAt γ t) :
    (fun s => ((trivializationAt E (TangentSpace I) (γ t))
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ s) (V s))).2)
      =ᶠ[𝓝 t] chartRepAt (I := I) γ V t := by
  have hmem : γ t ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hpre : γ ⁻¹' (trivializationAt E (TangentSpace I) (γ t)).baseSet ∈ 𝓝 t :=
    hγ.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (γ t)).open_baseSet.mem_nhds hmem)
  filter_upwards [hpre] with s hs
  rw [chartRepAt_apply]
  simp only [TotalSpace.mk']
  rw [(trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt_apply (R := ℝ)]
  rw [(trivializationAt E (TangentSpace I) (γ t)).coe_linearMapAt_of_mem hs]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem mdifferentiableAt_tangentField_iff
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ} :
    MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun s => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (γ s) (V s) : TangentBundle I M)) t ↔
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
        DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t := by
  let F : ℝ → TangentBundle I M := fun s =>
    TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ s) (V s)
  rw [mdifferentiableAt_totalSpace]
  change MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun s => ((trivializationAt E (TangentSpace I) (γ t)) (F s)).2) t ↔ _
  apply and_congr_right
  intro hγ
  rw [mdifferentiableAt_iff_differentiableAt]
  exact (trivialization_eventuallyEq_chartRepAt (V := V) hγ.continuousAt).differentiableAt_iff

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem contMDiffAt_tangentField_iff
    {n : ℕ∞} {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ} :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n
      (fun s => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (γ s) (V s) : TangentBundle I M)) t ↔
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ t ∧
        ContDiffAt ℝ n (chartRepAt (I := I) γ V t) t := by
  let F : ℝ → TangentBundle I M := fun s =>
    TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ s) (V s)
  rw [Bundle.contMDiffAt_totalSpace]
  change ContMDiffAt 𝓘(ℝ, ℝ) I n γ t ∧
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n
      (fun s => ((trivializationAt E (TangentSpace I) (γ t)) (F s)).2) t ↔ _
  apply and_congr_right
  intro hγ
  have heq := trivialization_eventuallyEq_chartRepAt (V := V) hγ.continuousAt
  rw [contMDiffAt_iff_contDiffAt]
  exact ⟨fun h => h.congr_of_eventuallyEq heq.symm,
    fun h => h.congr_of_eventuallyEq heq⟩

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem differentiableAt_chartRepAt_curveVelocity
    {γ : ℝ → M} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t) :
    DifferentiableAt ℝ (chartRepAt (I := I) γ
      (fun s => mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) t) t := by
  have hvel : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (DifferentialGeometry.velocityLift (I := I) γ) t :=
    hγ.velocityLift (by norm_num)
  exact (mdifferentiableAt_tangentField_iff.mp (hvel.mdifferentiableAt one_ne_zero)).2

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem differentiableAt_chartRepAt_of_contMDiffAt_two
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun s : ℝ ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (γ s) (V s) : TangentBundle I M)) t) :
    DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t := by
  exact (mdifferentiableAt_tangentField_iff.mp (hV.mdifferentiableAt (by norm_num))).2

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem differentiableAt_chartRepAt_of_contMDiff_two
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun s : ℝ ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (γ s) (V s) : TangentBundle I M)))
    (t : ℝ) :
    DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t :=
  differentiableAt_chartRepAt_of_contMDiffAt_two (I := I) (hV.contMDiffAt (x := t))

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma symmL_chartRepAt_self (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    (trivializationAt E (TangentSpace I) (γ t)).symmL ℝ (γ t)
        (chartRepAt (I := I) γ V t t) = V t := by
  have hmem : γ t ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  exact (trivializationAt E (TangentSpace I) (γ t)).symmL_continuousLinearMapAt
    (R := ℝ) hmem (V t)

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem sectionAlongCurve_continuousWithinAt_totalSpace
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) {s : Set ℝ} {x₀ : ℝ}
    (hx₀ : x₀ ∈ s)
    (hγ : ContinuousWithinAt γ s x₀)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V x₀) x₀) :
    ContinuousWithinAt
      (fun t => (TotalSpace.mk' E (γ t) (V t) : TangentBundle I M)) s x₀ := by
  rw [FiberBundle.continuousWithinAt_totalSpace]
  refine ⟨hγ, ?_⟩
  have hbase₀ : γ x₀ ∈ (trivializationAt E (TangentSpace I) (γ x₀)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ x₀)
  have hopen : IsOpen (trivializationAt E (TangentSpace I) (γ x₀)).baseSet :=
    (trivializationAt E (TangentSpace I) (γ x₀)).open_baseSet
  have hpre : γ ⁻¹' (trivializationAt E (TangentSpace I) (γ x₀)).baseSet ∈ 𝓝[s] x₀ :=
    hγ.preimage_mem_nhdsWithin (hopen.mem_nhds hbase₀)
  have heq :
      (fun t => ((trivializationAt E (TangentSpace I) (γ x₀))
        (TotalSpace.mk' E (γ t) (V t))).2)
        =ᶠ[𝓝[s] x₀] chartRepAt (I := I) γ V x₀ := by
    filter_upwards [hpre] with t ht
    rw [chartRepAt_apply]
    rw [(trivializationAt E (TangentSpace I) (γ x₀)).continuousLinearMapAt_apply (R := ℝ)]
    rw [(trivializationAt E (TangentSpace I) (γ x₀)).coe_linearMapAt_of_mem ht]
  have hcont : ContinuousWithinAt (chartRepAt (I := I) γ V x₀) s x₀ :=
    hV.continuousAt.continuousWithinAt
  exact hcont.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hx₀)

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem sectionAlongCurve_continuousOn_totalSpace
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) {s : Set ℝ}
    (hγ : ContinuousOn γ s)
    (hV : ∀ t ∈ s, DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    ContinuousOn
      (fun t => (TotalSpace.mk' E (γ t) (V t) : TangentBundle I M)) s := by
  intro x₀ hx₀
  exact sectionAlongCurve_continuousWithinAt_totalSpace (I := I) γ V hx₀
    (hγ x₀ hx₀) (hV x₀ hx₀)

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem sectionAlongCurve_continuousOn_totalSpace_of_contMDiffOn
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s)
    (hV : ∀ t ∈ s, DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    ContinuousOn
      (fun t => (TotalSpace.mk' E (γ t) (V t) : TangentBundle I M)) s :=
  sectionAlongCurve_continuousOn_totalSpace (I := I) γ V hγ.continuousOn hV

def covDerivAlong (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) : TangentSpace I (γ t) :=
  (trivializationAt E (TangentSpace I) (γ t)).symmL ℝ (γ t)
    (chartCovDerivAlong (I := I) g (γ t) γ (chartRepAt (I := I) γ V t) t)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma covDerivAlong_def (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    covDerivAlong (I := I) g γ V t =
      (trivializationAt E (TangentSpace I) (γ t)).symmL ℝ (γ t)
        (chartCovDerivAlong (I := I) g (γ t) γ (chartRepAt (I := I) γ V t) t) := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma covDerivAlong_chartCoord (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ (γ t)
        (covDerivAlong (I := I) g γ V t) =
      chartCovDerivAlong (I := I) g (γ t) γ (chartRepAt (I := I) γ V t) t := by
  have hmem : γ t ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  rw [covDerivAlong_def]
  exact (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt_symmL
    (R := ℝ) hmem _

omit [NeZero (Module.finrank ℝ E)] in
lemma covDerivAlong_eq_zero_iff (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    covDerivAlong (I := I) g γ V t = 0 ↔
      chartCovDerivAlong (I := I) g (γ t) γ (chartRepAt (I := I) γ V t) t = 0 := by
  constructor
  · intro h
    have := covDerivAlong_chartCoord (I := I) g γ V t
    rw [h, map_zero] at this
    exact this.symm
  · intro h
    rw [covDerivAlong_def, h, map_zero]

omit [NeZero (Module.finrank ℝ E)] in
lemma covDerivAlong_zero (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ) :
    covDerivAlong (I := I) g γ (fun s => (0 : TangentSpace I (γ s))) t = 0 := by
  have hrep : chartRepAt (I := I) γ (fun s => (0 : TangentSpace I (γ s))) t = fun _ => (0 : E) := by
    funext s
    simp [chartRepAt]
  rw [covDerivAlong_def, hrep]
  rw [chartCovDerivAlong_def]
  rw [ChartChristoffel.contraction_zero_right]
  rw [deriv_const', add_zero]
  exact map_zero _

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartRepAt_add (γ : ℝ → M) (V W : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    chartRepAt (I := I) γ (fun s => V s + W s) t =
      fun s => chartRepAt (I := I) γ V t s + chartRepAt (I := I) γ W t s := by
  funext s
  simp [chartRepAt, map_add]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartRepAt_smul (γ : ℝ → M) (c : ℝ) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    chartRepAt (I := I) γ (fun s => c • V s) t =
      fun s => c • chartRepAt (I := I) γ V t s := by
  funext s
  simp [chartRepAt, map_smul]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartRepAt_smulFun (γ : ℝ → M) (f : ℝ → ℝ) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    chartRepAt (I := I) γ (fun s => f s • V s) t =
      fun s => f s • chartRepAt (I := I) γ V t s := by
  funext s
  simp [chartRepAt, map_smul]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem chartRepAt_restrict_differentiableAt
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (X : ∀ x : M, TangentSpace I x)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% X)) (t : ℝ) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun s => X (γ s)) t) t := by
  let α : M := γ t
  let e := trivializationAt E (TangentSpace I) α
  have hbase : α ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hrepr : ContMDiffAt I 𝓘(ℝ, E) 1
      (fun x => (e (TotalSpace.mk' E x (X x))).2) α :=
    (e.contMDiffAt_section_iff hbase).mp hX.contMDiffAt
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1
      ((fun x => (e (TotalSpace.mk' E x (X x))).2) ∘ γ) t :=
    hrepr.comp t hγ.contMDiffAt
  have hbase_ev : ∀ᶠ s in 𝓝 t, γ s ∈ e.baseSet :=
    hγ.continuous.continuousAt (e.open_baseSet.mem_nhds hbase)
  have heq : chartRepAt (I := I) γ (fun s => X (γ s)) t =ᶠ[𝓝 t]
      (fun s => (e (TotalSpace.mk' E (γ s) (X (γ s)))).2) := by
    filter_upwards [hbase_ev] with s hs
    rw [chartRepAt_apply, e.continuousLinearMapAt_apply (R := ℝ),
      e.coe_linearMapAt_of_mem hs]
  rw [heq.differentiableAt_iff]
  exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt one_ne_zero

omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_add (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V W : ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t)
    (hW : DifferentiableAt ℝ (chartRepAt (I := I) γ W t) t) :
    covDerivAlong (I := I) g γ (fun s => V s + W s) t =
      covDerivAlong (I := I) g γ V t + covDerivAlong (I := I) g γ W t := by
  rw [covDerivAlong_def, covDerivAlong_def, covDerivAlong_def]
  rw [← map_add]
  congr 1
  rw [chartRepAt_add]
  rw [chartCovDerivAlong_def, chartCovDerivAlong_def, chartCovDerivAlong_def]
  rw [deriv_fun_add hV hW]
  rw [ChartChristoffel.contraction_add_right]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_smul (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (c : ℝ) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    covDerivAlong (I := I) g γ (fun s => c • V s) t =
      c • covDerivAlong (I := I) g γ V t := by
  rw [covDerivAlong_def, covDerivAlong_def]
  rw [← map_smul]
  congr 1
  rw [chartRepAt_smul]
  rw [chartCovDerivAlong_def, chartCovDerivAlong_def]
  rw [deriv_fun_const_smul_field]
  rw [ChartChristoffel.contraction_smul_right]
  rw [smul_add]

omit [NeZero (Module.finrank ℝ E)] in
theorem covDeriv_comp_mul (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (c t : ℝ) :
    covDerivAlong (I := I) g (fun s => γ (c * s)) (fun s => V (c * s)) t =
      c • covDerivAlong (I := I) g γ V (c * t) := by
  rw [covDerivAlong_def, covDerivAlong_def]
  rw [← map_smul]
  congr 1
  have hrep :
      chartRepAt (I := I) (fun s => γ (c * s)) (fun s => V (c * s)) t =
        fun s => chartRepAt (I := I) γ V (c * t) (c * s) := rfl
  have hcurve :
      chartCurve (I := I) (γ (c * t)) (fun s => γ (c * s)) =
        fun s => chartCurve (I := I) (γ (c * t)) γ (c * s) := rfl
  rw [hrep, chartCovDerivAlong_def, chartCovDerivAlong_def, hcurve,
    deriv_comp_mul_left, deriv_comp_mul_left,
    ChartChristoffel.contraction_smul_left, smul_add]

omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_smulFun (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (f : ℝ → ℝ) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hf : DifferentiableAt ℝ f t)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    covDerivAlong (I := I) g γ (fun s => f s • V s) t =
      (deriv f t) • V t + f t • covDerivAlong (I := I) g γ V t := by
  rw [covDerivAlong_def, covDerivAlong_def]
  rw [← symmL_chartRepAt_self (I := I) γ V t]
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  rw [chartRepAt_smulFun]
  rw [chartCovDerivAlong_def, chartCovDerivAlong_def]
  have hderivSmul :
      deriv (fun s => f s • chartRepAt (I := I) γ V t s) t =
        f t • deriv (chartRepAt (I := I) γ V t) t + deriv f t • chartRepAt (I := I) γ V t t :=
    (hf.hasDerivAt.smul hV.hasDerivAt).deriv
  rw [hderivSmul]
  rw [ChartChristoffel.contraction_smul_right]
  rw [smul_add]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_comp (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (φ : ℝ → ℝ) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ t))
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V (φ t)) (φ t))
    (hφ : DifferentiableAt ℝ φ t) :
    covDerivAlong (I := I) g (fun s => γ (φ s)) (fun s => V (φ s)) t =
      (deriv φ t) • covDerivAlong (I := I) g γ V (φ t) := by
  have hcurve : DifferentiableAt ℝ
      (chartCurve (I := I) (γ (φ t)) γ) (φ t) := by
    change DifferentiableAt ℝ (extChartAt I (γ (φ t)) ∘ γ) (φ t)
    exact mdifferentiableAt_iff_differentiableAt.mp
      (mdifferentiableAt_iff_target.mp hγ).2
  have hrep :
      chartRepAt (I := I) (fun s => γ (φ s)) (fun s => V (φ s)) t =
        chartRepAt (I := I) γ V (φ t) ∘ φ := rfl
  have hchart :
      chartCurve (I := I) ((fun s => γ (φ s)) t) (fun s => γ (φ s)) =
        chartCurve (I := I) (γ (φ t)) γ ∘ φ := rfl
  rw [covDerivAlong_def, covDerivAlong_def, ← map_smul]
  congr 1
  rw [chartCovDerivAlong_def, chartCovDerivAlong_def, hrep, hchart]
  rw [deriv.scomp t hV hφ, deriv.scomp t hcurve hφ]
  simp only [Function.comp_apply]
  rw [ChartChristoffel.contraction_smul_left, smul_add]

private def chartTime (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (t : ℝ) : Set ℝ :=
  γ ⁻¹' (extChartAt I (γ t)).source

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma chartTime_isOpen {γ : ℝ → M} (hγ : Continuous γ) (t : ℝ) :
    IsOpen (chartTime I γ t) := by
  have hsrc : IsOpen (extChartAt I (γ t)).source := isOpen_extChartAt_source (I := I) (γ t)
  exact hγ.isOpen_preimage _ hsrc

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma mem_chartTime_self (γ : ℝ → M) (t : ℝ) : t ∈ chartTime I γ t := by
  rw [chartTime, mem_preimage, extChartAt_source]
  exact mem_chart_source H (γ t)

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma chartTime_eq_chartSource (γ : ℝ → M) (t : ℝ) :
    chartTime I γ t = γ ⁻¹' (chartAt H (γ t)).source := by
  rw [chartTime, extChartAt_source]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma contDiffOn_chartCurve {n : WithTop ℕ∞} [IsManifold I n M] {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ) (t : ℝ) :
    ContDiffOn ℝ n (chartCurve (I := I) (γ t) γ) (chartTime I γ t) := by
  have h_comp_mdiff :
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n ((extChartAt I (γ t)) ∘ γ) (chartTime I γ t) := by
    have hφ : ContMDiffOn I 𝓘(ℝ, E) n (extChartAt I (γ t)) (chartAt H (γ t)).source :=
      contMDiffOn_extChartAt (I := I) (n := n) (x := γ t)
    have hγU : ContMDiffOn 𝓘(ℝ, ℝ) I n γ (chartTime I γ t) := hγ.contMDiffOn
    have hmaps : MapsTo γ (chartTime I γ t) (chartAt H (γ t)).source := by
      intro s hs
      rw [chartTime, mem_preimage, extChartAt_source] at hs
      exact hs
    exact hφ.comp hγU hmaps
  have hfun : (chartCurve (I := I) (γ t) γ) = ((extChartAt I (γ t)) ∘ γ) := rfl
  rw [hfun]
  exact contMDiffOn_iff_contDiffOn.mp h_comp_mdiff

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma contDiffAt_chartCurve {n : WithTop ℕ∞} [IsManifold I n M] {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ) (t : ℝ) :
    ContDiffAt ℝ n (chartCurve (I := I) (γ t) γ) t :=
  (contDiffOn_chartCurve (I := I) hγ t).contDiffAt
    ((chartTime_isOpen (I := I) hγ.continuous t).mem_nhds (mem_chartTime_self (I := I) γ t))

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma velocity_chartRep_eqOn {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t : ℝ) :
    EqOn (chartRepAt (I := I) γ (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ)) t)
      (deriv (chartCurve (I := I) (γ t) γ)) (chartTime I γ t) := by
  intro s hs
  have hs' : γ s ∈ (chartAt H (γ t)).source := by
    rw [chartTime, mem_preimage, extChartAt_source] at hs
    exact hs
  rw [chartRepAt_apply]
  rw [MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv (I := I) (M := M)
    (γ := γ) hγ (γ t) (t := s) hs']
  rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma velocity_chartRep_eventuallyEq {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t : ℝ) :
    chartRepAt (I := I) γ (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ)) t
      =ᶠ[𝓝 t] deriv (chartCurve (I := I) (γ t) γ) :=
  (velocity_chartRep_eqOn (I := I) hγ t).eventuallyEq_of_mem
    ((chartTime_isOpen (I := I) hγ.continuous t).mem_nhds (mem_chartTime_self (I := I) γ t))

omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    covDerivAlong (I := I) g γ
        (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ)) t = 0 ↔
      HasGeodesicEquationAt (I := I) g γ t := by
  classical
  set u : ℝ → E := chartCurve (I := I) (γ t) γ with hu_def
  set rep : ℝ → E :=
    chartRepAt (I := I) γ (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ)) t with hrep_def
  have hu_cdiff : ContDiffAt ℝ ∞ u t := contDiffAt_chartCurve (I := I) hγ t
  have hU_open : IsOpen (chartTime I γ t) := chartTime_isOpen (I := I) hγ.continuous t
  have ht_mem : t ∈ chartTime I γ t := mem_chartTime_self (I := I) γ t
  have hU_nhds : chartTime I γ t ∈ 𝓝 t := hU_open.mem_nhds ht_mem
  have hu_cdiffOn : ContDiffOn ℝ ∞ u (chartTime I γ t) :=
    contDiffOn_chartCurve (I := I) hγ t
  have hderiv_u_cdiffOn : ContDiffOn ℝ ∞ (deriv u) (chartTime I γ t) :=
    hu_cdiffOn.deriv_of_isOpen hU_open (by exact_mod_cast (le_refl (∞ : WithTop ℕ∞)))
  have hu_diffAt : DifferentiableAt ℝ u t := hu_cdiff.differentiableAt (by simp)
  have hu_hasDerivAt : HasDerivAt u (deriv u t) t := hu_diffAt.hasDerivAt
  have hu_diffOn : DifferentiableOn ℝ u (chartTime I γ t) :=
    hu_cdiffOn.differentiableOn (by simp)
  have hu_eventually_hasDerivAt :
      ∀ᶠ s in 𝓝 t, HasDerivAt u (deriv u s) s := by
    filter_upwards [hU_nhds] with s hs
    exact ((hu_diffOn s hs).differentiableAt (hU_open.mem_nhds hs)).hasDerivAt
  have hderiv_u_diffAt : DifferentiableAt ℝ (deriv u) t :=
    (hderiv_u_cdiffOn.differentiableOn (by simp) t ht_mem).differentiableAt hU_nhds
  have hderiv_u_hasDerivAt : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
    hderiv_u_diffAt.hasDerivAt
  have hrep_eq : rep =ᶠ[𝓝 t] deriv u := velocity_chartRep_eventuallyEq (I := I) hγ t
  have hrep_t : rep t = deriv u t := hrep_eq.eq_of_nhds
  have hderiv_rep_t : deriv rep t = deriv (deriv u) t := hrep_eq.deriv_eq
  have hchart :
      chartCovDerivAlong (I := I) g (γ t) γ rep t =
        deriv (deriv u) t +
          chartChristoffelContraction (I := I) g (γ t) (deriv u t) (deriv u t)
            (extChartAt I (γ t) (γ t)) := by
    rw [chartCovDerivAlong_def]
    rw [hderiv_rep_t, hrep_t]
    rfl
  rw [covDerivAlong_eq_zero_iff (I := I) g γ
    (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ)) t]
  change chartCovDerivAlong (I := I) g (γ t) γ rep t = 0 ↔ HasGeodesicEquationAt (I := I) g γ t
  rw [hchart]
  constructor
  · intro heq
    refine ⟨deriv u t, deriv (deriv u) t, ?_, ?_, ?_, ?_⟩
    · exact hu_hasDerivAt
    · exact hu_eventually_hasDerivAt
    · exact hderiv_u_hasDerivAt
    · exact heq
  · intro hgeo
    obtain ⟨v, a, hv, _hev, ha, hid⟩ := hgeo
    have hv_eq : v = deriv u t := by
      have : HasDerivAt u v t := hv
      exact this.deriv.symm ▸ rfl
    have ha_eq : a = deriv (deriv u) t := by
      have : HasDerivAt (deriv u) a t := ha
      exact this.deriv.symm ▸ rfl
    rw [← hv_eq, ← ha_eq]
    exact hid

omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ)
    (hγ2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hgeo : HasGeodesicEquationAt (I := I) g γ t) :
    covDerivAlong (I := I) g γ
        (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ)) t = 0 := by
  classical
  set u : ℝ → E := chartCurve (I := I) (γ t) γ with hu_def
  set rep : ℝ → E :=
    chartRepAt (I := I) γ (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ)) t with hrep_def
  have hev_c2 : ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hγ2
  have hev_source : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt H (γ t)).source := by
    have : (chartAt H (γ t)).source ∈ 𝓝 (γ t) :=
      (chartAt H (γ t)).open_source.mem_nhds (mem_chart_source H (γ t))
    exact hγ2.continuousAt.preimage_mem_nhds this
  obtain ⟨U, hU_sub, hU_open, ht_U⟩ := eventually_nhds_iff.mp (hev_c2.and hev_source)
  have hUsub_c2 : ∀ s ∈ U, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s := fun s hs => (hU_sub s hs).1
  have hUsub_source : ∀ s ∈ U, γ s ∈ (chartAt H (γ t)).source := fun s hs => (hU_sub s hs).2
  have hU_nhds : U ∈ 𝓝 t := hU_open.mem_nhds ht_U
  have hu_cdiffOn : ContDiffOn ℝ 2 u U := by
    have h_comp_mdiff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 ((extChartAt I (γ t)) ∘ γ) U := by
      have hφ : ContMDiffOn I 𝓘(ℝ, E) 2 (extChartAt I (γ t)) (chartAt H (γ t)).source :=
        contMDiffOn_extChartAt (I := I) (n := 2) (x := γ t)
      have hγU : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ U := fun s hs => (hUsub_c2 s hs).contMDiffWithinAt
      have hmaps : MapsTo γ U (chartAt H (γ t)).source := fun s hs => hUsub_source s hs
      exact hφ.comp hγU hmaps
    have hfun : u = ((extChartAt I (γ t)) ∘ γ) := rfl
    rw [hfun]; exact contMDiffOn_iff_contDiffOn.mp h_comp_mdiff
  have hderiv_u_cdiffOn : ContDiffOn ℝ 1 (deriv u) U :=
    hu_cdiffOn.deriv_of_isOpen hU_open (by norm_num)
  have hu_diffAt : DifferentiableAt ℝ u t :=
    (hu_cdiffOn.differentiableOn (by norm_num) t ht_U).differentiableAt hU_nhds
  have hu_hasDerivAt : HasDerivAt u (deriv u t) t := hu_diffAt.hasDerivAt
  have hu_diffOn : DifferentiableOn ℝ u U := hu_cdiffOn.differentiableOn (by norm_num)
  have hu_eventually_hasDerivAt : ∀ᶠ s in 𝓝 t, HasDerivAt u (deriv u s) s := by
    filter_upwards [hU_nhds] with s hs
    exact ((hu_diffOn s hs).differentiableAt (hU_open.mem_nhds hs)).hasDerivAt
  have hderiv_u_diffAt : DifferentiableAt ℝ (deriv u) t :=
    (hderiv_u_cdiffOn.differentiableOn (by norm_num) t ht_U).differentiableAt hU_nhds
  have hderiv_u_hasDerivAt : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
    hderiv_u_diffAt.hasDerivAt
  have hrep_eqOn : EqOn rep (deriv u) U := by
    intro s hs
    have hs_source : γ s ∈ (chartAt H (γ t)).source := hUsub_source s hs
    have hs_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s :=
      (hUsub_c2 s hs).mdifferentiableAt (by decide)
    rw [hrep_def, chartRepAt_apply]
    rw [MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
      (I := I) (M := M) (γ := γ) hs_mdiff (γ t) (t := s) hs_source]
    rfl
  have hrep_eq : rep =ᶠ[𝓝 t] deriv u := hrep_eqOn.eventuallyEq_of_mem hU_nhds
  have hrep_t : rep t = deriv u t := hrep_eq.eq_of_nhds
  have hderiv_rep_t : deriv rep t = deriv (deriv u) t := hrep_eq.deriv_eq
  have hchart :
      chartCovDerivAlong (I := I) g (γ t) γ rep t =
        deriv (deriv u) t +
          chartChristoffelContraction (I := I) g (γ t) (deriv u t) (deriv u t)
            (extChartAt I (γ t) (γ t)) := by
    rw [chartCovDerivAlong_def]
    rw [hderiv_rep_t, hrep_t]
    rfl
  rw [covDerivAlong_eq_zero_iff (I := I) g γ
    (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ)) t]
  change chartCovDerivAlong (I := I) g (γ t) γ rep t = 0
  rw [hchart]
  obtain ⟨v, a, hv, _hev, ha, hid⟩ := hgeo
  have hv_eq : v = deriv u t := by
    have : HasDerivAt u v t := hv
    exact this.deriv.symm ▸ rfl
  have ha_eq : a = deriv (deriv u) t := by
    have : HasDerivAt (deriv u) a t := ha
    exact this.deriv.symm ▸ rfl
  rw [← hv_eq, ← ha_eq]
  exact hid

def chartRepAtBase (β : M) (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) : ℝ → E :=
  fun s => (trivializationAt E (TangentSpace I) β).continuousLinearMapAt ℝ (γ s) (V s)

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartRepAtBase_apply (β : M) (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (s : ℝ) :
    chartRepAtBase (I := I) β γ V s =
      (trivializationAt E (TangentSpace I) β).continuousLinearMapAt ℝ (γ s) (V s) := rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem contDiffAt_chartRepAtBase {n : ℕ∞} {γ : ℝ → M}
    {V : ∀ s, TangentSpace I (γ s)} (β : M) {x : ℝ}
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n
      (fun s => (TotalSpace.mk' E (γ s) (V s) : TangentBundle I M)) x)
    (hβ : γ x ∈ (chartAt H β).source) :
    ContDiffAt ℝ n (chartRepAtBase β γ V) x := by
  let e := trivializationAt E (TangentSpace I) β
  have hmem : γ x ∈ e.baseSet := by rwa [TangentBundle.trivializationAt_baseSet]
  have hγ := (contMDiffAt_tangentField_iff.mp hV).1
  have hread := ((e.contMDiffAt_iff (e.mem_source.mpr hmem)).mp hV).2
  have heq : chartRepAtBase β γ V =ᶠ[𝓝 x]
      (fun s => (e (TotalSpace.mk' E (γ s) (V s))).2) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hmem)] with s hs
    exact e.continuousLinearMapAt_apply_of_mem ℝ hs (V s)
  exact hread.contDiffAt.congr_of_eventuallyEq heq


omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartRepAtBase_foot (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    chartRepAtBase (I := I) (γ t) γ V = chartRepAt (I := I) γ V t := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [Module.Finite ℝ E] in
private theorem trivCoord_comp_symmL_eq_transition [I.Boundaryless]
    (α β : M) {b : M}
    (hα : b ∈ (chartAt H α).source) (hβ : b ∈ (chartAt H β).source) (v : E) :
    (trivializationAt E (TangentSpace I) β).continuousLinearMapAt ℝ b
        ((trivializationAt E (TangentSpace I) α).symmL ℝ b v) =
      chartTransitionAt (I := I) α β (extChartAt I α b) v := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I) hβ,
    TangentBundle.symmL_trivializationAt_eq_core (I := I) hα]
  have hb_self : b ∈ (chartAt H b).source := mem_chart_source H b
  have hmem : b ∈ (tangentBundleCore I M).baseSet (achart H α)
      ∩ (tangentBundleCore I M).baseSet (achart H b)
      ∩ (tangentBundleCore I M).baseSet (achart H β) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [tangentBundleCore_baseSet]; exact hα
    · rw [tangentBundleCore_baseSet]; exact hb_self
    · rw [tangentBundleCore_baseSet]; exact hβ
  have hcomp := (tangentBundleCore I M).coordChange_comp
    (achart H α) (achart H b) (achart H β) b hmem v
  have hcc : ((tangentBundleCore I M).coordChange (achart H α) (achart H β) b) v =
      chartTransitionAt (I := I) α β (extChartAt I α b) v := by
    change tangentCoordChange I α β b v = _
    rw [tangentCoordChange_def, chartTransitionAt_def, chartTransitionMap_def]
    have hrange : (Set.range I : Set E) = Set.univ :=
      ModelWithCorners.Boundaryless.range_eq_univ (I := I)
    rw [hrange, fderivWithin_univ]
  rw [← hcc]
  exact hcomp

omit [NeZero (Module.finrank ℝ E)] in
theorem covDeriv_chartAt [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t))
    (t : ℝ) (β : M)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hβ : γ t ∈ (chartAt H β).source)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    (trivializationAt E (TangentSpace I) β).symmL ℝ (γ t)
        (chartCovDerivAlong (I := I) g β γ (chartRepAtBase (I := I) β γ V) t) =
      covDerivAlong (I := I) g γ V t := by
  classical
  set α : M := γ t with hα_def
  have hα : γ t ∈ (chartAt H α).source := mem_chart_source H (γ t)
  set uα : ℝ → E := chartCurve (I := I) α γ with huα_def
  set x : E := extChartAt I α (γ t) with hx_def
  have hxut : uα t = x := by rw [huα_def, chartCurve_def, hx_def]
  set xβ : E := chartTransitionMap (I := I) α β x with hxβ_def
  have hsrc : x ∈ chartTransitionSource (I := I) α β :=
    extChartAt_mem_chartTransitionSource (I := I) α β hα hβ
  have hxβ_eq : xβ = extChartAt I β (γ t) := by
    rw [hxβ_def, hx_def, chartTransitionMap_apply_extChartAt (I := I) α β hα]
  have hxβ_curve : xβ = chartCurve (I := I) β γ t := by rw [hxβ_eq, chartCurve_def]
  set repα : ℝ → E := chartRepAt (I := I) γ V t with hrepα_def
  set repβ : ℝ → E := chartRepAtBase (I := I) β γ V with hrepβ_def
  have huα_diff : DifferentiableAt ℝ uα t := by
    have hcomp := (mdifferentiableAt_extChartAt (I := I)
      (mem_chart_source H (γ t))).comp t hγ
    rw [mdifferentiableAt_iff_differentiableAt] at hcomp
    change DifferentiableAt ℝ (fun s : ℝ => extChartAt I α (γ s)) t
    exact hcomp
  have huα_hd : HasDerivAt uα (deriv uα t) t :=
    huα_diff.hasDerivAt
  have hrepα_hd : HasDerivAt repα (deriv repα t) t := hV.hasDerivAt
  set U : Set ℝ := γ ⁻¹' ((chartAt H α).source ∩ (chartAt H β).source) with hU_def
  have htU : t ∈ U := ⟨hα, hβ⟩
  have hU_nhds : U ∈ 𝓝 t :=
    hγ.continuousAt.preimage_mem_nhds
      (((chartAt H α).open_source.inter (chartAt H β).open_source).mem_nhds htU)
  have hrepβ_eq : repβ =ᶠ[𝓝 t]
      (fun s => chartTransitionAt (I := I) α β (uα s) (repα s)) := by
    filter_upwards [hU_nhds] with s hs
    obtain ⟨hsα, hsβ⟩ := hs
    have hbridge :
        (trivializationAt E (TangentSpace I) β).continuousLinearMapAt ℝ (γ s)
            ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s)
              ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (γ s) (V s))) =
          chartTransitionAt (I := I) α β (extChartAt I α (γ s))
            ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (γ s) (V s)) :=
      trivCoord_comp_symmL_eq_transition (I := I) α β hsα hsβ _
    have hround :
        (trivializationAt E (TangentSpace I) α).symmL ℝ (γ s)
            ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (γ s) (V s)) =
          V s := by
      have hmem : γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet]
        exact hsα
      exact (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt
        (R := ℝ) hmem (V s)
    rw [hround] at hbridge
    rw [hrepβ_def, chartRepAtBase_apply]
    rw [hrepα_def, chartRepAt_apply]
    rw [huα_def, chartCurve_def]
    exact hbridge
  have hrepβ_t : repβ t = chartTransitionAt (I := I) α β x (repα t) := by
    have := hrepβ_eq.eq_of_nhds
    rw [this, hxut]
  have huβ_eq : chartCurve (I := I) β γ =ᶠ[𝓝 t]
      (fun s => chartTransitionMap (I := I) α β (uα s)) := by
    filter_upwards [hU_nhds] with s hs
    obtain ⟨hsα, _⟩ := hs
    rw [chartCurve_def, huα_def, chartCurve_def]
    exact (chartTransitionMap_apply_extChartAt (I := I) α β hsα).symm
  have hTdiff : DifferentiableAt ℝ (chartTransitionMap (I := I) α β) x :=
    chartTransitionMap_differentiableAt (I := I) α β hsrc
  have huβ_hd : HasDerivAt (chartCurve (I := I) β γ)
      (chartTransitionAt (I := I) α β x (deriv uα t)) t := by
    have hcomp : HasDerivAt
        (fun s => chartTransitionMap (I := I) α β (uα s))
        (chartTransitionAt (I := I) α β x (deriv uα t)) t := by
      have hc : HasDerivAt (chartTransitionMap (I := I) α β ∘ uα)
          ((fderiv ℝ (chartTransitionMap (I := I) α β) (uα t)) (deriv uα t)) t :=
        hTdiff.hasFDerivAt.comp_hasDerivAt t huα_hd
      rw [chartTransitionAt_def]
      exact hc
    exact hcomp.congr_of_eventuallyEq huβ_eq
  have hderiv_uβ : deriv (chartCurve (I := I) β γ) t =
      chartTransitionAt (I := I) α β x (deriv uα t) := huβ_hd.deriv
  have hAdiff : DifferentiableAt ℝ
      (fun z => (chartTransitionAt (I := I) α β z : E →L[ℝ] E)) x := by
    have h_open : IsOpen (chartTransitionSource (I := I) α β) :=
      chartTransitionSource_isOpen (I := I) α β
    exact ((chartTransitionAt_smooth (I := I) α β).contDiffAt
      (h_open.mem_nhds hsrc)).differentiableAt (by simp)
  have hcA : HasDerivAt
      (fun s => (chartTransitionAt (I := I) α β (uα s) : E →L[ℝ] E))
      ((fderiv ℝ (fun z => chartTransitionAt (I := I) α β z) x) (deriv uα t)) t :=
    hAdiff.hasFDerivAt.comp_hasDerivAt t huα_hd
  have hrepβ_hd : HasDerivAt repβ
      (((fderiv ℝ (fun z => chartTransitionAt (I := I) α β z) x) (deriv uα t)) (repα t)
        + chartTransitionAt (I := I) α β x (deriv repα t)) t := by
    have hbase : HasDerivAt (fun s => chartTransitionAt (I := I) α β (uα s) (repα s))
        (((fderiv ℝ (fun z => chartTransitionAt (I := I) α β z) x) (deriv uα t)) (repα t)
          + chartTransitionAt (I := I) α β x (deriv repα t)) t :=
      hcA.clm_apply hrepα_hd
    exact hbase.congr_of_eventuallyEq hrepβ_eq
  have hderiv_repβ : deriv repβ t =
      ((fderiv ℝ (fun z => chartTransitionAt (I := I) α β z) x) (deriv uα t)) (repα t)
        + chartTransitionAt (I := I) α β x (deriv repα t) := hrepβ_hd.deriv
  have hmemα : γ t ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hα
  rw [covDerivAlong_def]
  rw [← (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt
    (R := ℝ) hmemα
    ((trivializationAt E (TangentSpace I) β).symmL ℝ (γ t)
      (chartCovDerivAlong (I := I) g β γ repβ t))]
  congr 1
  have hAcoord :
      (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (γ t)
          ((trivializationAt E (TangentSpace I) β).symmL ℝ (γ t)
            (chartCovDerivAlong (I := I) g β γ repβ t)) =
        chartTransitionAt (I := I) β α xβ
          (chartCovDerivAlong (I := I) g β γ repβ t) := by
    rw [trivCoord_comp_symmL_eq_transition (I := I) β α hβ hα
      (chartCovDerivAlong (I := I) g β γ repβ t)]
    rw [hxβ_eq]
  rw [hAcoord]
  set A : E →L[ℝ] E := chartTransitionAt (I := I) β α xβ with hA_def
  rw [chartCovDerivAlong_def]
  rw [map_add]
  have huβ_t : chartCurve (I := I) β γ t = xβ := hxβ_curve.symm
  rw [hderiv_repβ, hderiv_uβ, hrepβ_t, huβ_t]
  have hinv : (A.comp (chartTransitionAt (I := I) α β x)) = ContinuousLinearMap.id ℝ E := by
    rw [hA_def, hxβ_def]
    exact chartTransitionAt_comp_chartTransitionAt (I := I) α β hsrc
  have hcollapse : ∀ z : E, A (chartTransitionAt (I := I) α β x z) = z := by
    intro z
    have := congrArg (fun L : E →L[ℝ] E => L z) hinv
    simpa [ContinuousLinearMap.comp_apply] using this
  have hfoot :
      ((fderiv ℝ (fun z => chartTransitionAt (I := I) α β z) x) (deriv uα t)) (repα t) =
        chartTransitionAt (I := I) α β x
          (chartTransitionSecondDerivCorrection (I := I) α β (deriv uα t) (repα t) x) :=
    fderiv_chartTransitionAt_apply_eq_pushCorrection (I := I) α β hsrc (deriv uα t) (repα t)
  rw [map_add, hfoot, hcollapse, hcollapse]
  have htransform :
      chartChristoffelContraction (I := I) g α (deriv uα t) (repα t) x =
        chartTransitionAt (I := I) β α xβ
            (chartChristoffelContraction (I := I) g β
              (chartTransitionAt (I := I) α β x (deriv uα t))
              (chartTransitionAt (I := I) α β x (repα t)) xβ)
          + chartTransitionSecondDerivCorrection (I := I) α β (deriv uα t) (repα t) x := by
    have hxx : x = extChartAt I α (γ t) := hx_def
    rw [hxx]
    have h := chartChristoffelContraction_transform (I := I) g α β hα hβ
      (deriv uα t) (repα t)
    rw [← hxx, ← hxβ_def] at h
    exact h
  rw [show chartTransitionAt (I := I) β α xβ
        (chartChristoffelContraction (I := I) g β
          (chartTransitionAt (I := I) α β x (deriv uα t))
          (chartTransitionAt (I := I) α β x (repα t)) xβ)
      = chartChristoffelContraction (I := I) g α (deriv uα t) (repα t) x
          - chartTransitionSecondDerivCorrection (I := I) α β (deriv uα t) (repα t) x by
    rw [htransform]; abel]
  have hRHS : chartCovDerivAlong (I := I) g α γ repα t =
      deriv repα t + chartChristoffelContraction (I := I) g α (deriv uα t) (repα t) x := by
    rw [chartCovDerivAlong_def, ← huα_def, hxut]
  rw [hRHS]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_chart_foot_invariance [I.Boundaryless]
    {n : WithTop ℕ∞} (hn : n ≠ 0)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t))
    (t : ℝ) (β : M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ)
    (hβ : γ t ∈ (chartAt H β).source)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    (trivializationAt E (TangentSpace I) β).symmL ℝ (γ t)
        (chartCovDerivAlong (I := I) g β γ (chartRepAtBase (I := I) β γ V) t) =
      covDerivAlong (I := I) g γ V t :=
  covDeriv_chartAt (I := I) g γ V t β
    (hγ.contMDiffAt.mdifferentiableAt hn) hβ hV

omit [NeZero (Module.finrank ℝ E)] in
omit [Module.Finite ℝ E] in
theorem chartRep_base_diff [I.Boundaryless]
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t))
    (t : ℝ) (β : M)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hβ : γ t ∈ (chartAt H β).source)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    DifferentiableAt ℝ (chartRepAtBase (I := I) β γ V) t := by
  classical
  let α : M := γ t
  let uα : ℝ → E := chartCurve (I := I) α γ
  let x : E := extChartAt I α (γ t)
  let repα : ℝ → E := chartRepAt (I := I) γ V t
  let repβ : ℝ → E := chartRepAtBase (I := I) β γ V
  have hα : γ t ∈ (chartAt H α).source := mem_chart_source H (γ t)
  have hsrc : x ∈ chartTransitionSource (I := I) α β :=
    extChartAt_mem_chartTransitionSource (I := I) α β hα hβ
  have huα_diff : DifferentiableAt ℝ uα t := by
    change DifferentiableAt ℝ (extChartAt I (γ t) ∘ γ) t
    exact mdifferentiableAt_iff_differentiableAt.mp
      (mdifferentiableAt_iff_target.mp hγ).2
  have hU_nhds :
      γ ⁻¹' ((chartAt H α).source ∩ (chartAt H β).source) ∈ 𝓝 t :=
    hγ.continuousAt.preimage_mem_nhds
      (((chartAt H α).open_source.inter (chartAt H β).open_source).mem_nhds
        ⟨hα, hβ⟩)
  have hrepβ_eq : repβ =ᶠ[𝓝 t]
      (fun s => chartTransitionAt (I := I) α β (uα s) (repα s)) := by
    filter_upwards [hU_nhds] with s hs
    obtain ⟨hsα, hsβ⟩ := hs
    have hbridge :=
      trivCoord_comp_symmL_eq_transition (I := I) α β hsα hsβ
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
          (γ s) (V s))
    have hround :
        (trivializationAt E (TangentSpace I) α).symmL ℝ (γ s)
            ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
              (γ s) (V s)) = V s := by
      have hmem : γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet]
        exact hsα
      exact (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt
        (R := ℝ) hmem (V s)
    rw [hround] at hbridge
    simpa only [repα, repβ, chartRepAt_apply, chartRepAtBase_apply,
      uα, chartCurve] using hbridge
  have hAdiff : DifferentiableAt ℝ
      (fun y => (chartTransitionAt (I := I) α β y : E →L[ℝ] E)) x := by
    exact ((chartTransitionAt_smooth (I := I) α β).contDiffAt
      ((chartTransitionSource_isOpen (I := I) α β).mem_nhds hsrc)).differentiableAt
        (by simp)
  have huαt : uα t = x := by
    rfl
  have hAcomp : DifferentiableAt ℝ
      (fun s => (chartTransitionAt (I := I) α β (uα s) : E →L[ℝ] E)) t := by
    apply hAdiff.comp t
    simpa only [huαt] using huα_diff
  have hrepα : DifferentiableAt ℝ repα t := by
    simpa only [repα] using hV
  exact (hAcomp.clm_apply hrepα).congr_of_eventuallyEq hrepβ_eq

omit [NeZero (Module.finrank ℝ E)] in
omit [Module.Finite ℝ E] in
theorem chartRepAtBase_differentiableAt [I.Boundaryless]
    {n : WithTop ℕ∞} (hn : n ≠ 0)
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t))
    (t : ℝ) (β : M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ)
    (hβ : γ t ∈ (chartAt H β).source)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    DifferentiableAt ℝ (chartRepAtBase (I := I) β γ V) t :=
  chartRep_base_diff (I := I) γ V t β
    (hγ.contMDiffAt.mdifferentiableAt hn) hβ hV

omit [NeZero (Module.finrank ℝ E)] in
omit [Module.Finite ℝ E] in
theorem chartRep_diff_base [I.Boundaryless]
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t))
    (t : ℝ) (β : M)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hβ : γ t ∈ (chartAt H β).source)
    (hV : DifferentiableAt ℝ (chartRepAtBase (I := I) β γ V) t) :
    DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t := by
  classical
  let α : M := γ t
  let uβ : ℝ → E := chartCurve (I := I) β γ
  let xβ : E := extChartAt I β (γ t)
  let repα : ℝ → E := chartRepAt (I := I) γ V t
  let repβ : ℝ → E := chartRepAtBase (I := I) β γ V
  have hα : γ t ∈ (chartAt H α).source := mem_chart_source H (γ t)
  have hsrc : xβ ∈ chartTransitionSource (I := I) β α :=
    extChartAt_mem_chartTransitionSource (I := I) β α hβ hα
  have huβ_diff : DifferentiableAt ℝ uβ t := by
    have hcomp := (mdifferentiableAt_extChartAt (I := I) hβ).comp t hγ
    rw [mdifferentiableAt_iff_differentiableAt] at hcomp
    change DifferentiableAt ℝ (fun s : ℝ => extChartAt I β (γ s)) t
    exact hcomp
  have hU_nhds :
      γ ⁻¹' ((chartAt H β).source ∩ (chartAt H α).source) ∈ 𝓝 t :=
    hγ.continuousAt.preimage_mem_nhds
      (((chartAt H β).open_source.inter (chartAt H α).open_source).mem_nhds
        ⟨hβ, hα⟩)
  have hrepα_eq : repα =ᶠ[𝓝 t]
      (fun s => chartTransitionAt (I := I) β α (uβ s) (repβ s)) := by
    filter_upwards [hU_nhds] with s hs
    obtain ⟨hsβ, hsα⟩ := hs
    have hbridge :=
      trivCoord_comp_symmL_eq_transition (I := I) β α hsβ hsα
        ((trivializationAt E (TangentSpace I) β).continuousLinearMapAt ℝ
          (γ s) (V s))
    have hround :
        (trivializationAt E (TangentSpace I) β).symmL ℝ (γ s)
            ((trivializationAt E (TangentSpace I) β).continuousLinearMapAt ℝ
              (γ s) (V s)) = V s := by
      have hmem : γ s ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet]
        exact hsβ
      exact (trivializationAt E (TangentSpace I) β).symmL_continuousLinearMapAt
        (R := ℝ) hmem (V s)
    rw [hround] at hbridge
    simpa only [repα, repβ, chartRepAt_apply, chartRepAtBase_apply,
      uβ, chartCurve] using hbridge
  have hAdiff : DifferentiableAt ℝ
      (fun y => (chartTransitionAt (I := I) β α y : E →L[ℝ] E)) xβ := by
    exact ((chartTransitionAt_smooth (I := I) β α).contDiffAt
      ((chartTransitionSource_isOpen (I := I) β α).mem_nhds hsrc)).differentiableAt
        (by simp)
  have huβt : uβ t = xβ := by
    rfl
  have hAcomp : DifferentiableAt ℝ
      (fun s => (chartTransitionAt (I := I) β α (uβ s) : E →L[ℝ] E)) t := by
    apply hAdiff.comp t
    simpa only [huβt] using huβ_diff
  have hrepβ : DifferentiableAt ℝ repβ t := by
    simpa only [repβ] using hV
  exact (hAcomp.clm_apply hrepβ).congr_of_eventuallyEq hrepα_eq

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem chartRep_diff
    (γ : ℝ → M) (V : ∀ s, TangentSpace I (γ s))
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s : ℝ =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (γ s) (V s) : TangentBundle I M)))
    (t : ℝ) :
    DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t := by
  exact (mdifferentiableAt_tangentField_iff.mp
    ((hV.contMDiffAt (x := t)).mdifferentiableAt (by simp))).2

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartRepAt_sum {ι : Type*} (s : Finset ι) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    chartRepAt (I := I) γ (fun u => ∑ i ∈ s, V i u) t =
      fun u => ∑ i ∈ s, chartRepAt (I := I) γ (V i) t u := by
  funext u
  simp [chartRepAt, map_sum]

omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_sum {ι : Type*} (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (s : Finset ι) (V : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hV : ∀ i ∈ s, DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t) :
    covDerivAlong (I := I) g γ (fun u => ∑ i ∈ s, V i u) t =
      ∑ i ∈ s, covDerivAlong (I := I) g γ (V i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun u => ∑ i ∈ (∅ : Finset ι), V i u)
          = fun u => (0 : TangentSpace I (γ u)) := by
        funext u; simp
      rw [h0, covDerivAlong_zero, Finset.sum_empty]
  | insert i s hi ih =>
      have hVi := hV i (Finset.mem_insert_self i s)
      have hVtail : ∀ j ∈ s, DifferentiableAt ℝ (chartRepAt (I := I) γ (V j) t) t :=
        fun j hj => hV j (Finset.mem_insert_of_mem hj)
      have hVs : DifferentiableAt ℝ
          (chartRepAt (I := I) γ (fun u => ∑ j ∈ s, V j u) t) t := by
        rw [chartRepAt_sum]
        exact DifferentiableAt.fun_sum hVtail
      have hsplit : (fun u => ∑ j ∈ insert i s, V j u)
          = fun u => V i u + ∑ j ∈ s, V j u := by
        funext u; rw [Finset.sum_insert hi]
      rw [hsplit, covDerivAlong_add g γ _ _ t hVi hVs, ih hVtail,
        Finset.sum_insert hi]

omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_expand {ι : Type*} (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (s : Finset ι) (y : ι → ℝ → ℝ) (F : ι → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hy : ∀ i ∈ s, DifferentiableAt ℝ (y i) t)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (chartRepAt (I := I) γ (F i) t) t)
    (hpar : ∀ i ∈ s, covDerivAlong (I := I) g γ (F i) t = 0) :
    covDerivAlong (I := I) g γ (fun u => ∑ i ∈ s, y i u • F i u) t =
      ∑ i ∈ s, deriv (y i) t • F i t := by
  rw [covDerivAlong_sum g γ s (fun i u => y i u • F i u) t (fun i hi => by
    rw [chartRepAt_smulFun]
    exact (hy i hi).smul (hF i hi))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [covDerivAlong_smulFun g γ (y i) (F i) t (hy i hi) (hF i hi), hpar i hi,
    smul_zero, add_zero]

open DifferentialGeometry.Geometry.Operator (chartChristoffel chartChristoffel_contDiffOn_interior) in
open DifferentialGeometry.Integral.DivergenceTheorem in
omit [NeZero (Module.finrank ℝ E)] in
theorem contMDiffAt_covDerivAlong
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {m n : ℕ∞} (hmn : m + 1 ≤ n)
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n
      (fun s => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (γ s) (V s) : TangentBundle I M)) t) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent m
      (fun s => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (γ s) (covDerivAlong (I := I) g γ V s) : TangentBundle I M)) t := by
  classical
  have h1n : (1 : ℕ∞) ≤ n :=
    (le_add_of_nonneg_left (show (0 : ℕ∞) ≤ m from zero_le)).trans hmn
  have hmn₀ : m ≤ n :=
    (le_add_of_nonneg_right (show (0 : ℕ∞) ≤ 1 from zero_le)).trans hmn
  have hmn' : (m : WithTop ℕ∞) + 1 ≤ n := by exact_mod_cast hmn
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t :=
    (contMDiffAt_tangentField_iff.mp hV).1
  let Y : ℝ → E := chartRepAt (I := I) γ V t
  let u : ℝ → E := chartCurve (I := I) (γ t) γ
  have hY : ContDiffAt ℝ n Y t := (contMDiffAt_tangentField_iff.mp hV).2
  have hu : ContDiffAt ℝ n u t :=
    (contMDiffAt_iff_target.mp hγ).2.contDiffAt
  have hDY : ContDiffAt ℝ m (deriv Y) t := hY.derivWithin hmn'
  have hDu : ContDiffAt ℝ m (deriv u) t := hu.derivWithin hmn'
  have hnear : ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun r => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (γ r) (V r) : TangentBundle I M)) s :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
      (hV.of_le (WithTop.coe_le_coe.mpr h1n))
  have hsrc : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt H (γ t)).source :=
    hγ.continuousAt.preimage_mem_nhds
      ((chartAt H (γ t)).open_source.mem_nhds (mem_chart_source H (γ t)))
  have heq : chartRepAt (I := I) γ (fun s => covDerivAlong (I := I) g γ V s) t
      =ᶠ[𝓝 t] (fun s => chartCovDerivAlong (I := I) g (γ t) γ Y s) := by
    filter_upwards [hnear, hsrc] with s hs hssrc
    have hdiff := mdifferentiableAt_tangentField_iff.mp (hs.mdifferentiableAt one_ne_zero)
    rw [chartRepAt_apply, ← covDeriv_chartAt (I := I) g γ V s (γ t)
      hdiff.1 hssrc hdiff.2]
    have hmem : γ s ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hssrc
    rw [(trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt_symmL
      (R := ℝ) hmem]
    rfl
  have hΓ (i j k : Fin (Module.finrank ℝ E)) :
      ContDiffAt ℝ m (chartChristoffel (I := I) g (γ t) i j k) (u t) := by
    have htarget : extChartAt I (γ t) (γ t) ∈
        interior (extChartAt I (γ t)).target :=
      extChartAt_target_subset_interior_of_boundaryless (I := I) (γ t)
        ((extChartAt I (γ t)).map_source (mem_extChartAt_source (I := I) (γ t)))
    exact ((chartChristoffel_contDiffOn_interior (I := I) g (γ t) i j k).contDiffAt
      (isOpen_interior.mem_nhds htarget)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      ContDiff ℝ m (chartCoord (E := E) i) :=
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.contDiff
  have hcov : ContDiffAt ℝ m
      (fun s => chartCovDerivAlong (I := I) g (γ t) γ Y s) t := by
    change ContDiffAt ℝ m
      (fun s => deriv Y s + chartChristoffelContraction (I := I) g (γ t)
        (deriv u s) (Y s) (u s)) t
    refine hDY.add ?_
    unfold chartChristoffelContraction
    refine ContDiffAt.sum fun k _ => ?_
    apply ContDiffAt.smul_const
    refine ContDiffAt.sum fun i _ => ?_
    refine ContDiffAt.sum fun j _ => ?_
    exact (((hΓ i j k).comp t (hu.of_le (WithTop.coe_le_coe.mpr hmn₀))).mul
      ((hcoord i).contDiffAt.comp t hDu)).mul
        ((hcoord j).contDiffAt.comp t (hY.of_le (WithTop.coe_le_coe.mpr hmn₀)))
  exact contMDiffAt_tangentField_iff.mpr
    ⟨hγ.of_le (WithTop.coe_le_coe.mpr hmn₀), hcov.congr_of_eventuallyEq heq⟩

end CovariantDerivativeAlong

open CovariantDerivativeAlong

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem chartRep_congr_curve
    {γ γ' : ℝ → M}
    (V : ∀ s : ℝ, TangentSpace I (γ s))
    (V' : ∀ s : ℝ, TangentSpace I (γ' s)) {t : ℝ}
    (hγ : γ =ᶠ[𝓝 t] γ')
    (hV : ∀ᶠ s in 𝓝 t, (V s : E) = (V' s : E)) :
    chartRepAt (I := I) γ V t =ᶠ[𝓝 t] chartRepAt (I := I) γ' V' t := by
  have hfoot : γ t = γ' t := hγ.eq_of_nhds
  have hkey : ∀ (x y : M), x = y →
      ∀ (v : TangentSpace I x) (v' : TangentSpace I y),
        (v : E) = (v' : E) →
        (trivializationAt E (TangentSpace I) (γ' t)).continuousLinearMapAt ℝ x v =
          (trivializationAt E (TangentSpace I) (γ' t)).continuousLinearMapAt ℝ y v' := by
    intro x y hxy
    subst hxy
    intro v v' hvv'
    have hvv : v = v' := hvv'
    rw [hvv]
  filter_upwards [hγ, hV] with s hsγ hsV
  rw [chartRepAt_apply, chartRepAt_apply, hfoot]
  exact hkey _ _ hsγ _ _ hsV

omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_congr_curve
    (g : SmoothRiemannianMetric I M) {γ γ' : ℝ → M}
    (V : ∀ s : ℝ, TangentSpace I (γ s))
    (V' : ∀ s : ℝ, TangentSpace I (γ' s)) {t : ℝ}
    (hγ : γ =ᶠ[𝓝 t] γ')
    (hV : ∀ᶠ s in 𝓝 t, (V s : E) = (V' s : E)) :
    (covDerivAlong (I := I) g γ V t : E) =
      (covDerivAlong (I := I) g γ' V' t : E) := by
  have hfoot : γ t = γ' t := hγ.eq_of_nhds
  have hcurve : chartCurve (I := I) (γ' t) γ =ᶠ[𝓝 t]
      chartCurve (I := I) (γ' t) γ' := by
    filter_upwards [hγ] with s hs
    simp only [chartCurve_def]
    rw [hs]
  have hrep : chartRepAt (I := I) γ V t =ᶠ[𝓝 t]
      chartRepAt (I := I) γ' V' t :=
    chartRep_congr_curve (I := I) V V' hγ hV
  rw [covDerivAlong_def, covDerivAlong_def]
  rw [show (trivializationAt E (TangentSpace I) (γ t)).symmL ℝ (γ t) =
        (trivializationAt E (TangentSpace I) (γ' t)).symmL ℝ (γ' t) from by
      rw [hfoot]]
  rw [show γ t = γ' t from hfoot]
  congr 1
  rw [chartCovDerivAlong_def, chartCovDerivAlong_def]
  rw [hrep.deriv_eq, hrep.eq_of_nhds, hcurve.deriv_eq, hcurve.eq_of_nhds]

omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_const
    (g : SmoothRiemannianMetric I M) (p : M)
    (V : ℝ → TangentSpace I p) (t : ℝ)
    (hV : DifferentiableAt ℝ (fun s ↦ (V s : E)) t) :
    (covDerivAlong (I := I) g (fun _ : ℝ ↦ p) V t : E) =
      deriv (fun s ↦ (V s : E)) t := by
  classical
  let L : TangentSpace I p →L[ℝ] E :=
    (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p
  have hrep : chartRepAt (I := I) (fun _ : ℝ ↦ p) V t =
      fun s : ℝ ↦ L (V s) := by
    funext s
    rw [chartRepAt_apply]
  have hcurve_deriv : deriv (chartCurve (I := I) p (fun _ : ℝ ↦ p)) t = 0 := by
    have hc : chartCurve (I := I) p (fun _ : ℝ ↦ p) =
        fun _ : ℝ ↦ extChartAt I p p := by
      funext s
      rw [chartCurve_def]
    rw [hc]
    exact deriv_const t _
  have hsecderiv : HasDerivAt (fun s : ℝ ↦ L (V s))
      (L (deriv (fun s ↦ (V s : E)) t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hV.hasDerivAt
  have hmem : p ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p
  rw [covDerivAlong_def, chartCovDerivAlong_def, hrep, hcurve_deriv,
    chartChristoffelContraction_zero_left, add_zero, hsecderiv.deriv]
  exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt
    (R := ℝ) hmem (deriv (fun s ↦ (V s : E)) t)

end Riemannian
end Geometry
end DifferentialGeometry

end


open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sectionAlongCurve_mdifferentiableAt_totalSpace
    (γ : ℝ → M) (Z : ∀ r, TangentSpace I (γ r)) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hZ : DifferentiableAt ℝ (chartRepAt (I := I) γ Z t) t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun s => (⟨γ s, Z s⟩ : TangentBundle I M)) t := by
  rw [mdifferentiableAt_totalSpace]
  refine ⟨hγ, ?_⟩
  apply (mdifferentiableAt_iff_differentiableAt.mpr hZ).congr_of_eventuallyEq
  filter_upwards [hγ.continuousAt
    ((trivializationAt E (TangentSpace I) (γ t)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))] with s hs
  exact ((trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt_apply_of_mem
    ℝ hs (Z s)).symm

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Derivative/CovariantDerivativeAlong.lean ======
