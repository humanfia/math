-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/MetricCoord.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/Model.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/Christoffel.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
import Submission.DG.Geometry.Coordinates.MetricCompatibility.Inverse

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/MetricCoord.lean ======
section


set_option autoImplicit false

noncomputable section


namespace DifferentialGeometry.Geometry.Connection

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metric_coordinateFrame_component_contMDiffAt_of_mem
    (g : SmoothRiemannianMetric I M) (x₀ : M) {x : M}
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun p : M =>
        g.inner p (coordinateFrameAt (I := I) x₀ i p)
          (coordinateFrameAt (I := I) x₀ j p)) x := by
  have hg :
      ContMDiffAt I
        (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
        (fun p : M =>
          (⟨p, g.inner p⟩ :
            TotalSpace (E →L[Real] E →L[Real] Real)
              (fun p : M =>
                TangentSpace I p →L[Real] TangentSpace I p →L[Real] Real)))
        x :=
    (g.contMDiff.contMDiffAt (x := x)).of_le (by simp)
  have hi :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (fun p : M =>
          (⟨p, coordinateFrameAt (I := I) x₀ i p⟩ :
            TotalSpace E (TangentSpace I : M -> Type _))) x :=
    (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
      (coordinateFrameSet_open (I := I) x₀)
      hx i
  have hj :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (fun p : M =>
          (⟨p, coordinateFrameAt (I := I) x₀ j p⟩ :
            TotalSpace E (TangentSpace I : M -> Type _))) x :=
    (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
      (coordinateFrameSet_open (I := I) x₀)
      hx j
  have htotal :
      ContMDiffAt I (I.prod 𝓘(Real, Real)) ∞
        (fun p : M =>
          (⟨p,
            g.inner p (coordinateFrameAt (I := I) x₀ i p)
              (coordinateFrameAt (I := I) x₀ j p)⟩ :
            TotalSpace Real (Bundle.Trivial M Real))) x :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) hg hi hj
  rw [contMDiffAt_totalSpace] at htotal
  exact htotal.2


omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metric_coordinateFrame_component_contMDiffAt
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun p : M =>
        g.inner p (coordinateFrameAt (I := I) x₀ i p)
          (coordinateFrameAt (I := I) x₀ j p)) x₀ :=
  metric_coordinateFrame_component_contMDiffAt_of_mem
    (I := I) g x₀ (coordinateFrameAt_mem (I := I) x₀) i j

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metric_coordinateFrame_component_directional_contMDiffAt
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (a i j : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun p : M =>
        mvfderiv (I := I)
          (fun q : M =>
            g.inner q (coordinateFrameAt (I := I) x₀ i q)
              (coordinateFrameAt (I := I) x₀ j q))
          p (coordinateFrameAt (I := I) x₀ a p)) x₀ := by
  have hf := metric_coordinateFrame_component_contMDiffAt
    (I := I) g x₀ i j
  have ha :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (fun p : M =>
          (⟨p, coordinateFrameAt (I := I) x₀ a p⟩ :
            TotalSpace E (TangentSpace I : M -> Type _))) x₀ :=
    (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
      (coordinateFrameSet_open (I := I) x₀)
      (coordinateFrameAt_mem (I := I) x₀) a
  exact mvfderiv_apply_contMDiffAt_of_section
    (I := I) (f := fun q : M =>
      g.inner q (coordinateFrameAt (I := I) x₀ i q)
        (coordinateFrameAt (I := I) x₀ j q))
    (X := coordinateFrameAt (I := I) x₀ a) hf ha
end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/MetricCoord.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/Model.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section


namespace DifferentialGeometry.Geometry.Connection

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

noncomputable def metricFlatContinuousEquiv
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    E ≃L[Real] (E →L[Real] Real) :=
  Tensor.Coordinates.metricFlatContinuousEquiv (I := I) g x₀

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatContinuousEquiv_apply
    (g : SmoothRiemannianMetric I M) (x₀ : M) (v w : E) :
    ((metricFlatContinuousEquiv (I := I) g x₀) v) w =
      g.inner x₀
        ((trivializationAt E (TangentSpace I) x₀).symmL Real x₀ v)
        ((trivializationAt E (TangentSpace I) x₀).symmL Real x₀ w) :=
  Tensor.Coordinates.metricFlatContinuousEquiv_apply (I := I) g x₀ v w

noncomputable def metricFlatModelInChart
    (g : SmoothRiemannianMetric I M) (x₀ : M) (y : E) :
    E →L[Real] E →L[Real] Real :=
  Tensor.Coordinates.metricFlatModelInChart (I := I) g x₀ y

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_center_eq
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ x₀) =
      (metricFlatContinuousEquiv (I := I) g x₀ :
        E →L[Real] (E →L[Real] Real)) :=
  Tensor.Coordinates.metricFlatModelInChart_center_eq (I := I) g x₀

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_center_isInvertible
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    (metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ x₀)).IsInvertible := by
  rw [metricFlatModelInChart_center_eq (I := I) g x₀]
  exact ContinuousLinearMap.isInvertible_equiv


omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_contDiffWithinAt
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    ContDiffWithinAt Real ∞
      (metricFlatModelInChart (I := I) g x₀)
      (Set.range I) (extChartAt I x₀ x₀) := by
  let e := trivializationAt (E →L[Real] E →L[Real] Real)
      (fun p : M => TangentSpace I p →L[Real] TangentSpace I p →L[Real] Real) x₀
  have hg :
      ContMDiffAt I
        (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
        (fun p : M =>
          (⟨p, g.inner p⟩ :
            TotalSpace (E →L[Real] E →L[Real] Real)
              (fun p : M =>
                TangentSpace I p →L[Real] TangentSpace I p →L[Real] Real)))
        x₀ :=
    (g.contMDiff.contMDiffAt (x := x₀)).of_le (by simp)
  have hcoord :
      ContMDiffAt I 𝓘(Real, E →L[Real] E →L[Real] Real) ∞
        (fun p : M => (e ⟨p, g.inner p⟩).2) x₀ :=
    by
      rw [contMDiffAt_totalSpace] at hg
      simpa [e] using hg.2
  have hsymm :
      ContMDiffWithinAt 𝓘(Real, E) I ∞ (extChartAt I x₀).symm
        (Set.range I) (extChartAt I x₀ x₀) := by
    simpa using
      contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := ∞) x₀
  have hcenter :
      (extChartAt I x₀).symm (extChartAt I x₀ x₀) = x₀ :=
    (extChartAt I x₀).left_inv (mem_extChartAt_source (I := I) x₀)
  have hcoord_center :
      ContMDiffAt I 𝓘(Real, E →L[Real] E →L[Real] Real) ∞
        (fun p : M => (e ⟨p, g.inner p⟩).2)
        ((extChartAt I x₀).symm (extChartAt I x₀ x₀)) := by
    simpa [hcenter] using hcoord
  have hcomp :
      ContMDiffWithinAt 𝓘(Real, E)
        𝓘(Real, E →L[Real] E →L[Real] Real) ∞
        ((fun p : M => (e ⟨p, g.inner p⟩).2) ∘ (extChartAt I x₀).symm)
        (Set.range I) (extChartAt I x₀ x₀) :=
    hcoord_center.comp_contMDiffWithinAt
      (x := extChartAt I x₀ x₀) hsymm
  exact hcomp.contDiffWithinAt

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_apply_of_target
    (g : SmoothRiemannianMetric I M) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (v w : E) :
    metricFlatModelInChart (I := I) g x₀ y v w =
      g.inner ((extChartAt I x₀).symm y)
        ((trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real
          ((extChartAt I x₀).symm y) v)
        ((trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real
          ((extChartAt I x₀).symm y) w) := by
  let p : M := (extChartAt I x₀).symm y
  have hp_source : p ∈ (extChartAt I x₀).source := by
    simpa [p] using (extChartAt I x₀).map_target hy
  have hp_frame : p ∈ coordinateFrameSet (I := I) x₀ := by
    simpa [coordinateFrameSet, coordinateTrivializationAt, extChartAt_source] using hp_source
  have hpy : extChartAt I x₀ p = y := by
    simpa [p] using (extChartAt I x₀).right_inv hy
  have hcenter : (extChartAt I x₀).symm (extChartAt I x₀ p) = p :=
    (extChartAt I x₀).left_inv hp_source
  rw [← hpy, hcenter]
  exact Tensor.Coordinates.flatChart_apply (I := I) g x₀ hp_frame v w


omit [SigmaCompactSpace M] [T2Space M] in
theorem inverseMetricFlatModelInChart_contDiffWithinAt
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    ContDiffWithinAt Real ∞
      (fun y : E =>
        ContinuousLinearMap.inverse
          (metricFlatModelInChart (I := I) g x₀ y))
      (Set.range I) (extChartAt I x₀ x₀) := by
  exact
    (metricFlatModelInChart_center_isInvertible (I := I) g x₀).contDiffAt_map_inverse
      |>.comp_contDiffWithinAt
        (x := extChartAt I x₀ x₀)
        (metricFlatModelInChart_contDiffWithinAt (I := I) g x₀)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_contDiffWithinAt_of_mem
    (g : SmoothRiemannianMetric I M) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    ContDiffWithinAt Real ∞
      (metricFlatModelInChart (I := I) g x₀)
      (Set.range I) y := by
  let e := trivializationAt E (TangentSpace I : M -> Type _) x₀
  let b := Module.finBasis Real E
  let p : M := (extChartAt I x₀).symm y
  have hp_source : p ∈ (extChartAt I x₀).source := by
    simpa [p] using (extChartAt I x₀).map_target hy
  have hpE : p ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp_source
  have hlocal :
      ContMDiffAt I 𝓘(Real, E →L[Real] E →L[Real] Real) ∞
        (fun p : M => localMetricFlatBasis (I := I) e b g p) p :=
    localMetricFlatBasis_contMDiffAt (I := I) e b g hpE
  have hsymm :
      ContMDiffWithinAt 𝓘(Real, E) I ∞ (extChartAt I x₀).symm
        (Set.range I) y := by
    simpa using
      contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hy
  have hcomp :
      ContMDiffWithinAt 𝓘(Real, E)
        𝓘(Real, E →L[Real] E →L[Real] Real) ∞
        ((fun p : M => localMetricFlatBasis (I := I) e b g p) ∘
          (extChartAt I x₀).symm)
        (Set.range I) y :=
    hlocal.comp_contMDiffWithinAt (x := y) hsymm
  have heq :
      metricFlatModelInChart (I := I) g x₀ =ᶠ[𝓝[Set.range I] y]
        fun y' : E =>
          localMetricFlatBasis (I := I) e b g ((extChartAt I x₀).symm y') := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem (I := I) hy] with y' hy'
    have hp'_source : (extChartAt I x₀).symm y' ∈ (extChartAt I x₀).source :=
      (extChartAt I x₀).map_target hy'
    have hp'E : (extChartAt I x₀).symm y' ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp'_source
    ext v w
    calc
      metricFlatModelInChart (I := I) g x₀ y' v w =
          g.inner ((extChartAt I x₀).symm y')
            (e.symmL Real ((extChartAt I x₀).symm y') v)
            (e.symmL Real ((extChartAt I x₀).symm y') w) := by
            simpa [e] using metricFlatModelInChart_apply_of_target
              (I := I) g x₀ hy' v w
      _ =
          localMetricFlatBasis (I := I) e b g ((extChartAt I x₀).symm y') v w := by
            rw [localMetricFlatBasis_eq_inner (I := I) e b g hp'E v w]
  exact hcomp.contDiffWithinAt.congr_of_eventuallyEq heq
    (heq.self_of_nhdsWithin (extChartAt_target_subset_range x₀ hy))


omit [SigmaCompactSpace M] [T2Space M] in
theorem inverseMetricFlatModelInChart_component_contDiffWithinAt
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (k l : CoordinateIdx (𝕜 := Real) E) :
    ContDiffWithinAt Real ∞
      (fun y : E =>
        (Module.finBasis Real E).coord k
          ((ContinuousLinearMap.inverse
              (metricFlatModelInChart (I := I) g x₀ y))
            (LinearMap.toContinuousLinearMap
              ((Module.finBasis Real E).coord l))))
      (Set.range I) (extChartAt I x₀ x₀) := by
  let εl : E →L[Real] Real :=
    LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord l)
  let εk : E →L[Real] Real :=
    LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord k)
  have hinv := inverseMetricFlatModelInChart_contDiffWithinAt (I := I) g x₀
  have happ :
      ContDiffWithinAt Real ∞
        (fun y : E =>
          (ContinuousLinearMap.inverse
              (metricFlatModelInChart (I := I) g x₀ y)) εl)
        (Set.range I) (extChartAt I x₀ x₀) := by
    simpa [εl] using hinv.clm_apply contDiffWithinAt_const
  simpa [εk, εl] using (contDiffWithinAt_const (c := εk)).clm_apply happ

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem inverseMetricFlatModelInChart_component_center_eq_symm
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    (Module.finBasis Real E).coord i
        ((ContinuousLinearMap.inverse
            (metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ x₀)))
          (LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord j))) =
      (Module.finBasis Real E).coord j
        ((ContinuousLinearMap.inverse
            (metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ x₀)))
          (LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord i))) := by
  simpa only [metricFlatModelInChart,
    Tensor.Coordinates.inverseMetricFlatModelInChartComponent] using
    Tensor.Coordinates.inverseMetricFlatModelInChart_component_center_eq_symm
      (I := I) g x₀ i j

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem inverseMetricFlatModelInChart_metricInverseInBasis_center
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    MetricInverseInBasis (I := I) g x₀ (coordinateFrameAtToBasis (I := I) x₀)
      (fun k l : CoordinateIdx (𝕜 := Real) E =>
        (Module.finBasis Real E).coord k
          ((ContinuousLinearMap.inverse
              (metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ x₀)))
            (LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord l)))) := by
  simpa only [metricFlatModelInChart,
    Tensor.Coordinates.inverseMetricFlatModelInChartComponent] using
    Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g x₀

noncomputable def metricFlatModelInChartComponent
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (i j : CoordinateIdx (𝕜 := Real) E) (y : E) : Real :=
  metricFlatModelInChart (I := I) g x₀ y
    ((Module.finBasis Real E) i) ((Module.finBasis Real E) j)
end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/Model.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/Christoffel.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section


namespace DifferentialGeometry.Geometry.Connection

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_component_center
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    metricFlatModelInChartComponent (I := I) g x₀ i j (extChartAt I x₀ x₀) =
      g.inner x₀ (coordinateFrameAt (I := I) x₀ i x₀)
        (coordinateFrameAt (I := I) x₀ j x₀) := by
  rw [metricFlatModelInChartComponent, metricFlatModelInChart_center_eq]
  have hsrc : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hframe (k : CoordinateIdx (𝕜 := Real) E) :
      coordinateFrameAt (I := I) x₀ k x₀ =
        (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL Real x₀
          ((Module.finBasis Real E) k) := by
    rw [coordinateFrameAt_apply_of_mem (I := I) (coordinateFrameAt_mem (I := I) x₀)]
    rw [TangentBundle.symmL_trivializationAt (I := I) (𝕜 := Real) hsrc]
    rfl
  rw [hframe i, hframe j]
  exact metricFlatContinuousEquiv_apply (I := I) g x₀ _ _

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem metricFlatModelInChart_component_eq_coord_component_comp_eventually_of_mem
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (i j : CoordinateIdx (𝕜 := Real) E) {y₀ : E}
    (hy₀ : y₀ ∈ (extChartAt I x₀).target) :
    metricFlatModelInChartComponent (I := I) g x₀ i j
      =ᶠ[𝓝[Set.range I] y₀]
      fun y : E =>
        g.inner ((extChartAt I x₀).symm y)
          (coordinateFrameAt (I := I) x₀ i ((extChartAt I x₀).symm y))
          (coordinateFrameAt (I := I) x₀ j ((extChartAt I x₀).symm y)) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem (I := I) hy₀] with y hy
  have hy_source : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hy
  have hy_base : (extChartAt I x₀).symm y ∈ coordinateFrameSet (I := I) x₀ := by
    simpa [coordinateFrameSet, coordinateTrivializationAt] using hy_source
  have hframe (k : CoordinateIdx (𝕜 := Real) E) :
      coordinateFrameAt (I := I) x₀ k ((extChartAt I x₀).symm y) =
        (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL Real
          ((extChartAt I x₀).symm y) ((Module.finBasis Real E) k) := by
    rw [coordinateFrameAt_apply_of_mem (I := I) hy_base]
    rw [TangentBundle.symmL_trivializationAt (I := I) (𝕜 := Real) hy_source]
    rw [(extChartAt I x₀).right_inv hy]
    rfl
  unfold metricFlatModelInChartComponent
  rw [metricFlatModelInChart_apply_of_target (I := I) g x₀ hy,
    ← hframe i, ← hframe j]


omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_component_contDiffWithinAt
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    ContDiffWithinAt Real ∞
      (metricFlatModelInChartComponent (I := I) g x₀ i j)
      (Set.range I) (extChartAt I x₀ x₀) := by
  have h := metricFlatModelInChart_contDiffWithinAt (I := I) g x₀
  have hi :
      ContDiffWithinAt Real ∞
        (fun y : E =>
          metricFlatModelInChart (I := I) g x₀ y ((Module.finBasis Real E) i))
        (Set.range I) (extChartAt I x₀ x₀) := by
    simpa using h.clm_apply contDiffWithinAt_const
  have hj : ContDiffWithinAt Real ∞
      (fun y : E => metricFlatModelInChart (I := I) g x₀ y
        ((Module.finBasis Real E) i) ((Module.finBasis Real E) j))
      (Set.range I) (extChartAt I x₀ x₀) :=
    hi.clm_apply (contDiffWithinAt_const (c := (Module.finBasis Real E) j))
  change ContDiffWithinAt Real ∞
    (metricFlatModelInChartComponent (I := I) g x₀ i j)
    (Set.range I) (extChartAt I x₀ x₀) at hj
  exact hj

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_component_deriv_center
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (a i j : CoordinateIdx (𝕜 := Real) E) :
    fderivWithin Real
        (metricFlatModelInChartComponent (I := I) g x₀ i j)
        (Set.range I) (extChartAt I x₀ x₀) ((Module.finBasis Real E) a) =
      directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ a)
        (fun y : M =>
          g.inner y (coordinateFrameAt (I := I) x₀ i y)
            (coordinateFrameAt (I := I) x₀ j y)) x₀ := by
  let z₀ : E := extChartAt I x₀ x₀
  let f : M -> Real := fun y : M =>
    g.inner y (coordinateFrameAt (I := I) x₀ i y)
      (coordinateFrameAt (I := I) x₀ j y)
  have hzRange : z₀ ∈ Set.range I := by
    exact extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀)
  have heq :
      metricFlatModelInChartComponent (I := I) g x₀ i j
        =ᶠ[𝓝[Set.range I] z₀]
        writtenInExtChartAt I 𝓘(Real, Real) x₀ f := by
    have h :=
      metricFlatModelInChart_component_eq_coord_component_comp_eventually_of_mem
        (I := I) g x₀ i j (mem_extChartAt_target (I := I) x₀)
    change metricFlatModelInChartComponent (I := I) g x₀ i j
      =ᶠ[𝓝[Set.range I] z₀]
        writtenInExtChartAt I 𝓘(Real, Real) x₀ f at h
    exact h
  have hfd :
      fderivWithin Real
          (metricFlatModelInChartComponent (I := I) g x₀ i j)
          (Set.range I) z₀ =
        fderivWithin Real
          (writtenInExtChartAt I 𝓘(Real, Real) x₀ f)
          (Set.range I) z₀ :=
    heq.fderivWithin_eq_of_mem hzRange
  have hf_md : MDifferentiableAt I 𝓘(Real, Real) f x₀ :=
    (metric_coordinateFrame_component_contMDiffAt (I := I) g x₀ i j).mdifferentiableAt
      (by simp)
  have hframe_center :
      coordinateFrameAt (I := I) x₀ a x₀ = (Module.finBasis Real E) a := by
    rw [← coordinateFrameAt_toBasis_apply (I := I) x₀ a]
    rw [coordinateFrameAt_toBasis_eq_finBasis (I := I) x₀]
    rfl
  unfold directionalDerivAlong mvfderiv
  change
    fderivWithin Real
        (metricFlatModelInChartComponent (I := I) g x₀ i j)
        (Set.range I) z₀ ((Module.finBasis Real E) a) =
      (mfderiv I 𝓘(Real, Real) f x₀) (coordinateFrameAt (I := I) x₀ a x₀)
  rw [hframe_center, hf_md.mfderiv, hfd]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_component_deriv_contDiffWithinAt
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (a i j : CoordinateIdx (𝕜 := Real) E) :
    ContDiffWithinAt Real ∞
      (fun y : E =>
        fderivWithin Real
          (metricFlatModelInChartComponent (I := I) g x₀ i j)
          (Set.range I) y ((Module.finBasis Real E) a))
      (Set.range I) (extChartAt I x₀ x₀) := by
  have hf :=
    metricFlatModelInChart_component_contDiffWithinAt (I := I) g x₀ i j
  have hconst :
      ContDiffWithinAt Real ∞
        (fun _ : E => (Module.finBasis Real E) a)
        (Set.range I) (extChartAt I x₀ x₀) :=
    contDiffWithinAt_const
  exact hf.fderivWithin_right_apply hconst I.uniqueDiffOn (by simp)
    (extChartAt_target_subset_range x₀ (mem_extChartAt_target (I := I) x₀))


noncomputable def leviCivitaChristoffelModelRHS
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (i j k : CoordinateIdx (𝕜 := Real) E) (y : E) : Real :=
  (1 / 2 : Real) *
    ∑ l : CoordinateIdx (𝕜 := Real) E,
      ((Module.finBasis Real E).coord k
        ((ContinuousLinearMap.inverse
            (metricFlatModelInChart (I := I) g x₀ y))
          (LinearMap.toContinuousLinearMap
            ((Module.finBasis Real E).coord l)))) *
        (fderivWithin Real
            (metricFlatModelInChartComponent (I := I) g x₀ j l)
            (Set.range I) y ((Module.finBasis Real E) i) +
          fderivWithin Real
            (metricFlatModelInChartComponent (I := I) g x₀ i l)
            (Set.range I) y ((Module.finBasis Real E) j) -
          fderivWithin Real
            (metricFlatModelInChartComponent (I := I) g x₀ i j)
            (Set.range I) y ((Module.finBasis Real E) l))

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaChristoffelModelRHS_contDiffWithinAt
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    ContDiffWithinAt Real ∞
      (leviCivitaChristoffelModelRHS (I := I) g x₀ i j k)
      (Set.range I) (extChartAt I x₀ x₀) := by
  classical
  unfold leviCivitaChristoffelModelRHS
  refine contDiffWithinAt_const.mul ?_
  refine ContDiffWithinAt.sum fun l _ => ?_
  have hinv :=
    inverseMetricFlatModelInChart_component_contDiffWithinAt (I := I) g x₀ k l
  have h₁ :=
    metricFlatModelInChart_component_deriv_contDiffWithinAt (I := I) g x₀ i j l
  have h₂ :=
    metricFlatModelInChart_component_deriv_contDiffWithinAt (I := I) g x₀ j i l
  have h₃ :=
    metricFlatModelInChart_component_deriv_contDiffWithinAt (I := I) g x₀ l i j
  exact hinv.mul ((h₁.add h₂).sub h₃)

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaChristoffelModelRHS_center_eq_christoffel
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    leviCivitaChristoffelModelRHS (I := I) g x₀ i j k (extChartAt I x₀ x₀) =
      christoffelSymbolInFrame (leviCivitaConnectionOfMetric (I := I) g)
        (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x₀ i j k := by
  classical
  let gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l =>
      (Module.finBasis Real E).coord k
        ((ContinuousLinearMap.inverse
            (metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ x₀)))
          (LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord l)))
  have hinv : MetricInverseInBasis (I := I) g x₀
      (coordinateFrameAtToBasis (I := I) x₀) gInv :=
    inverseMetricFlatModelInChart_metricInverseInBasis_center (I := I) g x₀
  have hformula :=
    leviCivitaConnectionOfMetric_coordinate_christoffel_formula
      (I := I) g x₀ gInv hinv i j k
  rw [hformula]
  unfold leviCivitaChristoffelModelRHS
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp [gInv]
  congr 1
  · have h₁ :
        fderivWithin Real (metricFlatModelInChartComponent (I := I) g x₀ j l)
            (Set.range I) (I ((chartAt H x₀) x₀)) ((Module.finBasis Real E) i) =
          directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ i)
            (fun y : M =>
              g.inner y (coordinateFrameAt (I := I) x₀ j y)
                (coordinateFrameAt (I := I) x₀ l y)) x₀ := by
        simpa [extChartAt] using
          metricFlatModelInChart_component_deriv_center (I := I) g x₀ i j l
    have h₂ :
        fderivWithin Real (metricFlatModelInChartComponent (I := I) g x₀ i l)
            (Set.range I) (I ((chartAt H x₀) x₀)) ((Module.finBasis Real E) j) =
          directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ j)
            (fun y : M =>
              g.inner y (coordinateFrameAt (I := I) x₀ i y)
                (coordinateFrameAt (I := I) x₀ l y)) x₀ := by
        simpa [extChartAt] using
          metricFlatModelInChart_component_deriv_center (I := I) g x₀ j i l
    have h₃ :
        fderivWithin Real (metricFlatModelInChartComponent (I := I) g x₀ i j)
            (Set.range I) (I ((chartAt H x₀) x₀)) ((Module.finBasis Real E) l) =
          directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ l)
            (fun y : M =>
              g.inner y (coordinateFrameAt (I := I) x₀ i y)
                (coordinateFrameAt (I := I) x₀ j y)) x₀ := by
        simpa [extChartAt] using
          metricFlatModelInChart_component_deriv_center (I := I) g x₀ l i j
    rw [h₁, h₂, h₃]


omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_apply_of_mem
    (g : SmoothRiemannianMetric I M) (x₀ : M) {x : M}
    (hx : x ∈ coordinateFrameSet (I := I) x₀) (v w : E) :
    metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ x) v w =
      g.inner x
        ((trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real x v)
        ((trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real x w) := by
  exact Tensor.Coordinates.flatChart_apply (I := I) g x₀ hx v w


omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_component_of_mem
    (g : SmoothRiemannianMetric I M) (x₀ : M) {x : M}
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    metricFlatModelInChartComponent (I := I) g x₀ i j (extChartAt I x₀ x) =
      g.inner x (coordinateFrameAt (I := I) x₀ i x)
        (coordinateFrameAt (I := I) x₀ j x) := by
  have hx_source : x ∈ (extChartAt I x₀).source := by
    simpa [coordinateFrameSet, coordinateTrivializationAt, extChartAt_source] using hx
  have hchart : x ∈ (chartAt H x₀).source := by
    simpa [extChartAt_source] using hx_source
  have hi :
      (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real x
          ((Module.finBasis Real E) i) =
        coordinateFrameAt (I := I) x₀ i x := by
    have hsymm := congrArg
      (fun L : E →L[Real] TangentSpace I x => L ((Module.finBasis Real E) i))
      (TangentBundle.symmL_trivializationAt (I := I) (𝕜 := Real)
        (x₀ := x₀) (x := x) hchart)
    rw [coordinateFrameAt_apply_of_mem (I := I) hx i]
    exact hsymm
  have hj :
      (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real x
          ((Module.finBasis Real E) j) =
        coordinateFrameAt (I := I) x₀ j x := by
    have hsymm := congrArg
      (fun L : E →L[Real] TangentSpace I x => L ((Module.finBasis Real E) j))
      (TangentBundle.symmL_trivializationAt (I := I) (𝕜 := Real)
        (x₀ := x₀) (x := x) hchart)
    rw [coordinateFrameAt_apply_of_mem (I := I) hx j]
    exact hsymm
  unfold metricFlatModelInChartComponent
  rw [metricFlatModelInChart_apply_of_mem (I := I) g x₀ hx]
  rw [hi, hj]

omit [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] in
private theorem inverseMetricFlatModelInChart_metricInverseInBasis_of_mem
    (g : SmoothRiemannianMetric I M) (x₀ : M) {x : M}
    (hx : x ∈ coordinateFrameSet (I := I) x₀) :
    MetricInverseInBasis (I := I) g x (coordinateFrameAtBasis (I := I) x₀ hx)
      (fun k l : CoordinateIdx (𝕜 := Real) E =>
        (Module.finBasis Real E).coord k
          ((ContinuousLinearMap.inverse
              (metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ x)))
            (LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord l)))) := by
  classical
  let A : E →L[Real] E →L[Real] Real :=
    metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ x)
  let ε : CoordinateIdx (𝕜 := Real) E -> E →L[Real] Real :=
    fun a => LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord a)
  let gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l => (Module.finBasis Real E).coord k
      ((ContinuousLinearMap.inverse A) (ε l))
  have hxT :
      x ∈ (trivializationAt E (TangentSpace I : M -> Type _) x₀).baseSet := by
    simpa [coordinateFrameSet, coordinateTrivializationAt] using hx
  have hA_local :
      A =
        localMetricFlatBasis (I := I)
          (trivializationAt E (TangentSpace I : M -> Type _) x₀)
          (Module.finBasis Real E) g x := by
    ext v w
    calc
      A v w =
          g.inner x
            ((trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real x v)
            ((trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real x w) := by
            simpa [A] using metricFlatModelInChart_apply_of_mem
              (I := I) g x₀ hx v w
      _ =
          localMetricFlatBasis (I := I)
            (trivializationAt E (TangentSpace I : M -> Type _) x₀)
            (Module.finBasis Real E) g x v w := by
            rw [localMetricFlatBasis_eq_inner
              (I := I)
              (e := trivializationAt E (TangentSpace I : M -> Type _) x₀)
              (b := Module.finBasis Real E) g hxT v w]
  have hInv : A.IsInvertible := by
    rw [hA_local]
    exact localMetricFlatBasis_isInvertible
      (I := I)
      (e := trivializationAt E (TangentSpace I : M -> Type _) x₀)
      (b := Module.finBasis Real E) g hxT
  have hA_symm (v w : E) : A v w = A w v := by
    calc
      A v w =
          g.inner x
            ((trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real x v)
            ((trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real x w) := by
            simpa [A] using metricFlatModelInChart_apply_of_mem
              (I := I) g x₀ hx v w
      _ =
          g.inner x
            ((trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real x w)
            ((trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real x v) := by
            exact g.symm x _ _
      _ = A w v := by
            symm
            simpa [A] using metricFlatModelInChart_apply_of_mem
              (I := I) g x₀ hx w v
  have hcomp (i j : CoordinateIdx (𝕜 := Real) E) :
      A ((Module.finBasis Real E) i) ((Module.finBasis Real E) j) =
        g.inner x ((coordinateFrameAtBasis (I := I) x₀ hx) i)
          ((coordinateFrameAtBasis (I := I) x₀ hx) j) := by
    have hmetric :=
      metricFlatModelInChart_component_of_mem
        (I := I) g x₀ hx i j
    simpa [A, metricFlatModelInChartComponent,
      coordinateFrameAt_basis_apply] using hmetric
  have hginv (k l : CoordinateIdx (𝕜 := Real) E) :
      gInv k l =
        (Module.finBasis Real E).coord k ((ContinuousLinearMap.inverse A) (ε l)) := rfl
  have hsym (k l : CoordinateIdx (𝕜 := Real) E) : gInv k l = gInv l k := by
    simp only [hginv]
    calc
      (Module.finBasis Real E).coord k ((ContinuousLinearMap.inverse A) (ε l))
          = (ε k) ((ContinuousLinearMap.inverse A) (ε l)) := rfl
      _ = (A ((ContinuousLinearMap.inverse A) (ε k)))
            ((ContinuousLinearMap.inverse A) (ε l)) := by
            rw [hInv.self_apply_inverse]
      _ = (A ((ContinuousLinearMap.inverse A) (ε l)))
            ((ContinuousLinearMap.inverse A) (ε k)) := by
            rw [hA_symm]
      _ = (ε l) ((ContinuousLinearMap.inverse A) (ε k)) := by
            rw [hInv.self_apply_inverse]
      _ = (Module.finBasis Real E).coord l ((ContinuousLinearMap.inverse A) (ε k)) := rfl
  have hsecond (i j : CoordinateIdx (𝕜 := Real) E) :
      (∑ k : CoordinateIdx (𝕜 := Real) E,
          g.inner x ((coordinateFrameAtBasis (I := I) x₀ hx) i)
            ((coordinateFrameAtBasis (I := I) x₀ hx) k) * gInv k j) =
        (if i = j then 1 else 0) := by
    calc
      (∑ k : CoordinateIdx (𝕜 := Real) E,
          g.inner x ((coordinateFrameAtBasis (I := I) x₀ hx) i)
            ((coordinateFrameAtBasis (I := I) x₀ hx) k) * gInv k j)
          = ∑ k : CoordinateIdx (𝕜 := Real) E,
              A ((Module.finBasis Real E) i) ((Module.finBasis Real E) k) *
                (Module.finBasis Real E).coord k ((ContinuousLinearMap.inverse A) (ε j)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hginv]
            rw [hcomp i k]
      _ = A ((Module.finBasis Real E) i)
            (∑ k : CoordinateIdx (𝕜 := Real) E,
              (Module.finBasis Real E).coord k ((ContinuousLinearMap.inverse A) (ε j)) •
                (Module.finBasis Real E) k) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_smul]
            simp [smul_eq_mul]
            ring
      _ = A ((Module.finBasis Real E) i)
            ((ContinuousLinearMap.inverse A) (ε j)) := by
            have hsum :=
              (Module.finBasis Real E).sum_repr
                ((ContinuousLinearMap.inverse A) (ε j))
            exact congrArg (fun v => A ((Module.finBasis Real E) i) v)
              (by simp [Module.Basis.coord])
      _ = ε j ((Module.finBasis Real E) i) := by
            rw [hA_symm]
            have happ := congrArg
              (fun L : E →L[Real] Real => L ((Module.finBasis Real E) i))
              (hInv.self_apply_inverse (ε j))
            simpa using happ
      _ = (if i = j then 1 else 0) := by
            by_cases hij : i = j
            · subst hij
              simp [ε]
            · have hji : j ≠ i := fun h => hij h.symm
              simp [ε, hji, hij]
  intro i j
  constructor
  · calc
      (∑ k : CoordinateIdx (𝕜 := Real) E,
          gInv i k * g.inner x ((coordinateFrameAtBasis (I := I) x₀ hx) k)
            ((coordinateFrameAtBasis (I := I) x₀ hx) j))
          = ∑ k : CoordinateIdx (𝕜 := Real) E,
              g.inner x ((coordinateFrameAtBasis (I := I) x₀ hx) j)
                ((coordinateFrameAtBasis (I := I) x₀ hx) k) * gInv k i := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hsym i k, g.symm x ((coordinateFrameAtBasis (I := I) x₀ hx) k)
              ((coordinateFrameAtBasis (I := I) x₀ hx) j)]
            ring
      _ = (if j = i then 1 else 0) := hsecond j i
      _ = (if i = j then 1 else 0) := by
            by_cases hij : i = j
            · subst hij
              simp
            · have hji : j ≠ i := fun h => hij h.symm
              simp [hij, hji]
  · exact hsecond i j

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem fderivWithin_writtenInExtChartAt_eq_directionalDeriv_of_mem
    [I.Boundaryless]
    {f : M -> Real} {x₀ x : M}
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (a : CoordinateIdx (𝕜 := Real) E) :
    fderivWithin Real (writtenInExtChartAt I 𝓘(Real, Real) x₀ f)
        (Set.range I) (extChartAt I x₀ x) ((Module.finBasis Real E) a) =
      directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ a) f x := by
  have hchart : x ∈ (chartAt H x₀).source := by
    simpa [coordinateFrameSet, coordinateTrivializationAt] using hx
  have hbridge := mvfderiv_tangentConstInChart_eq_fderiv
    (I := I) (f := f) (x := x₀) (p := x) hchart hf
      ((Module.finBasis Real E) a)
  have hfield :
      TensorLieDeriv.tangentConstInChart (𝕜 := Real) (I := I) x₀
          ((Module.finBasis Real E) a) x =
        coordinateFrameAt (I := I) x₀ a x := by
    rw [TensorLieDeriv.tangentConstInChart_apply]
    rw [coordinateFrameAt_apply_of_mem (I := I) hx a]
    rw [TangentBundle.symmL_trivializationAt (I := I) (𝕜 := Real)
      (x₀ := x₀) (x := x) hchart]
    rfl
  rw [fderivWithin_of_mem_nhds]
  · rw [← hbridge, hfield]
    rfl
  · rw [ModelWithCorners.Boundaryless.range_eq_univ (I := I)]
    exact Filter.univ_mem


omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_component_deriv_of_mem
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x₀ : M) {x : M}
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (a i j : CoordinateIdx (𝕜 := Real) E) :
    fderivWithin Real
        (metricFlatModelInChartComponent (I := I) g x₀ i j)
        (Set.range I) (extChartAt I x₀ x) ((Module.finBasis Real E) a) =
      directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ a)
        (fun y : M =>
          g.inner y (coordinateFrameAt (I := I) x₀ i y)
            (coordinateFrameAt (I := I) x₀ j y)) x := by
  let z : E := extChartAt I x₀ x
  let f : M -> Real := fun y : M =>
    g.inner y (coordinateFrameAt (I := I) x₀ i y)
      (coordinateFrameAt (I := I) x₀ j y)
  have hx_source : x ∈ (extChartAt I x₀).source := by
    simpa [coordinateFrameSet, coordinateTrivializationAt, extChartAt_source] using hx
  have hz_target : z ∈ (extChartAt I x₀).target := by
    simpa [z] using (extChartAt I x₀).map_source hx_source
  have hzRange : z ∈ Set.range I :=
    extChartAt_target_subset_range x₀ hz_target
  have heq :
      metricFlatModelInChartComponent (I := I) g x₀ i j
        =ᶠ[𝓝[Set.range I] z]
        writtenInExtChartAt I 𝓘(Real, Real) x₀ f := by
    have h :=
      metricFlatModelInChart_component_eq_coord_component_comp_eventually_of_mem
        (I := I) g x₀ i j hz_target
    change metricFlatModelInChartComponent (I := I) g x₀ i j
      =ᶠ[𝓝[Set.range I] z]
        writtenInExtChartAt I 𝓘(Real, Real) x₀ f at h
    exact h
  have hfd :
      fderivWithin Real
          (metricFlatModelInChartComponent (I := I) g x₀ i j)
          (Set.range I) z =
        fderivWithin Real
          (writtenInExtChartAt I 𝓘(Real, Real) x₀ f)
          (Set.range I) z :=
    heq.fderivWithin_eq_of_mem hzRange
  have hf_md : MDifferentiableAt I 𝓘(Real, Real) f x :=
    (metric_coordinateFrame_component_contMDiffAt_of_mem
      (I := I) g x₀ hx i j).mdifferentiableAt (by simp)
  calc
    fderivWithin Real
        (metricFlatModelInChartComponent (I := I) g x₀ i j)
        (Set.range I) z ((Module.finBasis Real E) a)
        = fderivWithin Real
            (writtenInExtChartAt I 𝓘(Real, Real) x₀ f)
            (Set.range I) z ((Module.finBasis Real E) a) := by
            rw [hfd]
    _ = directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ a) f x := by
            exact fderivWithin_writtenInExtChartAt_eq_directionalDeriv_of_mem
              (I := I) hx hf_md a

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaChristoffelModelRHS_eq_christoffel_of_mem
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x₀ : M) {x : M}
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    leviCivitaChristoffelModelRHS (I := I) g x₀ i j k (extChartAt I x₀ x) =
      christoffelSymbolInFrame (leviCivitaConnectionOfMetric (I := I) g)
        (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x i j k := by
  classical
  let gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l =>
      (Module.finBasis Real E).coord k
        ((ContinuousLinearMap.inverse
            (metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ x)))
          (LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord l)))
  have hinv : MetricInverseInBasis (I := I) g x
      (coordinateFrameAtBasis (I := I) x₀ hx) gInv :=
    inverseMetricFlatModelInChart_metricInverseInBasis_of_mem (I := I) g x₀ hx
  have hformula :=
    coordinateFrame_christoffel_formula_point_of_isLeviCivita
      (I := I) (cov := leviCivitaConnectionOfMetric (I := I) g) g
      (leviCivitaConnectionOfMetric_isLeviCivita (I := I) g)
      x₀ hx gInv hinv i j k
  rw [hformula]
  unfold leviCivitaChristoffelModelRHS
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp [gInv]
  congr 1
  · have h₁ :
        fderivWithin Real (metricFlatModelInChartComponent (I := I) g x₀ j l)
            (Set.range I) (extChartAt I x₀ x) ((Module.finBasis Real E) i) =
          directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ i)
            (fun y : M =>
              g.inner y (coordinateFrameAt (I := I) x₀ j y)
                (coordinateFrameAt (I := I) x₀ l y)) x := by
        exact metricFlatModelInChart_component_deriv_of_mem
          (I := I) g x₀ hx i j l
    have h₂ :
        fderivWithin Real (metricFlatModelInChartComponent (I := I) g x₀ i l)
            (Set.range I) (extChartAt I x₀ x) ((Module.finBasis Real E) j) =
          directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ j)
            (fun y : M =>
              g.inner y (coordinateFrameAt (I := I) x₀ i y)
                (coordinateFrameAt (I := I) x₀ l y)) x := by
        exact metricFlatModelInChart_component_deriv_of_mem
          (I := I) g x₀ hx j i l
    have h₃ :
        fderivWithin Real (metricFlatModelInChartComponent (I := I) g x₀ i j)
            (Set.range I) (extChartAt I x₀ x) ((Module.finBasis Real E) l) =
          directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ l)
            (fun y : M =>
              g.inner y (coordinateFrameAt (I := I) x₀ i y)
                (coordinateFrameAt (I := I) x₀ j y)) x := by
        exact metricFlatModelInChart_component_deriv_of_mem
          (I := I) g x₀ hx l i j
    simpa [extChartAt] using show
      (fderivWithin Real (metricFlatModelInChartComponent (I := I) g x₀ j l)
              (Set.range I) (extChartAt I x₀ x) ((Module.finBasis Real E) i) +
            fderivWithin Real (metricFlatModelInChartComponent (I := I) g x₀ i l)
              (Set.range I) (extChartAt I x₀ x) ((Module.finBasis Real E) j) -
          fderivWithin Real (metricFlatModelInChartComponent (I := I) g x₀ i j)
            (Set.range I) (extChartAt I x₀ x) ((Module.finBasis Real E) l)) =
        directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ i)
              (fun y : M =>
                g.inner y (coordinateFrameAt (I := I) x₀ j y)
                  (coordinateFrameAt (I := I) x₀ l y)) x +
            directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ j)
              (fun y : M =>
                g.inner y (coordinateFrameAt (I := I) x₀ i y)
                  (coordinateFrameAt (I := I) x₀ l y)) x -
          directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x₀ l)
            (fun y : M =>
              g.inner y (coordinateFrameAt (I := I) x₀ i y)
                (coordinateFrameAt (I := I) x₀ j y)) x by
      rw [h₁, h₂, h₃]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_component_contDiffWithinAt_of_mem
    (g : SmoothRiemannianMetric I M) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target)
    (i j : CoordinateIdx (𝕜 := Real) E) :
    ContDiffWithinAt Real ∞
      (metricFlatModelInChartComponent (I := I) g x₀ i j)
      (Set.range I) y := by
  have h := metricFlatModelInChart_contDiffWithinAt_of_mem (I := I) g x₀ hy
  have hi :
      ContDiffWithinAt Real ∞
        (fun y : E =>
          metricFlatModelInChart (I := I) g x₀ y ((Module.finBasis Real E) i))
        (Set.range I) y := by
    simpa using h.clm_apply contDiffWithinAt_const
  have hj : ContDiffWithinAt Real ∞
      (fun z : E => metricFlatModelInChart (I := I) g x₀ z
        ((Module.finBasis Real E) i) ((Module.finBasis Real E) j))
      (Set.range I) y :=
    hi.clm_apply (contDiffWithinAt_const (c := (Module.finBasis Real E) j))
  change ContDiffWithinAt Real ∞
    (metricFlatModelInChartComponent (I := I) g x₀ i j)
    (Set.range I) y at hj
  exact hj

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem metricFlatModelInChart_component_deriv_contDiffWithinAt_of_mem
    (g : SmoothRiemannianMetric I M) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target)
    (a i j : CoordinateIdx (𝕜 := Real) E) :
    ContDiffWithinAt Real ∞
      (fun y : E =>
        fderivWithin Real
          (metricFlatModelInChartComponent (I := I) g x₀ i j)
          (Set.range I) y ((Module.finBasis Real E) a))
      (Set.range I) y := by
  have hf :=
    metricFlatModelInChart_component_contDiffWithinAt_of_mem
      (I := I) g x₀ hy i j
  have hconst :
      ContDiffWithinAt Real ∞
        (fun _ : E => (Module.finBasis Real E) a)
        (Set.range I) y :=
    contDiffWithinAt_const
  exact hf.fderivWithin_right_apply hconst I.uniqueDiffOn (by simp)
    (extChartAt_target_subset_range x₀ hy)

omit [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] in
theorem metricFlatModelInChart_isInvertible_of_mem
    (g : SmoothRiemannianMetric I M) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    (metricFlatModelInChart (I := I) g x₀ y).IsInvertible := by
  let p : M := (extChartAt I x₀).symm y
  have hp_source : p ∈ (extChartAt I x₀).source := by
    simpa [p] using (extChartAt I x₀).map_target hy
  have hp_coord : p ∈ coordinateFrameSet (I := I) x₀ := by
    simpa [coordinateFrameSet, coordinateTrivializationAt, extChartAt_source]
      using hp_source
  have hpT :
      p ∈ (trivializationAt E (TangentSpace I : M -> Type _) x₀).baseSet := by
    simpa [coordinateFrameSet, coordinateTrivializationAt] using hp_coord
  have hpy : extChartAt I x₀ p = y := by
    simpa [p] using (extChartAt I x₀).right_inv hy
  have hlocal :
      metricFlatModelInChart (I := I) g x₀ y =
        localMetricFlatBasis (I := I)
          (trivializationAt E (TangentSpace I : M -> Type _) x₀)
          (Module.finBasis Real E) g p := by
    rw [← hpy]
    ext v w
    calc
      metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ p) v w =
          g.inner p
            ((trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real p v)
            ((trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real p w) := by
            simpa using metricFlatModelInChart_apply_of_mem
              (I := I) g x₀ hp_coord v w
      _ =
          localMetricFlatBasis (I := I)
            (trivializationAt E (TangentSpace I : M -> Type _) x₀)
            (Module.finBasis Real E) g p v w := by
            rw [localMetricFlatBasis_eq_inner
              (I := I)
              (e := trivializationAt E (TangentSpace I : M -> Type _) x₀)
              (b := Module.finBasis Real E) g hpT v w]
  rw [hlocal]
  exact localMetricFlatBasis_isInvertible
    (I := I)
    (e := trivializationAt E (TangentSpace I : M -> Type _) x₀)
    (b := Module.finBasis Real E) g hpT

omit [SigmaCompactSpace M] [T2Space M] in
theorem inverseMetricFlatModelInChart_component_contDiffWithinAt_of_mem
    (g : SmoothRiemannianMetric I M) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target)
    (k l : CoordinateIdx (𝕜 := Real) E) :
    ContDiffWithinAt Real ∞
      (fun y : E =>
        (Module.finBasis Real E).coord k
          ((ContinuousLinearMap.inverse
              (metricFlatModelInChart (I := I) g x₀ y))
            (LinearMap.toContinuousLinearMap
              ((Module.finBasis Real E).coord l))))
      (Set.range I) y := by
  let εl : E →L[Real] Real :=
    LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord l)
  let εk : E →L[Real] Real :=
    LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord k)
  have hinv :
      ContDiffWithinAt Real ∞
        (fun y : E =>
          ContinuousLinearMap.inverse
            (metricFlatModelInChart (I := I) g x₀ y))
        (Set.range I) y := by
    exact
      (metricFlatModelInChart_isInvertible_of_mem (I := I) g x₀ hy).contDiffAt_map_inverse
        |>.comp_contDiffWithinAt
          (x := y)
          (metricFlatModelInChart_contDiffWithinAt_of_mem (I := I) g x₀ hy)
  have happ :
      ContDiffWithinAt Real ∞
        (fun y : E =>
          (ContinuousLinearMap.inverse
              (metricFlatModelInChart (I := I) g x₀ y)) εl)
        (Set.range I) y := by
    simpa [εl] using hinv.clm_apply contDiffWithinAt_const
  simpa [εk, εl] using (contDiffWithinAt_const (c := εk)).clm_apply happ

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaChristoffelModelRHS_contDiffWithinAt_of_mem
    (g : SmoothRiemannianMetric I M) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    ContDiffWithinAt Real ∞
      (leviCivitaChristoffelModelRHS (I := I) g x₀ i j k)
      (Set.range I) y := by
  classical
  unfold leviCivitaChristoffelModelRHS
  refine contDiffWithinAt_const.mul ?_
  refine ContDiffWithinAt.sum fun l _ => ?_
  have hinv :=
    inverseMetricFlatModelInChart_component_contDiffWithinAt_of_mem
      (I := I) g x₀ hy k l
  have h₁ :=
    metricFlatModelInChart_component_deriv_contDiffWithinAt_of_mem
      (I := I) g x₀ hy i j l
  have h₂ :=
    metricFlatModelInChart_component_deriv_contDiffWithinAt_of_mem
      (I := I) g x₀ hy j i l
  have h₃ :=
    metricFlatModelInChart_component_deriv_contDiffWithinAt_of_mem
      (I := I) g x₀ hy l i j
  exact hinv.mul ((h₁.add h₂).sub h₃)
end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/Christoffel.lean ======
