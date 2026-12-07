-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Volume/NormalChartMeasure.lean, DifferentialGeometry/Geometry/Comparison/Volume/Radial/Gronwall.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Integration.Measure.Parametric.Evaluation
import Submission.DG.Geometry.Exponential.NormalCoordinates.Framed
import Submission.DG.Geometry.Exponential.Variation.Jacobi
import Submission.DG.Geometry.Comparison.Variation.Covariant.Gronwall
import Submission.DG.Geometry.Exponential.Smoothness.Domain
import Submission.DG.Geometry.Comparison.Variation.PerpendicularFrame.Basic
import Submission.DG.Geometry.Curvature.Metric.LeviCivita
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm
import Submission.DG.Geometry.Exponential.GaussLemma.Pullback
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.InverseMetric

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/NormalChartMeasure.lean ======
section


open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace VolumeComparison

open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section NormalChart

variable [I.Boundaryless] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

def normalChartDensity (g : SmoothRiemannianMetric I M) (p : M) : E → ℝ :=
  paramDensity (I := I) g (expMapDiffeo (I := I) g p)

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma normalChartDensity_apply
    (g : SmoothRiemannianMetric I M) (p : M) (w : E) :
    normalChartDensity (I := I) g p w =
      paramDensity (I := I) g (expMapDiffeo (I := I) g p) w := rfl

def normalGramMatrix (g : SmoothRiemannianMetric I M) (p : M) :
    E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  paramGramMatrix (I := I) g (expMapDiffeo (I := I) g p)

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma normalGram_apply
    (g : SmoothRiemannianMetric I M) (p : M) (w : E)
    (i j : Fin (Module.finrank ℝ E)) :
    normalGramMatrix (I := I) g p w i j =
      g.inner (expMapDiffeo (I := I) g p w)
        (mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) w ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
        (mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) w ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) :=
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma normalDensity_det
    (g : SmoothRiemannianMetric I M) (p : M) (w : E) :
    normalChartDensity (I := I) g p w =
      Real.sqrt (normalGramMatrix (I := I) g p w).det :=
  rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma normalGram_contAt
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContinuousAt (normalGramMatrix (I := I) g p) 0 := by
  let Ψ := expMapDiffeo (I := I) g p
  let U : Set E := Ψ.source ∩
    Ψ ⁻¹' (trivializationAt E (TangentSpace I) p).baseSet
  have hUopen : IsOpen U := by
    dsimp only [U]
    exact Ψ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      Ψ.open_source (trivializationAt E (TangentSpace I) p).open_baseSet
  have hzero_source : (0 : E) ∈ Ψ.source := by
    simpa only [Ψ] using zero_mem_expMapDiffeo_source (I := I) g p
  have hzeroU : (0 : E) ∈ U := by
    refine ⟨hzero_source, ?_⟩
    change Ψ (0 : E) ∈ (trivializationAt E (TangentSpace I) p).baseSet
    rw [show Ψ (0 : E) = p by
      simpa only [Ψ] using expMapDiffeo_zero (I := I) g p]
    exact mem_baseSet_trivializationAt E (TangentSpace I) p
  have hcont : ContinuousOn (normalGramMatrix (I := I) g p) U := by
    simpa only [normalGramMatrix, Ψ] using
      paramGram_contOn (I := I) g p Ψ hUopen
        Set.inter_subset_left (fun w hw => hw.2)
  exact hcont.continuousAt (hUopen.mem_nhds hzeroU)

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem exists_radialJacobi_radius
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r → ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      IsJacobiAt (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (radialJacobiField (I := I) g p x w) t₀ := by
  obtain ⟨r, hr, h⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_radial_jacobi_radius (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw t₀ ht₀
  rw [show radialJacobiField (I := I) g p x w = fun v =>
      (show TangentSpace I
          (expMap (I := I) g p (show TangentSpace I p from (v • x))) from
        mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ =>
          (expMap (I := I) g p
            (show TangentSpace I p from (v • (x + s • w))) : M)) 0 (1 : ℝ)) by
    funext v
    exact radialJacobiField_eq (I := I) g p x w v]
  exact h x w hx hw t₀ ht₀

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem exists_radialJacobi_zero_radius
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      IsJacobiAt (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (radialJacobiField (I := I) g p x w) 0 := by
  obtain ⟨r, hr, h⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_jacobi_zero (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw
  rw [show radialJacobiField (I := I) g p x w = fun v =>
      (show TangentSpace I
          (expMap (I := I) g p (show TangentSpace I p from (v • x))) from
        mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ =>
          (expMap (I := I) g p
            (show TangentSpace I p from (v • (x + s • w))) : M)) 0 (1 : ℝ)) by
    funext v
    exact radialJacobiField_eq (I := I) g p x w v]
  exact h x w hx hw

omit [T2Space M] in
omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem exists_radialJacobi_deriv_radius
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      (covDerivAlong (I := I) g
        (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
        (radialJacobiField (I := I) g p x w) 0 : E) = w := by
  obtain ⟨r, hr, h⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_radial_jacobi_deriv_radius (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw
  rw [show radialJacobiField (I := I) g p x w = fun v =>
      (show TangentSpace I
          (expMap (I := I) g p (show TangentSpace I p from (v • x))) from
        mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ =>
          (expMap (I := I) g p
            (show TangentSpace I p from (v • (x + s • w))) : M)) 0 (1 : ℝ)) by
    funext v
    exact radialJacobiField_eq (I := I) g p x w v]
  exact h x w hx hw

def radialJacobiGram (g : SmoothRiemannianMetric I M) (p : M) (x : E) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j =>
    g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (radialJacobiField (I := I) g p x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) 1)
      (radialJacobiField (I := I) g p x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) 1)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [T2Space M]
    [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
@[simp] lemma radialJacobiGram_apply
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (i j : Fin (Module.finrank ℝ E)) :
    radialJacobiGram (I := I) g p x i j =
      g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (radialJacobiField (I := I) g p x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) 1)
        (radialJacobiField (I := I) g p x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) 1) :=
  rfl

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_one
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    radialJacobiField (I := I) g p x w 1 =
      mfderiv 𝓘(ℝ, E) I
        (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M)) x
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm w) := by
  rw [radialJacobiField_eq (I := I)]
  have hbase :
      (expMap (I := I) g p
          (show TangentSpace I p from ((1 : ℝ) • (x + (0 : ℝ) • w))) : M) =
        expMap (I := I) g p (show TangentSpace I p from ((1 : ℝ) • x)) := by
    apply congrArg (fun z : E =>
      (expMap (I := I) g p (show TangentSpace I p from z) : M))
    module
  have h :=
    DifferentialGeometry.Geometry.Riemannian.radial_jacobi_one (I := I) g p x w hx
  rw [hbase] at h
  with_unfolding_all exact h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
    [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
lemma radialJacobi_scale
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : ℝ) :
    radialJacobiField (I := I) g p x w t =
      radialJacobiField (I := I) g p (t • x) (t • w) 1 := by
  have hfun :
      (fun s : ℝ => (expMap (I := I) g p
        (show TangentSpace I p from t • (x + s • w)) : M)) =
      fun s : ℝ => (expMap (I := I) g p
        (show TangentSpace I p from (1 : ℝ) • (t • x + s • (t • w))) : M) := by
    funext s
    apply congrArg (fun v : E =>
      (expMap (I := I) g p (show TangentSpace I p from v) : M))
    module
  unfold radialJacobiField
  rw [hfun]
  rfl

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_at
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : ℝ)
    (htx : ‖t • x‖ < expMapC2Radius (I := I) g p) :
    radialJacobiField (I := I) g p x w t =
      mfderiv 𝓘(ℝ, E) I
        (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
        (t • x) ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (t • x)).symm
          (t • w)) := by
  rw [radialJacobi_scale (I := I) g p x w t,
    radialJacobi_one (I := I) g p (t • x) (t • w) htx]

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_sum_at
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (w : ι → E) (c : ι → ℝ) (t : ℝ)
    (htx : ‖t • x‖ < expMapC2Radius (I := I) g p) :
    radialJacobiField (I := I) g p x (∑ i, c i • w i) t =
      ∑ i, c i • radialJacobiField (I := I) g p x (w i) t := by
  classical
  rw [radialJacobi_at (I := I) g p x (∑ i, c i • w i) t htx]
  set L : E →L[ℝ] TangentSpace I
      (expMap (I := I) g p (show TangentSpace I p from t • x)) :=
    (mfderiv 𝓘(ℝ, E) I
      (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
      (t • x)).comp
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (t • x)).symm.toContinuousLinearMap
  have hinput : t • ∑ i, c i • w i = ∑ i, c i • (t • w i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    module
  rw [hinput]
  have hmap : L (∑ i, c i • (t • w i)) =
      ∑ i, L (c i • (t • w i)) := by
    exact map_sum L (fun i : ι => c i • (t • w i)) Finset.univ
  calc
    L (∑ i, c i • (t • w i)) = ∑ i, L (c i • (t • w i)) := hmap
    _ = ∑ i, c i • radialJacobiField (I := I) g p x (w i) t := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        L (c i • (t • w i)) = c i • L (t • w i) :=
          L.map_smul (c i) (t • w i)
        _ = c i • radialJacobiField (I := I) g p x (w i) t := by
          rw [radialJacobi_at (I := I) g p x (w i) t htx]
          rfl

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_one_smul
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (a : ℝ)
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    radialJacobiField (I := I) g p x (a • w) 1 =
      a • radialJacobiField (I := I) g p x w 1 := by
  rw [radialJacobi_one (I := I) g p x (a • w) hx,
    radialJacobi_one (I := I) g p x w hx]
  exact (mfderiv 𝓘(ℝ, E) I
    (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M)) x).map_smul a
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm w)

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_sum
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (w : ι → E) (c : ι → ℝ)
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    radialJacobiField (I := I) g p x (∑ i, c i • w i) 1 =
      ∑ i, c i • radialJacobiField (I := I) g p x (w i) 1 := by
  classical
  rw [radialJacobi_one (I := I) g p x (∑ i, c i • w i) hx]
  set L : E →L[ℝ] TangentSpace I
      (expMap (I := I) g p (show TangentSpace I p from x)) :=
    (mfderiv 𝓘(ℝ, E) I
      (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M)) x).comp
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm.toContinuousLinearMap
  change L (∑ i, c i • w i) =
    ∑ i, c i • radialJacobiField (I := I) g p x (w i) 1
  rw [map_sum L]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [radialJacobi_one (I := I) g p x (w i) hx]
  exact L.map_smul (c i) (w i)

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_one_sum
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (c : Fin (Module.finrank ℝ E) → ℝ)
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    radialJacobiField (I := I) g p x
        (∑ i, c i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) 1 =
      ∑ i, c i • radialJacobiField (I := I) g p x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) 1 := by
  exact radialJacobi_sum (I := I) g p x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c hx

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma expDiffeo_mfderiv
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hx : x ∈ (expMapDiffeo (I := I) g p).source) :
    mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) x =
      mfderiv 𝓘(ℝ, E) I
        (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M)) x := by
  have hsrc : ∀ᶠ y in 𝓝 x, y ∈ (expMapDiffeo (I := I) g p).source :=
    (expMapDiffeo (I := I) g p).open_source.mem_nhds hx
  have hagree :
      (fun y : E => expMapDiffeo (I := I) g p y) =ᶠ[𝓝 x]
        (fun y : E => (expMap (I := I) g p (show TangentSpace I p from y) : M)) := by
    filter_upwards [hsrc] with y hy
    exact expMapDiffeo_apply_eq (I := I) g p hy
  exact hagree.mfderiv_eq

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma normalGram_radial
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hxsrc : x ∈ (expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < expMapC2Radius (I := I) g p)
    (i j : Fin (Module.finrank ℝ E)) :
    normalGramMatrix (I := I) g p x i j =
      g.inner (expMap (I := I) g p (show TangentSpace I p from x))
        (radialJacobiField (I := I) g p x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) 1)
        (radialJacobiField (I := I) g p x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) 1) := by
  rw [normalGram_apply]
  have hbase := expMapDiffeo_apply_eq (I := I) g p hxsrc
  have hderiv := expDiffeo_mfderiv (I := I) g p hxsrc
  have hi :
      mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) =
        mfderiv 𝓘(ℝ, E) I
          (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
          x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) :=
    congrArg (fun L => L ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) hderiv
  have hj :
      mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) =
        mfderiv 𝓘(ℝ, E) I
          (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
          x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) :=
    congrArg (fun L => L ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) hderiv
  have hiRadial :
      mfderiv 𝓘(ℝ, E) I
          (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
          x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) =
        radialJacobiField (I := I) g p x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) 1 := by
    with_unfolding_all exact
      (radialJacobi_one (I := I) g p x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) hxrad).symm
  have hjRadial :
      mfderiv 𝓘(ℝ, E) I
          (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
          x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) =
        radialJacobiField (I := I) g p x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) 1 := by
    with_unfolding_all exact
      (radialJacobi_one (I := I) g p x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) hxrad).symm
  rw [hi, hj, hbase]
  rw [hiRadial, hjRadial]

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma normalGram_radialMat
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hxsrc : x ∈ (expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < expMapC2Radius (I := I) g p) :
    normalGramMatrix (I := I) g p x = radialJacobiGram (I := I) g p x := by
  ext i j
  exact normalGram_radial (I := I) g p hxsrc hxrad i j

omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
lemma normalDensity_radial
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hxsrc : x ∈ (expMapDiffeo (I := I) g p).source)
    (hxrad : ‖x‖ < expMapC2Radius (I := I) g p) :
    normalChartDensity (I := I) g p x =
      Real.sqrt (radialJacobiGram (I := I) g p x).det := by
  rw [normalDensity_det, normalGram_radialMat (I := I) g p hxsrc hxrad]

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChart_volume_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    {A : Set M} (hA_meas : MeasurableSet A)
    (hA_source : A ⊆ (normalChartAt (I := I) g p).source) :
    riemannianVolumeMeasure (I := I) (M := M) g A =
      ∫⁻ w in (normalChartAt (I := I) g p) '' A,
        ENNReal.ofReal (normalChartDensity (I := I) g p w)
          ∂(modelHaar (E := E)) := by
  have hA_target : A ⊆ (expMapDiffeo (I := I) g p).target := by
    simpa [normalChartAt_source_eq (I := I) g p] using hA_source
  simpa [normalChartAt, normalChartDensity] using
    riemannianVolumeMeasure_param_target_eq (I := I) (M := M) g
      (expMapDiffeo (I := I) g p) hA_meas hA_target

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChart_volume_radial
    (g : SmoothRiemannianMetric I M) (p : M)
    {A : Set M} (hA_meas : MeasurableSet A)
    (hA_source : A ⊆ (normalChartAt (I := I) g p).source)
    (hA_rad : (normalChartAt (I := I) g p) '' A ⊆
      Metric.ball (0 : E) (expMapC2Radius (I := I) g p)) :
    riemannianVolumeMeasure (I := I) (M := M) g A =
      ∫⁻ w in (normalChartAt (I := I) g p) '' A,
        ENNReal.ofReal (Real.sqrt (radialJacobiGram (I := I) g p w).det)
          ∂(modelHaar (E := E)) := by
  have hA_target : A ⊆ (expMapDiffeo (I := I) g p).target := by
    simpa [normalChartAt_source_eq (I := I) g p] using hA_source
  have hB_meas : MeasurableSet ((normalChartAt (I := I) g p) '' A) := by
    simpa [normalChartAt] using
      measurableSet_symm_image_param (I := I) (M := M)
        (Ψ := expMapDiffeo (I := I) g p) hA_meas hA_target
  rw [normalChart_volume_eq (I := I) (M := M) g p hA_meas hA_source]
  refine MeasureTheory.setLIntegral_congr_fun hB_meas ?_
  intro w hw
  have hwsrc : w ∈ (expMapDiffeo (I := I) g p).source := by
    rcases hw with ⟨y, hyA, hyw⟩
    have hy_source : y ∈ (normalChartAt (I := I) g p).source := hA_source hyA
    have hw_target : normalChartAt (I := I) g p y ∈
        (normalChartAt (I := I) g p).target :=
      (normalChartAt (I := I) g p).map_source hy_source
    rw [hyw] at hw_target
    simpa [normalChartAt_target_eq (I := I) g p] using hw_target
  have hwrad : ‖w‖ < expMapC2Radius (I := I) g p := by
    have hwball : w ∈ Metric.ball (0 : E) (expMapC2Radius (I := I) g p) := hA_rad hw
    simpa [Metric.mem_ball, dist_eq_norm] using hwball
  simpa using
    congrArg ENNReal.ofReal (normalDensity_radial (I := I) g p hwsrc hwrad)

end NormalChart

end VolumeComparison
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/NormalChartMeasure.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/Radial/Gronwall.lean ======
section


open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry

attribute [local instance] Fintype.ofFinite Classical.propDecidable
namespace Geometry
namespace Riemannian
namespace VolumeComparison

open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Radial

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]



omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
omit [SigmaCompactSpace M] in
theorem exists_radialJacobi_diff
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r → ∀ {b : ℝ}, b ≤ 1 →
      (∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x)
            (radialJacobiField (I := I) g p x w) t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t) t) := by
  unfold radialCurve radialJacobiField
  exact DifferentialGeometry.Geometry.Riemannian.exists_jacobi_diff (I := I) g p

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
theorem radial_mem_expBall
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {ρ b : Real} (hxρ : ‖x‖ < ρ) (hb : b ≤ 1) :
    ∀ t : Real, t ∈ Ioo (0 : Real) b →
      radialCurve (I := I) g p x t ∈
        (fun v : TangentSpace I p => expMap (I := I) g p v) ''
          {v : TangentSpace I p | ‖v‖ < ρ} := by
  intro t ht
  refine ⟨(show TangentSpace I p from t • x), ?_, ?_⟩
  · have ht_nonneg : 0 ≤ t := le_of_lt ht.1
    have ht_le_one : t ≤ 1 := le_trans (le_of_lt ht.2) hb
    calc
      ‖(show TangentSpace I p from t • x)‖ = ‖t • x‖ := rfl
      _ = ‖t‖ * ‖x‖ := norm_smul t x
      _ = t * ‖x‖ := by rw [Real.norm_of_nonneg ht_nonneg]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht_le_one (norm_nonneg x)
      _ = ‖x‖ := one_mul ‖x‖
      _ < ρ := hxρ
  · rfl

omit [T2Space M] [SigmaCompactSpace M] in
omit [T2Space (TangentBundle I M)] [NeZero (Module.finrank ℝ E)] in
lemma exists_radialFrame
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {b : ℝ} (hb : 0 < b)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) (radialCurve (I := I) g p x)) :
    ∃ F : Fin (Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x 0))) →
        ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t),
      (∀ t ∈ Icc (0 : ℝ) b,
        Fintype.card (Fin (Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x 0)))) =
          Module.finrank ℝ (TangentSpace I (radialCurve (I := I) g p x t))) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ (chartRepAt (I := I) (radialCurve (I := I) g p x) (F i) t) t) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) b,
        covDerivAlong (I := I) g (radialCurve (I := I) g p x) (F i) t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
        g.inner (radialCurve (I := I) g p x t) (F i t) (F j t) =
          if i = j then (1 : ℝ) else 0) := by
  classical
  obtain ⟨basis, hON0⟩ :=
    DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis
      (I := I) g (radialCurve (I := I) g p x 0)
  obtain ⟨F, _hF0, hFdiff, hFpar, hFON⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_parallel_frame
      (I := I) g (radialCurve (I := I) g p x)
      (N := 2) (by norm_num) hγ hb basis hON0
  refine ⟨F, ?_, hFdiff, hFpar, hFON⟩
  intro t ht
  simp only [Fintype.card_fin]
  rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma radialCurve_contMDiffAt_Icc
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) {b : ℝ}
    (hb : b ≤ 1)
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    ∀ t ∈ Icc (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I (2 : ℕ∞)
        (radialCurve (I := I) g p x) t := by
  intro t ht
  have hnorm : ‖t • x‖ < expMapC2Radius (I := I) g p := by
    rw [norm_smul, Real.norm_eq_abs]
    have h0 : 0 ≤ t := ht.1
    have h1 : t ≤ 1 := le_trans ht.2 hb
    have habs : |t| ≤ 1 := by
      rw [abs_of_nonneg h0]
      exact h1
    calc
      |t| * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = ‖x‖ := one_mul _
      _ < expMapC2Radius (I := I) g p := hx
  unfold radialCurve
  exact DifferentialGeometry.Geometry.Riemannian.radialCurve_contMDiffAt2
    (I := I) g p x t hnorm

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma radialCurve_contMDiffOn_Icc
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞)
      (radialCurve (I := I) g p x) (Icc (0 : ℝ) 1) := by
  intro t ht
  have hnorm : ‖t • x‖ < expMapC2Radius (I := I) g p := by
    rw [norm_smul, Real.norm_eq_abs]
    have h0 : 0 ≤ t := ht.1
    have h1 : t ≤ 1 := ht.2
    have habs : |t| ≤ 1 := by
      rw [abs_of_nonneg h0]
      exact h1
    calc
      |t| * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = ‖x‖ := one_mul _
      _ < expMapC2Radius (I := I) g p := hx
  unfold radialCurve
  exact (DifferentialGeometry.Geometry.Riemannian.radialCurve_contMDiffAt2
    (I := I) g p x t hnorm).contMDiffWithinAt


omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma radialC2OnBallIcc
    (g : SmoothRiemannianMetric I M) (p : M) {R b : ℝ}
    (hR : R ≤ expMapC2Radius (I := I) g p) (hb : b ≤ 1) :
    ∀ w ∈ Metric.ball (0 : E) R,
      ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞)
        (radialCurve (I := I) g p w) (Icc (0 : ℝ) b) := by
  intro w hw
  have hwR : ‖w‖ < R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  exact (radialCurve_contMDiffOn_Icc (I := I) g p w (hwR.trans_le hR)).mono
    (by
      intro t ht
      exact ⟨ht.1, le_trans ht.2 hb⟩)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma exists_radial_clip
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    ∃ tau : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) tau ∧
      Set.EqOn tau id (Set.Icc 0 b) ∧
      ∀ t : ℝ, ‖tau t • x‖ < expMapC2Radius (I := I) g p := by
  classical
  let R := expMapC2Radius (I := I) g p
  have hRpos : 0 < R := DifferentialGeometry.Geometry.Riemannian.expMapC2Radius_pos
    (I := I) g p
  by_cases hxzero : ‖x‖ = 0
  · set lam : ℝ := b + 1 with hlam_def
    have hblam : b < lam := by rw [hlam_def]; linarith
    obtain ⟨tau, htau_cd, htau_eq, htau_bound⟩ :=
      DifferentialGeometry.Geometry.Riemannian.exists_time_clip
        (L := b) (lam := lam) hb0 hblam
    refine ⟨tau, htau_cd, htau_eq, ?_⟩
    intro t
    rw [norm_smul, hxzero, mul_zero]
    exact hRpos
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hxzero)
    have hratio : 1 < R / ‖x‖ := by
      rw [one_lt_div hxpos]
      simpa [R] using hx
    set lam : ℝ := (1 + R / ‖x‖) / 2 with hlam_def
    have h1lam : 1 < lam := by rw [hlam_def]; linarith
    have hblam : b < lam := lt_of_le_of_lt hb1 h1lam
    have hprod : lam * ‖x‖ < R := by
      have hprod_eq : lam * ‖x‖ = (‖x‖ + R) / 2 := by
        rw [hlam_def]
        field_simp [hxpos.ne']
      rw [hprod_eq]
      linarith [show ‖x‖ < R by simpa [R] using hx]
    obtain ⟨tau, htau_cd, htau_eq, htau_bound⟩ :=
      DifferentialGeometry.Geometry.Riemannian.exists_time_clip
        (L := b) (lam := lam) hb0 hblam
    refine ⟨tau, htau_cd, htau_eq, ?_⟩
    intro t
    rw [norm_smul, Real.norm_eq_abs]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (htau_bound t) (norm_nonneg x)) hprod

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma exists_rclip_neighborhood
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) {b : ℝ}
    (hb1 : b ≤ 1)
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    ∃ eps : ℝ, 0 < eps ∧ ∃ tau : ℝ → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) tau ∧
      Set.EqOn tau id (Set.Icc (-eps) (b + eps)) ∧
      ∀ t : ℝ, ‖tau t • x‖ < expMapC2Radius (I := I) g p := by
  classical
  let R := expMapC2Radius (I := I) g p
  have hRpos : 0 < R := DifferentialGeometry.Geometry.Riemannian.expMapC2Radius_pos
    (I := I) g p
  by_cases hxzero : ‖x‖ = 0
  · set lam : ℝ := 2 with hlam_def
    set eps : ℝ := (1 / 2 : ℝ) with heps_def
    have heps_pos : 0 < eps := by rw [heps_def]; norm_num
    have ellipticity_pos : 0 < lam := by rw [hlam_def]; norm_num
    obtain ⟨tau, htau_cd, htau_eq, htau_bound⟩ :=
      DifferentialGeometry.Geometry.Riemannian.exists_time_window_clip
        (a := -eps) (b := b + eps) (lam := lam) ellipticity_pos
        (by rw [hlam_def, heps_def]; norm_num)
        (by rw [hlam_def, heps_def]; linarith)
    refine ⟨eps, heps_pos, tau, htau_cd, htau_eq, ?_⟩
    intro t
    rw [norm_smul, hxzero, mul_zero]
    exact hRpos
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hxzero)
    have hratio : 1 < R / ‖x‖ := by
      rw [one_lt_div hxpos]
      simpa [R] using hx
    set lam : ℝ := (1 + R / ‖x‖) / 2 with hlam_def
    set eps : ℝ := (lam - 1) / 2 with heps_def
    have h1lam : 1 < lam := by rw [hlam_def]; linarith
    have ellipticity_pos : 0 < lam := by linarith
    have heps_pos : 0 < eps := by rw [heps_def]; linarith
    have heps_lt_lam : eps < lam := by rw [heps_def]; linarith
    have hb_eps_lt : b + eps < lam := by
      have hmid : 1 + eps < lam := by rw [heps_def]; linarith
      have hble : b + eps ≤ 1 + eps := by linarith
      exact lt_of_le_of_lt hble hmid
    have hprod : lam * ‖x‖ < R := by
      have hprod_eq : lam * ‖x‖ = (‖x‖ + R) / 2 := by
        rw [hlam_def]
        field_simp [hxpos.ne']
      rw [hprod_eq]
      linarith [show ‖x‖ < R by simpa [R] using hx]
    obtain ⟨tau, htau_cd, htau_eq, htau_bound⟩ :=
      DifferentialGeometry.Geometry.Riemannian.exists_time_window_clip
        (a := -eps) (b := b + eps) (lam := lam) ellipticity_pos
        (by linarith [heps_lt_lam]) hb_eps_lt
    refine ⟨eps, heps_pos, tau, htau_cd, htau_eq, ?_⟩
    intro t
    rw [norm_smul, Real.norm_eq_abs]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (htau_bound t) (norm_nonneg x)) hprod

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma radial_clip_contMDiff
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) (tau : ℝ → ℝ)
    (htau : ContDiff ℝ (∞ : WithTop ℕ∞) tau)
    (hradius : ∀ t : ℝ, ‖tau t • x‖ < expMapC2Radius (I := I) g p) :
    ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞)
      (fun t : ℝ => (expMap (I := I) g p
        (show TangentSpace I p from (tau t • x)) : M)) := by
  intro t
  have htauMD : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) tau := by
    rw [contMDiff_iff_contDiff]
    exact htau
  have hsmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (∞ : WithTop ℕ∞)
      (fun t : ℝ => tau t • x) :=
    htauMD.smul contMDiff_const
  have hexpC2 : ContMDiffAt 𝓘(ℝ, E) I (2 : ℕ∞)
      (fun b : E => (expMap (I := I) g p (show TangentSpace I p from b) : M))
      (tau t • x) :=
    expMap_contMDiffAt2_of_norm_lt_radius (I := I) g p (hradius t)
  have hcomp := hexpC2.comp t (hsmul.contMDiffAt.of_le ENat.LEInfty.out)
  refine hcomp.congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun _ => rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma exists_radial_ext
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    ∃ gamma : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) gamma ∧
      Set.EqOn gamma (radialCurve (I := I) g p x) (Set.Icc 0 b) := by
  obtain ⟨tau, htau, htau_eq, hradius⟩ :=
    exists_radial_clip (I := I) g p x hb0 hb1 hx
  refine ⟨fun t : ℝ => (expMap (I := I) g p
    (show TangentSpace I p from (tau t • x)) : M), ?_, ?_⟩
  · exact radial_clip_contMDiff (I := I) g p x tau htau hradius
  · intro t ht
    change expMap (I := I) g p (show TangentSpace I p from (tau t • x)) =
      radialCurve (I := I) g p x t
    rw [htau_eq ht]
    rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma exists_rext_neighborhood
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) {b : ℝ}
    (hb1 : b ≤ 1)
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    ∃ eps : ℝ, 0 < eps ∧ ∃ gamma : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) gamma ∧
      Set.EqOn gamma (radialCurve (I := I) g p x) (Set.Icc (-eps) (b + eps)) := by
  obtain ⟨eps, heps, tau, htau, htau_eq, hradius⟩ :=
    exists_rclip_neighborhood (I := I) g p x hb1 hx
  refine ⟨eps, heps, fun t : ℝ => (expMap (I := I) g p
    (show TangentSpace I p from (tau t • x)) : M), ?_, ?_⟩
  · exact radial_clip_contMDiff (I := I) g p x tau htau hradius
  · intro t ht
    change expMap (I := I) g p (show TangentSpace I p from (tau t • x)) =
      radialCurve (I := I) g p x t
    rw [htau_eq ht]
    rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem radial_speed_sq_eq
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    g.inner (radialCurve (I := I) g p x t)
      (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
      (curveVelocity (I := I) (radialCurve (I := I) g p x) t) =
        g.inner p x x := by
  unfold radialCurve curveVelocity
  exact DifferentialGeometry.Geometry.Riemannian.radialSpeedSq_eq_inner
    (I := I) g p x hx t ht

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem radial_speed_le
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) {Vb b : ℝ}
    (hb : b ≤ 1) (hVb : Real.sqrt (g.inner p x x) ≤ Vb) :
    ∀ t ∈ Ioo (0 : ℝ) b,
      Real.sqrt (g.inner (radialCurve (I := I) g p x t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) ≤ Vb := by
  intro t ht
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 hb⟩
  rw [radial_speed_sq_eq (I := I) g p x hx ht01]
  exact hVb

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
private theorem exists_gON_tangentBasis_E
    (g : SmoothRiemannianMetric I M) (y : M) :
    ∃ basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y),
      ∀ i j, g.inner y (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
  have h := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis
    (I := I) g y
  change ∃ basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y),
    ∀ i j, g.inner y (basis i) (basis j) = if i = j then (1 : ℝ) else 0 at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_jacobi_Ioo
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r → ∀ {b : ℝ}, b ≤ 1 →
      ∀ t ∈ Ioo (0 : ℝ) b,
        IsJacobiAt (I := I) g (radialCurve (I := I) g p x)
          (radialJacobiField (I := I) g p x w) t := by
  obtain ⟨r, hr, hJacobian⟩ := exists_radialJacobi_radius (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw b hb t ht
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 hb⟩
  unfold radialCurve
  exact hJacobian x w hx hw t ht01

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem radialJacobi_ode_of_curv
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) {K b : ℝ}
    (hJacobian : ∀ t ∈ Ico (0 : ℝ) b,
      IsJacobiAt (I := I) g (radialCurve (I := I) g p x)
        (radialJacobiField (I := I) g p x w) t)
    (hcurv : ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (radialCurve (I := I) g p x t))
          (radialJacobiField (I := I) g p x w t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t))
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (radialCurve (I := I) g p x t))
          (radialJacobiField (I := I) g p x w t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t))
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t)) :
    ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (radialJacobiField (I := I) g p x w t)
        (radialJacobiField (I := I) g p x w t) := by
  intro t ht
  exact ode_bound_of_isJacobiAt (I := I) g (radialCurve (I := I) g p x)
    (radialJacobiField (I := I) g p x w) (K := K) (t := t) (hJacobian t ht)
    (hcurv t ht)

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ode_Ico_of_Ioo_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) {K b : ℝ}
    (hJacobian : ∀ t ∈ Ioo (0 : ℝ) b,
      IsJacobiAt (I := I) g (radialCurve (I := I) g p x)
        (radialJacobiField (I := I) g p x w) t)
    (hcurv : ∀ t ∈ Ioo (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (radialCurve (I := I) g p x t))
          (radialJacobiField (I := I) g p x w t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t))
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (radialCurve (I := I) g p x t))
          (radialJacobiField (I := I) g p x w t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t))
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t))
    (h0 :
      g.inner (radialCurve (I := I) g p x 0)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (radialJacobiField (I := I) g p x w) s) 0)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (radialJacobiField (I := I) g p x w) s) 0)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x 0)
        (radialJacobiField (I := I) g p x w 0)
        (radialJacobiField (I := I) g p x w 0)) :
    ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (radialJacobiField (I := I) g p x w t)
        (radialJacobiField (I := I) g p x w t) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    simpa using h0
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    exact ode_bound_of_isJacobiAt (I := I) g (radialCurve (I := I) g p x)
      (radialJacobiField (I := I) g p x w) (K := K) (t := t)
      (hJacobian t ⟨htpos, ht.2⟩) (hcurv t ⟨htpos, ht.2⟩)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [T2Space (TangentBundle I M)] in
theorem ode_Ico_of_Ioo_d2
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) {K b : ℝ}
    (hJacobian : ∀ t ∈ Ioo (0 : ℝ) b,
      IsJacobiAt (I := I) g (radialCurve (I := I) g p x)
        (radialJacobiField (I := I) g p x w) t)
    (hcurv : ∀ t ∈ Ioo (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (radialCurve (I := I) g p x t))
          (radialJacobiField (I := I) g p x w t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t))
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (radialCurve (I := I) g p x t))
          (radialJacobiField (I := I) g p x w t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t))
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t))
    (hD2 :
      covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (radialJacobiField (I := I) g p x w) s) 0 = 0) :
    ∀ t ∈ Ico (0 : ℝ) b,
      g.inner (radialCurve (I := I) g p x t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (radialJacobiField (I := I) g p x w) s) t)
        (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (radialJacobiField (I := I) g p x w) s) t)
      ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
        (radialJacobiField (I := I) g p x w t)
        (radialJacobiField (I := I) g p x w t) := by
  refine ode_Ico_of_Ioo_zero (I := I) g p x w hJacobian hcurv ?_
  rw [hD2, radialJacobiField_zero]
  change
    g.inner (radialCurve (I := I) g p x 0)
        (0 : TangentSpace I (radialCurve (I := I) g p x 0))
        (0 : TangentSpace I (radialCurve (I := I) g p x 0)) ≤
      K ^ 2 * g.inner (radialCurve (I := I) g p x 0)
        (0 : TangentSpace I (radialCurve (I := I) g p x 0))
        (0 : TangentSpace I (radialCurve (I := I) g p x 0))
  have hz :
      g.inner (radialCurve (I := I) g p x 0)
        (0 : TangentSpace I (radialCurve (I := I) g p x 0))
        (0 : TangentSpace I (radialCurve (I := I) g p x 0)) = 0 := by
    rw [map_zero]
  rw [hz]
  rw [mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [T2Space (TangentBundle I M)] in
theorem d2_zero_of_jacobian0
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    (hJacobian0 : IsJacobiAt (I := I) g (radialCurve (I := I) g p x)
      (radialJacobiField (I := I) g p x w) 0) :
    covDerivAlong (I := I) g (radialCurve (I := I) g p x)
      (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (radialJacobiField (I := I) g p x w) s) 0 = 0 := by
  unfold IsJacobiAt at hJacobian0
  rw [radialJacobiField_zero] at hJacobian0
  set D : TangentSpace I (radialCurve (I := I) g p x 0) :=
    covDerivAlong (I := I) g (radialCurve (I := I) g p x)
      (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (radialJacobiField (I := I) g p x w) s) 0 with hD_def
  set C : TangentSpace I (radialCurve (I := I) g p x 0) :=
    ((DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
          (radialCurve (I := I) g p x 0))
        (0 : TangentSpace I (radialCurve (I := I) g p x 0))
        (curveVelocity (I := I) (radialCurve (I := I) g p x) 0)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) 0)) with hC_def
  change D + C = 0 at hJacobian0
  have hCzero : C = 0 := by
    rw [hC_def]
    rw [map_zero]
    rw [zero_apply, zero_apply]
  rw [hCzero, add_zero] at hJacobian0
  exact hJacobian0

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_ode_Ico
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r → ∀ {K b : ℝ}, b ≤ 1 →
      (∀ t ∈ Ioo (0 : ℝ) b,
        g.inner (radialCurve (I := I) g p x t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
              (radialCurve (I := I) g p x t))
            (radialJacobiField (I := I) g p x w t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t))
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
              (radialCurve (I := I) g p x t))
            (radialJacobiField (I := I) g p x w t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t))
          ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
            (radialJacobiField (I := I) g p x w t)
            (radialJacobiField (I := I) g p x w t)) →
      (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x 0)
          (radialJacobiField (I := I) g p x w 0)
          (radialJacobiField (I := I) g p x w 0)) →
      ∀ t ∈ Ico (0 : ℝ) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r, hr, hJacobian⟩ := exists_jacobi_Ioo (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw K b hb hcurv h0
  exact ode_Ico_of_Ioo_zero (I := I) g p x w (K := K) (b := b)
    (hJacobian x w hx hw hb) hcurv h0


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
private lemma inner_self_nonneg
    (g : SmoothRiemannianMetric I M) {q : M} (u : TangentSpace I q) :
    0 <= g.inner q u u := by
  rcases eq_or_ne u 0 with hu | hu
  · simp [hu]
  · exact (g.pos q u hu).le


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
private lemma inner_sq_le_of_sqrt_le
    (g : SmoothRiemannianMetric I M) {q : M} {u v : TangentSpace I q} {K : Real}
    (hK : 0 ≤ K)
    (h : Real.sqrt (g.inner q u u) ≤ K * Real.sqrt (g.inner q v v)) :
    g.inner q u u ≤ K ^ 2 * g.inner q v v := by
  have hu_nn : 0 ≤ g.inner q u u := inner_self_nonneg (I := I) g u
  have hv_nn : 0 ≤ g.inner q v v := inner_self_nonneg (I := I) g v
  have hrhs_nn : 0 ≤ K * Real.sqrt (g.inner q v v) :=
    mul_nonneg hK (Real.sqrt_nonneg _)
  have hsq :
      (Real.sqrt (g.inner q u u)) ^ 2 ≤
        (K * Real.sqrt (g.inner q v v)) ^ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) hrhs_nn).2 h
  calc
    g.inner q u u = (Real.sqrt (g.inner q u u)) ^ 2 := by
      rw [Real.sq_sqrt hu_nn]
    _ ≤ (K * Real.sqrt (g.inner q v v)) ^ 2 := hsq
    _ = K ^ 2 * g.inner q v v := by
      rw [mul_pow, Real.sq_sqrt hv_nn]


private def radialCurvTerm
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : Real) :
    TangentSpace I (radialCurve (I := I) g p x t) :=
  (DifferentialGeometry.Geometry.Curvature.riemannOp
    (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
      (radialCurve (I := I) g p x t))
    (radialJacobiField (I := I) g p x w t)
    (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
    (curveVelocity (I := I) (radialCurve (I := I) g p x) t)


private def radialCurvTermFlat
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : Real) :
    Tensor0SBundle.Tensor0SSpace 1 I (radialCurve (I := I) g p x t) :=
  Tensor0SBundle.dualToCotangent (I := I)
    (Tensor0SBundle.tangentFlatLinear (I := I) g
      (radialCurve (I := I) g p x t)
      (radialCurvTerm (I := I) g p x w t))

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem radialCurvTermFlat_inner
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : Real) :
    Tensor0SBundle.cotangentInner (I := I) g
      (radialCurve (I := I) g p x t)
      (radialCurvTermFlat (I := I) g p x w t)
      (radialCurvTermFlat (I := I) g p x w t) =
        g.inner (radialCurve (I := I) g p x t)
          (radialCurvTerm (I := I) g p x w t)
          (radialCurvTerm (I := I) g p x w t) := by
  simpa [radialCurvTermFlat] using
    (Tensor0SBundle.cotangentInner_dualToCotangent_tangentFlat
      (I := I) g (radialCurve (I := I) g p x t)
      (radialCurvTerm (I := I) g p x w t)
      (radialCurvTerm (I := I) g p x w t))

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem radialCurvTermFlat_apply_eq_metricRm04StandardAt
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : Real)
    (W : TangentSpace I (radialCurve (I := I) g p x t)) :
    radialCurvTermFlat (I := I) g p x w t (fun _ : Fin 1 => W) =
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt
        (I := I) (M := M) g (radialCurve (I := I) g p x t)
        (radialJacobiField (I := I) g p x w t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t) W := by
  have hcov :=
    DifferentialGeometry.leviCivita_contMDiffCovariantDerivativeLocally (I := I) g
  have hflat :
      radialCurvTermFlat (I := I) g p x w t (fun _ : Fin 1 => W) =
        g.inner (radialCurve (I := I) g p x t)
          (radialCurvTerm (I := I) g p x w t) W := by
    with_unfolding_all exact
      ((Tensor0SBundle.dualToCotangent_apply
        (Tensor0SBundle.tangentFlatLinear (I := I) g
          (radialCurve (I := I) g p x t) (radialCurvTerm (I := I) g p x w t)) W).trans
        (Tensor0SBundle.tangentFlatLinear_apply (I := I) g
          (radialCurve (I := I) g p x t) (radialCurvTerm (I := I) g p x w t) W))
  have hrhs :
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt
          (I := I) (M := M) g (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t) W =
        g.inner (radialCurve (I := I) g p x t) W
          (radialCurvTerm (I := I) g p x w t) := by
    unfold radialCurve at W ⊢
    rw [DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt_apply,
      DifferentialGeometry.metricRm04At_eq_riemannCurvature04At,
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At_apply_const,
      DifferentialGeometry.connectionRiemannCurvatureField_tangentConst_eq_riemannOp
        (cov := DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
        (hcov := hcov)]
    rfl
  exact hflat.trans <| (g.symm (radialCurve (I := I) g p x t)
    (radialCurvTerm (I := I) g p x w t) W).trans hrhs.symm

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem radialCurvTermFlat_component_eq_metricRm04StandardAt
    {Idx : Type*}
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : Real)
    (basis : Module.Basis Idx Real (TangentSpace I (radialCurve (I := I) g p x t)))
    (i : Idx) :
    Tensor0SBundle.component0S (I := I) basis
        (radialCurvTermFlat (I := I) g p x w t) (fun _ : Fin 1 => i) =
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt
        (I := I) (M := M) g (radialCurve (I := I) g p x t)
        (radialJacobiField (I := I) g p x w t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
        (basis i) := by
  rw [Tensor0SBundle.component0S_apply]
  exact radialCurvTermFlat_apply_eq_metricRm04StandardAt (I := I) g p x w t (basis i)

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem radialCurvTermFlat_normSq_eq_cotangentInner
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : Real) :
    Tensor0SBundle.normSq0S (I := I) g (radialCurve (I := I) g p x t) 1
        (radialCurvTermFlat (I := I) g p x w t) =
      Tensor0SBundle.cotangentInner (I := I) g
        (radialCurve (I := I) g p x t)
        (radialCurvTermFlat (I := I) g p x w t)
        (radialCurvTermFlat (I := I) g p x w t) := by
  rw [Tensor0SBundle.normSq0S_eq_inner,
    Tensor0SBundle.inner0S_one_eq_cotangent]

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem abs_flat_apply_le_rm04
    {Idx : Type*} [Finite Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : Real)
    (basis : Module.Basis Idx Real (TangentSpace I (radialCurve (I := I) g p x t)))
    (hON : ∀ i j : Idx,
      g.inner (radialCurve (I := I) g p x t) (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (W : TangentSpace I (radialCurve (I := I) g p x t)) :
    |radialCurvTermFlat (I := I) g p x w t (fun _ : Fin 1 => W)| ≤
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
        (radialCurve (I := I) g p x t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At
          (I := I) (M := M) g (radialCurve (I := I) g p x t))) *
      ∏ a : Fin 4, Real.sqrt (g.inner (radialCurve (I := I) g p x t)
        ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          (radialJacobiField (I := I) g p x w t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          W) a)
        ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          (radialJacobiField (I := I) g p x w t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          W) a)) := by
  have hCS := Tensor0SBundle.abs_apply_le_sqrt_normSq0S
    (I := I) g (radialCurve (I := I) g p x t) 4 basis hON
    (DifferentialGeometry.Geometry.Curvature.metricRm04At
      (I := I) (M := M) g (radialCurve (I := I) g p x t))
    (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
      (radialJacobiField (I := I) g p x w t)
      (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
      (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
      W)
  rw [radialCurvTermFlat_apply_eq_metricRm04StandardAt (I := I) g p x w t W]
  with_unfolding_all exact hCS

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem radialCurvTermFlat_normSq_le_card
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : Real)
    (basis : Module.Basis Idx Real (TangentSpace I (radialCurve (I := I) g p x t)))
    (hON : ∀ i j : Idx,
      g.inner (radialCurve (I := I) g p x t) (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (B : Real) (hBnn : 0 ≤ B)
    (hB : ∀ i : Idx,
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
        (radialCurve (I := I) g p x t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At
          (I := I) (M := M) g (radialCurve (I := I) g p x t))) *
      ∏ a : Fin 4, Real.sqrt (g.inner (radialCurve (I := I) g p x t)
        ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          (radialJacobiField (I := I) g p x w t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (basis i)) a)
        ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          (radialJacobiField (I := I) g p x w t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (basis i)) a)) ≤ B) :
    Tensor0SBundle.normSq0S (I := I) g (radialCurve (I := I) g p x t) 1
        (radialCurvTermFlat (I := I) g p x w t) ≤
      (Fintype.card (Fin 1 -> Idx) : Real) * B ^ 2 := by
  classical
  have hinv :
      Tensor0SBundle.MetricInverseInBasis (I := I) g
        (radialCurve (I := I) g p x t) basis
        (Tensor0SBundle.identityInvMetric (Idx := Idx)) :=
    DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) g basis hON
  refine Tensor0SBundle.normSq0S_le_card_of_component_bound
    (I := I) g (radialCurve (I := I) g p x t) 1 basis hinv
    (radialCurvTermFlat (I := I) g p x w t) B hBnn ?_
  intro slots
  have hslots :
      (fun a : Fin 1 => basis (slots a)) =
        (fun _ : Fin 1 => basis (slots 0)) := by
    funext a
    exact congrArg basis (congrArg slots (Subsingleton.elim a (0 : Fin 1)))
  have happly := abs_flat_apply_le_rm04
    (I := I) g p x w t basis hON (basis (slots 0))
  calc
    |Tensor0SBundle.component0S (I := I) basis
        (radialCurvTermFlat (I := I) g p x w t) slots|
        = |radialCurvTermFlat (I := I) g p x w t
            (fun _ : Fin 1 => basis (slots 0))| := by
          rw [Tensor0SBundle.component0S_apply, hslots]
    _ ≤ Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) *
        ∏ a : Fin 4, Real.sqrt (g.inner (radialCurve (I := I) g p x t)
          ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (radialJacobiField (I := I) g p x w t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
            (basis (slots 0))) a)
          ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (radialJacobiField (I := I) g p x w t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
            (basis (slots 0))) a)) := happly
    _ ≤ B := hB (slots 0)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
private theorem radialSlotProd_basis_le
    {Idx : Type*} [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {q : M}
    (basis : Module.Basis Idx Real (TangentSpace I q))
    (hON : ∀ i j : Idx,
      g.inner q (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (J V : TangentSpace I q) (i : Idx) :
    ∏ a : Fin 4, Real.sqrt (g.inner q
        ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          J V V (basis i)) a)
        ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          J V V (basis i)) a)) ≤
      Real.sqrt (g.inner q J J) * (Real.sqrt (g.inner q V V)) ^ 2 := by
  have hunit : Real.sqrt (g.inner q (basis i) (basis i)) = 1 := by
    rw [hON i i]
    simp
  rw [Fin.prod_univ_four]
  simp [DifferentialGeometry.Geometry.Curvature.vec4, hunit, pow_two]
  ring_nf
  exact le_rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
private theorem radialSlotBound_basis_le
    {Idx : Type*} [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {q : M}
    (basis : Module.Basis Idx Real (TangentSpace I q))
    (hON : ∀ i j : Idx,
      g.inner q (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (R Jb Vb : Real) (hRnn : 0 ≤ R) (hJb : 0 ≤ Jb) (hVb : 0 ≤ Vb)
    (J V : TangentSpace I q)
    (hJ : Real.sqrt (g.inner q J J) ≤ Jb)
    (hV : Real.sqrt (g.inner q V V) ≤ Vb) (i : Idx) :
    R * (∏ a : Fin 4, Real.sqrt (g.inner q
        ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          J V V (basis i)) a)
        ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          J V V (basis i)) a))) ≤
      R * Jb * Vb ^ 2 := by
  have hprod := radialSlotProd_basis_le (I := I) g basis hON J V i
  have hVsq :
      (Real.sqrt (g.inner q V V)) ^ 2 ≤ Vb ^ 2 := by
    have habs :
        |Real.sqrt (g.inner q V V)| ≤ |Vb| := by
      simpa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hVb] using hV
    exact sq_le_sq.mpr habs
  have hprod_bound :
      ∏ a : Fin 4, Real.sqrt (g.inner q
          ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            J V V (basis i)) a)
          ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            J V V (basis i)) a)) ≤
        Jb * Vb ^ 2 := by
    calc
      ∏ a : Fin 4, Real.sqrt (g.inner q
          ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            J V V (basis i)) a)
          ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            J V V (basis i)) a))
          ≤ Real.sqrt (g.inner q J J) *
              (Real.sqrt (g.inner q V V)) ^ 2 := hprod
      _ ≤ Jb * Vb ^ 2 := by
          exact mul_le_mul hJ hVsq (sq_nonneg _) hJb
  calc
    R * (∏ a : Fin 4, Real.sqrt (g.inner q
        ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          J V V (basis i)) a)
        ((DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          J V V (basis i)) a)))
        ≤ R * (Jb * Vb ^ 2) := mul_le_mul_of_nonneg_left hprod_bound hRnn
    _ = R * Jb * Vb ^ 2 := by ring

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem radialCurvTermFlat_normSq_le_card_of_bounds
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : Real)
    (basis : Module.Basis Idx Real (TangentSpace I (radialCurve (I := I) g p x t)))
    (hON : ∀ i j : Idx,
      g.inner (radialCurve (I := I) g p x t) (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (Jb Vb : Real) (hJb : 0 ≤ Jb) (hVb : 0 ≤ Vb)
    (hJ : Real.sqrt (g.inner (radialCurve (I := I) g p x t)
      (radialJacobiField (I := I) g p x w t)
      (radialJacobiField (I := I) g p x w t)) ≤ Jb)
    (hV : Real.sqrt (g.inner (radialCurve (I := I) g p x t)
      (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
      (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) ≤ Vb) :
    Tensor0SBundle.normSq0S (I := I) g (radialCurve (I := I) g p x t) 1
        (radialCurvTermFlat (I := I) g p x w t) ≤
      (Fintype.card (Fin 1 -> Idx) : Real) *
        (Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) *
          Jb * Vb ^ 2) ^ 2 := by
  classical
  set R : Real := Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
    (radialCurve (I := I) g p x t) 4
    (DifferentialGeometry.Geometry.Curvature.metricRm04At
      (I := I) (M := M) g (radialCurve (I := I) g p x t)))
  have hRnn : 0 ≤ R := by
    simp [R]
  have hBnn : 0 ≤ R * Jb * Vb ^ 2 :=
    mul_nonneg (mul_nonneg hRnn hJb) (pow_nonneg hVb 2)
  refine radialCurvTermFlat_normSq_le_card
    (I := I) g p x w t basis hON (R * Jb * Vb ^ 2) hBnn ?_
  intro i
  simpa [R] using
    radialSlotBound_basis_le (I := I) g basis hON R Jb Vb hRnn hJb hVb
      (radialJacobiField (I := I) g p x w t)
      (curveVelocity (I := I) (radialCurve (I := I) g p x) t) hJ hV i


private theorem sqrt_le_sqrt_mul_of_sq_le {A C B : Real}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (h : A ≤ C * B ^ 2) :
    Real.sqrt A ≤ Real.sqrt C * B := by
  calc
    Real.sqrt A ≤ Real.sqrt (C * B ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt C * Real.sqrt (B ^ 2) := Real.sqrt_mul hC _
    _ = Real.sqrt C * B := by rw [Real.sqrt_sq hB]

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem radialCurvTermFlat_sqrt_le_card_of_velocity_bound
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : Real)
    (basis : Module.Basis Idx Real (TangentSpace I (radialCurve (I := I) g p x t)))
    (hON : ∀ i j : Idx,
      g.inner (radialCurve (I := I) g p x t) (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (Vb : Real) (hVb : 0 ≤ Vb)
    (hV : Real.sqrt (g.inner (radialCurve (I := I) g p x t)
      (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
      (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) ≤ Vb) :
    Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
        (radialCurve (I := I) g p x t) 1
        (radialCurvTermFlat (I := I) g p x w t)) ≤
      Real.sqrt ((Fintype.card (Fin 1 -> Idx) : Real)) *
        (Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) *
          Real.sqrt (g.inner (radialCurve (I := I) g p x t)
            (radialJacobiField (I := I) g p x w t)
            (radialJacobiField (I := I) g p x w t)) *
          Vb ^ 2) := by
  classical
  set Jb : Real := Real.sqrt (g.inner (radialCurve (I := I) g p x t)
    (radialJacobiField (I := I) g p x w t)
    (radialJacobiField (I := I) g p x w t))
  set R : Real := Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
    (radialCurve (I := I) g p x t) 4
    (DifferentialGeometry.Geometry.Curvature.metricRm04At
      (I := I) (M := M) g (radialCurve (I := I) g p x t)))
  have hJb : 0 ≤ Jb := by
    simp [Jb]
  have hBnn : 0 ≤ R * Jb * Vb ^ 2 := by
    exact mul_nonneg (mul_nonneg (by simp [R]) hJb) (pow_nonneg hVb 2)
  have hsq := radialCurvTermFlat_normSq_le_card_of_bounds
    (I := I) g p x w t basis hON Jb Vb hJb hVb (by simp [Jb]) hV
  have hcard : 0 ≤ (Fintype.card (Fin 1 -> Idx) : Real) := by
    exact Nat.cast_nonneg _
  simpa [R, Jb] using
    sqrt_le_sqrt_mul_of_sq_le hcard hBnn hsq

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem radialCurvTermFlat_sqrt_le_K
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (t : Real)
    (basis : Module.Basis Idx Real (TangentSpace I (radialCurve (I := I) g p x t)))
    (hON : ∀ i j : Idx,
      g.inner (radialCurve (I := I) g p x t) (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (K Vb : Real) (hVb : 0 ≤ Vb)
    (hV : Real.sqrt (g.inner (radialCurve (I := I) g p x t)
      (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
      (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) ≤ Vb)
    (hRm :
      Real.sqrt ((Fintype.card (Fin 1 -> Idx) : Real)) *
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) *
        Vb ^ 2 ≤ K) :
    Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
        (radialCurve (I := I) g p x t) 1
        (radialCurvTermFlat (I := I) g p x w t)) ≤
      K * Real.sqrt (g.inner (radialCurve (I := I) g p x t)
        (radialJacobiField (I := I) g p x w t)
        (radialJacobiField (I := I) g p x w t)) := by
  set Cn : Real := Real.sqrt ((Fintype.card (Fin 1 -> Idx) : Real))
  set Rn : Real := Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
    (radialCurve (I := I) g p x t) 4
    (DifferentialGeometry.Geometry.Curvature.metricRm04At
      (I := I) (M := M) g (radialCurve (I := I) g p x t)))
  set Jn : Real := Real.sqrt (g.inner (radialCurve (I := I) g p x t)
    (radialJacobiField (I := I) g p x w t)
    (radialJacobiField (I := I) g p x w t))
  have hbase := radialCurvTermFlat_sqrt_le_card_of_velocity_bound
    (I := I) g p x w t basis hON Vb hVb hV
  have hcoef : Cn * Rn * Vb ^ 2 ≤ K := by
    simpa [Cn, Rn] using hRm
  have hJn : 0 ≤ Jn := by
    simp [Jn]
  have hstep : Cn * (Rn * Jn * Vb ^ 2) ≤ K * Jn := by
    calc
      Cn * (Rn * Jn * Vb ^ 2) = (Cn * Rn * Vb ^ 2) * Jn := by ring
      _ ≤ K * Jn := mul_le_mul_of_nonneg_right hcoef hJn
  exact hbase.trans (by simpa [Cn, Rn, Jn] using hstep)

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
theorem curv_sq_of_flat_Ioo
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) {K b : Real}
    (hK : 0 ≤ K)
    (hcurv : ∀ t ∈ Ioo (0 : Real) b,
      Real.sqrt (Tensor0SBundle.cotangentInner (I := I) g
        (radialCurve (I := I) g p x t)
        (radialCurvTermFlat (I := I) g p x w t)
        (radialCurvTermFlat (I := I) g p x w t)) ≤
        K * Real.sqrt (g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t))) :
    ∀ t ∈ Ioo (0 : Real) b,
      g.inner (radialCurve (I := I) g p x t)
        (radialCurvTerm (I := I) g p x w t)
        (radialCurvTerm (I := I) g p x w t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  intro t ht
  exact inner_sq_le_of_sqrt_le (I := I) g hK
    (by
      have h := hcurv t ht
      rw [radialCurvTermFlat_inner] at h
      exact h)

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
theorem curv_sq_of_fiber_Ioo
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) {K b : Real}
    (hK : 0 ≤ K)
    (hcurv : ∀ t ∈ Ioo (0 : Real) b,
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
        (radialCurve (I := I) g p x t) 1
        (radialCurvTermFlat (I := I) g p x w t)) ≤
        K * Real.sqrt (g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t))) :
    ∀ t ∈ Ioo (0 : Real) b,
      g.inner (radialCurve (I := I) g p x t)
        (radialCurvTerm (I := I) g p x w t)
        (radialCurvTerm (I := I) g p x w t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  refine curv_sq_of_flat_Ioo (I := I) g p x w hK ?_
  intro t ht
  rw [← radialCurvTermFlat_normSq_eq_cotangentInner]
  exact hcurv t ht

omit [T2Space (TangentBundle I M)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem curv_sq_of_rm04_velocity_Ioo
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) {K Vb b : Real}
    (hK : 0 ≤ K) (hVb : 0 ≤ Vb)
    (basis : ∀ t : Real, t ∈ Ioo (0 : Real) b →
      Module.Basis Idx Real (TangentSpace I (radialCurve (I := I) g p x t)))
    (hON : ∀ t (ht : t ∈ Ioo (0 : Real) b) i j,
      g.inner (radialCurve (I := I) g p x t) (basis t ht i) (basis t ht j) =
        if i = j then (1 : Real) else 0)
    (hV : ∀ t (_ht : t ∈ Ioo (0 : Real) b),
      Real.sqrt (g.inner (radialCurve (I := I) g p x t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) ≤ Vb)
    (hRm : ∀ t (_ht : t ∈ Ioo (0 : Real) b),
      Real.sqrt ((Fintype.card (Fin 1 -> Idx) : Real)) *
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) *
        Vb ^ 2 ≤ K) :
    ∀ t ∈ Ioo (0 : Real) b,
      g.inner (radialCurve (I := I) g p x t)
        (radialCurvTerm (I := I) g p x w t)
        (radialCurvTerm (I := I) g p x w t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  refine curv_sq_of_fiber_Ioo (I := I) g p x w hK ?_
  intro t ht
  exact radialCurvTermFlat_sqrt_le_K
    (I := I) g p x w t (basis t ht) (hON t ht) K Vb hVb
    (hV t ht) (hRm t ht)

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
theorem curv_sq_of_norm_Ioo
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) {K b : Real}
    (hK : 0 ≤ K)
    (hcurv : ∀ t ∈ Ioo (0 : Real) b,
      Real.sqrt (g.inner (radialCurve (I := I) g p x t)
        (radialCurvTerm (I := I) g p x w t)
        (radialCurvTerm (I := I) g p x w t)) ≤
        K * Real.sqrt (g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t))) :
    ∀ t ∈ Ioo (0 : Real) b,
      g.inner (radialCurve (I := I) g p x t)
        (radialCurvTerm (I := I) g p x w t)
        (radialCurvTerm (I := I) g p x w t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  intro t ht
  exact inner_sq_le_of_sqrt_le (I := I) g hK (hcurv t ht)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_ode_Ico_of_curvNorm
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r → ∀ {K b : Real},
      0 ≤ K → b ≤ 1 →
      (∀ t ∈ Ioo (0 : Real) b,
        Real.sqrt (g.inner (radialCurve (I := I) g p x t)
          (radialCurvTerm (I := I) g p x w t)
          (radialCurvTerm (I := I) g p x w t)) ≤
          K * Real.sqrt (g.inner (radialCurve (I := I) g p x t)
            (radialJacobiField (I := I) g p x w t)
            (radialJacobiField (I := I) g p x w t))) →
      (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x 0)
          (radialJacobiField (I := I) g p x w 0)
          (radialJacobiField (I := I) g p x w 0)) →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r, hr, hODE⟩ := exists_ode_Ico (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw K b hK hb hcurv h0
  exact hODE x w hx hw hb (curv_sq_of_norm_Ioo (I := I) g p x w hK hcurv) h0

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_ode_Ico_of_flat
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r → ∀ {K b : Real},
      0 ≤ K → b ≤ 1 →
      (∀ t ∈ Ioo (0 : Real) b,
        Real.sqrt (Tensor0SBundle.cotangentInner (I := I) g
          (radialCurve (I := I) g p x t)
          (radialCurvTermFlat (I := I) g p x w t)
          (radialCurvTermFlat (I := I) g p x w t)) ≤
          K * Real.sqrt (g.inner (radialCurve (I := I) g p x t)
            (radialJacobiField (I := I) g p x w t)
            (radialJacobiField (I := I) g p x w t))) →
      (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x 0)
          (radialJacobiField (I := I) g p x w 0)
          (radialJacobiField (I := I) g p x w 0)) →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r, hr, hODE⟩ := exists_ode_Ico (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw K b hK hb hcurv h0
  exact hODE x w hx hw hb (curv_sq_of_flat_Ioo (I := I) g p x w hK hcurv) h0

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_ode_Ico_of_fiber
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r → ∀ {K b : Real},
      0 ≤ K → b ≤ 1 →
      (∀ t ∈ Ioo (0 : Real) b,
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 1
          (radialCurvTermFlat (I := I) g p x w t)) ≤
          K * Real.sqrt (g.inner (radialCurve (I := I) g p x t)
            (radialJacobiField (I := I) g p x w t)
            (radialJacobiField (I := I) g p x w t))) →
      (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x 0)
          (radialJacobiField (I := I) g p x w 0)
          (radialJacobiField (I := I) g p x w 0)) →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r, hr, hODE⟩ := exists_ode_Ico_of_flat (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw K b hK hb hcurv h0
  refine hODE x w hx hw hK hb ?_ h0
  intro t ht
  rw [← radialCurvTermFlat_normSq_eq_cotangentInner]
  exact hcurv t ht

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_ode_Ico_of_rm04_velocity
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      ∀ {K Vb b : Real}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 →
      (basis : ∀ t : Real, t ∈ Ioo (0 : Real) b →
        Module.Basis Idx Real (TangentSpace I (radialCurve (I := I) g p x t))) →
      (∀ t (ht : t ∈ Ioo (0 : Real) b) i j,
        g.inner (radialCurve (I := I) g p x t) ((basis t ht) i) ((basis t ht) j) =
          if i = j then (1 : Real) else 0) →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt (g.inner (radialCurve (I := I) g p x t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) ≤ Vb) →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt ((Fintype.card (Fin 1 -> Idx) : Real)) *
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
            (radialCurve (I := I) g p x t) 4
            (DifferentialGeometry.Geometry.Curvature.metricRm04At
              (I := I) (M := M) g (radialCurve (I := I) g p x t))) *
          Vb ^ 2 ≤ K) →
      (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x 0)
          (radialJacobiField (I := I) g p x w 0)
          (radialJacobiField (I := I) g p x w 0)) →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r, hr, hODE⟩ := exists_ode_Ico (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw K Vb b hK hVb hb basis hON hV hRm h0
  exact hODE x w hx hw hb
    (curv_sq_of_rm04_velocity_Ioo (I := I) g p x w hK hVb basis hON hV hRm) h0

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_ode_Ico_of_rm04_launch
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      ∀ {K Vb b : Real}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 →
      Real.sqrt (g.inner p x x) ≤ Vb →
      (basis : ∀ t : Real, t ∈ Ioo (0 : Real) b →
        Module.Basis Idx Real (TangentSpace I (radialCurve (I := I) g p x t))) →
      (∀ t (ht : t ∈ Ioo (0 : Real) b) i j,
        g.inner (radialCurve (I := I) g p x t) ((basis t ht) i) ((basis t ht) j) =
          if i = j then (1 : Real) else 0) →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt ((Fintype.card (Fin 1 -> Idx) : Real)) *
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
            (radialCurve (I := I) g p x t) 4
            (DifferentialGeometry.Geometry.Curvature.metricRm04At
              (I := I) (M := M) g (radialCurve (I := I) g p x t))) *
          Vb ^ 2 ≤ K) →
      (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x 0)
          (radialJacobiField (I := I) g p x w 0)
          (radialJacobiField (I := I) g p x w 0)) →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r₀, hr₀, hODE⟩ := exists_ode_Ico_of_rm04_velocity (I := I) (Idx := Idx) g p
  refine ⟨min r₀ (expMapC2Radius (I := I) g p),
    lt_min hr₀ (DifferentialGeometry.Geometry.Riemannian.expMapC2Radius_pos
      (I := I) g p), ?_⟩
  intro x w hx hw K Vb b hK hVb hb hlaunch basis hON hRm h0
  have hx₀ : ‖x‖ < r₀ := lt_of_lt_of_le hx (min_le_left _ _)
  have hw₀ : ‖w‖ < r₀ := lt_of_lt_of_le hw (min_le_left _ _)
  have hxExp : ‖x‖ < expMapC2Radius (I := I) g p :=
    lt_of_lt_of_le hx (min_le_right _ _)
  exact hODE x w hx₀ hw₀ hK hVb hb basis hON
    (radial_speed_le (I := I) g p x hxExp hb hlaunch) hRm h0

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_ode_Ico_of_rm04
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      ∀ {K Vb b : Real}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 →
      Real.sqrt (g.inner p x x) ≤ Vb →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
            (radialCurve (I := I) g p x t) 4
            (DifferentialGeometry.Geometry.Curvature.metricRm04At
              (I := I) (M := M) g (radialCurve (I := I) g p x t))) *
          Vb ^ 2 ≤ K) →
      (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x 0)
          (radialJacobiField (I := I) g p x w 0)
          (radialJacobiField (I := I) g p x w 0)) →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  classical
  obtain ⟨r, hr, hODE⟩ :=
    exists_ode_Ico_of_rm04_launch (I := I) (Idx := Fin (Module.finrank ℝ E)) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw K Vb b hK hVb hb hlaunch hRm h0
  have hbasis :
      ∀ t : Real, t ∈ Ioo (0 : Real) b →
        ∃ basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ
            (TangentSpace I (radialCurve (I := I) g p x t)),
          ∀ i j,
            g.inner (radialCurve (I := I) g p x t) (basis i) (basis j) =
              if i = j then (1 : Real) else 0 := by
    intro t _ht
    exact exists_gON_tangentBasis_E (I := I) g (radialCurve (I := I) g p x t)
  choose basis hON using hbasis
  exact hODE x w hx hw hK hVb hb hlaunch basis
    (fun t ht i j => hON t ht i j) hRm h0

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_ode_Ico_of_rm04_norm
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      ∀ {K R Vb b : Real}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      (g.inner (radialCurve (I := I) g p x 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) 0)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x 0)
          (radialJacobiField (I := I) g p x w 0)
          (radialJacobiField (I := I) g p x w 0)) →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r, hr, hODE⟩ := exists_ode_Ico_of_rm04 (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw K R Vb b hK hVb hb hlaunch hKbound hRm h0
  refine hODE x w hx hw hK hVb hb hlaunch ?_ h0
  intro t ht
  set C : Real := Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real))
    with hC_def
  set A : Real := Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
    (radialCurve (I := I) g p x t) 4
    (DifferentialGeometry.Geometry.Curvature.metricRm04At
      (I := I) (M := M) g (radialCurve (I := I) g p x t))) with hA_def
  have hCnn : 0 ≤ C := by rw [hC_def]; exact Real.sqrt_nonneg _
  have hVsq : 0 ≤ Vb ^ 2 := sq_nonneg Vb
  have hA_le_R : A ≤ R := by rw [hA_def]; exact hRm t ht
  have hmul : C * A * Vb ^ 2 ≤ C * R * Vb ^ 2 := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le_R hCnn) hVsq
  exact le_trans hmul hKbound

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_ode_rm04_d2
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      ∀ {K R Vb b : Real}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      covDerivAlong (I := I) g (radialCurve (I := I) g p x)
        (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
          (radialJacobiField (I := I) g p x w) s) 0 = 0 →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r, hr, hODE⟩ := exists_ode_Ico_of_rm04_norm (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw K R Vb b hK hVb hb hlaunch hKbound hRm hD2
  refine hODE x w hx hw hK hVb hb hlaunch hKbound hRm ?_
  rw [hD2, radialJacobiField_zero]
  change
    g.inner (radialCurve (I := I) g p x 0)
        (0 : TangentSpace I (radialCurve (I := I) g p x 0))
        (0 : TangentSpace I (radialCurve (I := I) g p x 0)) ≤
      K ^ 2 * g.inner (radialCurve (I := I) g p x 0)
        (0 : TangentSpace I (radialCurve (I := I) g p x 0))
        (0 : TangentSpace I (radialCurve (I := I) g p x 0))
  have hz :
      g.inner (radialCurve (I := I) g p x 0)
        (0 : TangentSpace I (radialCurve (I := I) g p x 0))
        (0 : TangentSpace I (radialCurve (I := I) g p x 0)) = 0 := by
    rw [map_zero]
  rw [hz]
  rw [mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_ode_rm04_jacobian0
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      ∀ {K R Vb b : Real}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      IsJacobiAt (I := I) g (radialCurve (I := I) g p x)
        (radialJacobiField (I := I) g p x w) 0 →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r, hr, hODE⟩ := exists_ode_rm04_d2 (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw K R Vb b hK hVb hb hlaunch hKbound hRm hJacobian0
  exact hODE x w hx hw hK hVb hb hlaunch hKbound hRm
    (d2_zero_of_jacobian0 (I := I) g p x w hJacobian0)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_ode_rm04
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      ∀ {K R Vb b : Real}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r₀, hr₀, hODE⟩ := exists_ode_rm04_jacobian0 (I := I) g p
  obtain ⟨r₁, hr₁, hJacobian0⟩ :=
    exists_radialJacobi_zero_radius (I := I) g p
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro x w hx hw K R Vb b hK hVb hb hlaunch hKbound hRm
  have hx₀ : ‖x‖ < r₀ := lt_of_lt_of_le hx (min_le_left _ _)
  have hw₀ : ‖w‖ < r₀ := lt_of_lt_of_le hw (min_le_left _ _)
  have hx₁ : ‖x‖ < r₁ := lt_of_lt_of_le hx (min_le_right _ _)
  have hw₁ : ‖w‖ < r₁ := lt_of_lt_of_le hw (min_le_right _ _)
  have hJacobian0' :
      IsJacobiAt (I := I) g (radialCurve (I := I) g p x)
        (radialJacobiField (I := I) g p x w) 0 := by
    unfold radialCurve
    exact hJacobian0 x w hx₁ hw₁
  exact hODE x w hx₀ hw₀ hK hVb hb hlaunch hKbound hRm hJacobian0'

open Bundle in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_radial_jacobi_regularity_and_second_derivative_bound
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      ∀ {K R Vb b : Real}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      (∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x)
            (radialJacobiField (I := I) g p x w) t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t) t) ∧
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r₀, hr₀, hdiff⟩ := exists_radialJacobi_diff (I := I) g p
  obtain ⟨r₁, hr₁, hODE⟩ := exists_ode_rm04 (I := I) g p
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro x w hx hw K R Vb b hK hVb hb hlaunch hKbound hRm
  have hx₀ : ‖x‖ < r₀ := lt_of_lt_of_le hx (min_le_left _ _)
  have hw₀ : ‖w‖ < r₀ := lt_of_lt_of_le hw (min_le_left _ _)
  have hx₁ : ‖x‖ < r₁ := lt_of_lt_of_le hx (min_le_right _ _)
  have hw₁ : ‖w‖ < r₁ := lt_of_lt_of_le hw (min_le_right _ _)
  exact ⟨(hdiff x w hx₀ hw₀ hb).1, (hdiff x w hx₀ hw₀ hb).2,
    hODE x w hx₁ hw₁ hK hVb hb hlaunch hKbound hRm⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_rm04_basis
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x : E, ‖x‖ < r →
      ∀ {a K R Vb b : Real}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 →
      (∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ < r) →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t (_ht : t ∈ Ioo (0 : Real) b),
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (radialCurve (I := I) g p x t) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
      (∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x)
            (radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) t) t) ∧
      (∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
        DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) s) t) t) ∧
      ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) t)
          (radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) t) := by
  obtain ⟨r, hr, hdata⟩ :=
    exists_radial_jacobi_regularity_and_second_derivative_bound (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x hx a K R Vb b hK hVb hb hsmall hlaunch hKbound hRm
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact (hdata x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) hx (hsmall k)
      hK hVb hb hlaunch hKbound hRm).1
  · intro k
    exact (hdata x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) hx (hsmall k)
      hK hVb hb hlaunch hKbound hRm).2.1
  · intro k
    exact (hdata x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) hx (hsmall k)
      hK hVb hb hlaunch hKbound hRm).2.2

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_rm04_pack
    (g : SmoothRiemannianMetric I M)
    (p : M) :
    ∃ r : Real, 0 < r ∧
      (∀ x : E, ‖x‖ < r →
        ∀ {a K R Vb b : Real}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 →
        (∀ k : Fin (Module.finrank ℝ E), ‖a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ < r) →
        Real.sqrt (g.inner p x x) ≤ Vb →
        Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
            R * Vb ^ 2 ≤ K →
        (∀ t (_ht : t ∈ Ioo (0 : Real) b),
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
            (radialCurve (I := I) g p x t) 4
            (DifferentialGeometry.Geometry.Curvature.metricRm04At
              (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R) →
        (∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
          DifferentiableAt ℝ
            (chartRepAt (I := I) (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) t) t) ∧
        (∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Icc (0 : ℝ) b,
          DifferentiableAt ℝ
            (chartRepAt (I := I) (radialCurve (I := I) g p x)
              (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) s) t) t) ∧
        ∀ k : Fin (Module.finrank ℝ E), ∀ t ∈ Ico (0 : Real) b,
          g.inner (radialCurve (I := I) g p x t)
            (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) s) t)
            (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
                (radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) s) t)
          ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
            (radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) t)
            (radialJacobiField (I := I) g p x (a • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) t)) ∧
      (∀ x w : E, ‖x‖ < r → ‖w‖ < r →
        (covDerivAlong (I := I) g
          (fun v : ℝ => (expMap (I := I) g p (show TangentSpace I p from (v • x)) : M))
          (radialJacobiField (I := I) g p x w) 0 : E) = w) := by
  obtain ⟨r₀, hr₀, hdata⟩ := exists_rm04_basis (I := I) g p
  obtain ⟨r₁, hr₁, hderiv⟩ := exists_radialJacobi_deriv_radius (I := I) g p
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_, ?_⟩
  · intro x hx a K R Vb b hK hVb hb hsmall hlaunch hKbound hRm
    have hx₀ : ‖x‖ < r₀ := lt_of_lt_of_le hx (min_le_left _ _)
    refine hdata x hx₀ hK hVb hb ?_ hlaunch hKbound hRm
    intro k
    exact lt_of_lt_of_le (hsmall k) (min_le_left _ _)
  · intro x w hx hw
    have hx₁ : ‖x‖ < r₁ := lt_of_lt_of_le hx (min_le_right _ _)
    have hw₁ : ‖w‖ < r₁ := lt_of_lt_of_le hw (min_le_right _ _)
    exact hderiv x w hx₁ hw₁

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space (TangentBundle I M)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem rm04_Ioo_of_region
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {R b : Real} {U : Set M}
    (hcurve : ∀ t : Real, t ∈ Ioo (0 : Real) b →
      radialCurve (I := I) g p x t ∈ U)
    (hRmU : ∀ q : M, q ∈ U →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g q 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At
          (I := I) (M := M) g q)) ≤ R) :
    ∀ t (_ht : t ∈ Ioo (0 : Real) b),
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
        (radialCurve (I := I) g p x t) 4
        (DifferentialGeometry.Geometry.Curvature.metricRm04At
          (I := I) (M := M) g (radialCurve (I := I) g p x t))) ≤ R := by
  intro t ht
  exact hRmU _ (hcurve t ht)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_ode_rm04_on
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      ∀ {K R Vb b : Real} {U : Set M}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ t : Real, t ∈ Ioo (0 : Real) b →
        radialCurve (I := I) g p x t ∈ U) →
      (∀ q : M, q ∈ U →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g q 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g q)) ≤ R) →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r, hr, hODE⟩ := exists_ode_rm04 (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw K R Vb b U hK hVb hb hlaunch hKbound hcurve hRmU
  exact hODE x w hx hw hK hVb hb hlaunch hKbound
    (rm04_Ioo_of_region (I := I) g p x hcurve hRmU)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_ode_expBall
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      ∀ {K R Vb b ρ : Real}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 → ‖x‖ < ρ →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ q : M, q ∈
        (fun v : TangentSpace I p => expMap (I := I) g p v) ''
          {v : TangentSpace I p | ‖v‖ < ρ} →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g q 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g q)) ≤ R) →
      IsJacobiAt (I := I) g (radialCurve (I := I) g p x)
        (radialJacobiField (I := I) g p x w) 0 →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r, hr, hODE⟩ := exists_ode_rm04_jacobian0 (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw K R Vb b ρ hK hVb hb hxρ hlaunch hKbound hRm hJacobian0
  exact hODE x w hx hw hK hVb hb hlaunch hKbound
    (rm04_Ioo_of_region (I := I) g p x
      (radial_mem_expBall (I := I) g p x hxρ hb) hRm) hJacobian0

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_ode_global
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : Real, 0 < r ∧ ∀ x w : E, ‖x‖ < r → ‖w‖ < r →
      ∀ {K R Vb b ρ : Real}, 0 ≤ K → 0 ≤ Vb → b ≤ 1 → ‖x‖ < ρ →
      Real.sqrt (g.inner p x x) ≤ Vb →
      Real.sqrt ((Fintype.card (Fin 1 -> Fin (Module.finrank ℝ E)) : Real)) *
          R * Vb ^ 2 ≤ K →
      (∀ q : M,
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g q 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g q)) ≤ R) →
      IsJacobiAt (I := I) g (radialCurve (I := I) g p x)
        (radialJacobiField (I := I) g p x w) 0 →
      ∀ t ∈ Ico (0 : Real) b,
        g.inner (radialCurve (I := I) g p x t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
          (covDerivAlong (I := I) g (radialCurve (I := I) g p x)
            (fun s => covDerivAlong (I := I) g (radialCurve (I := I) g p x)
              (radialJacobiField (I := I) g p x w) s) t)
        ≤ K ^ 2 * g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p x w t)
          (radialJacobiField (I := I) g p x w t) := by
  obtain ⟨r, hr, hODE⟩ := exists_ode_expBall (I := I) g p
  refine ⟨r, hr, ?_⟩
  intro x w hx hw K R Vb b ρ hK hVb hb hxρ hlaunch hKbound hRm hJacobian0
  exact hODE x w hx hw hK hVb hb hxρ hlaunch hKbound
    (fun q _hq => hRm q) hJacobian0


end Radial

end VolumeComparison
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/Radial/Gronwall.lean ======
