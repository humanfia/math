-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Coordinates/Frame/ChangeOfBasis.lean, DifferentialGeometry/Geometry/Coordinates/Connection/ChangeOfBasis.lean, DifferentialGeometry/Geometry/Connection/ChartBridge/Connection/Frame.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/DifferenceContinuity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Submission.DG.Geometry.Coordinates.Frame.Chart
import Submission.DG.Geometry.Coordinates.Connection.Christoffel
import Submission.DG.Geometry.Connection.LocalFrameRegularity
import Submission.DG.Geometry.Coordinates.Frame.Coordinate
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Hessian
import Submission.DG.Geometry.Metric.Family.TensorNorm
import Submission.DG.Geometry.Connection.LeviCivita.DifferenceCoordinates

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Coordinates/Frame/ChangeOfBasis.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section ChangeOfBasis

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem localFrame_eq_sum_repr
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (b : Module.Basis ι ℝ E) (c : Module.Basis κ ℝ E)
    (j : κ) :
    e.localFrame c j = ∑ a, b.repr (c j) a • e.localFrame b a := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply]
  by_cases hx : x ∈ e.baseSet
  · simp only [e.localFrame_apply_of_mem_baseSet _ hx,
      Trivialization.basisAt, Module.Basis.map_apply]
    simpa only [map_sum, map_smul] using
      congrArg (e.linearEquivAt ℝ x hx).symm (b.sum_repr (c j)).symm
  · simp only [e.localFrame_apply_of_notMem _ hx, smul_zero, Finset.sum_const_zero]

omit [Fintype ι] [Fintype κ] in
theorem localFrame_coeff_localFrame
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (b : Module.Basis ι ℝ E) (c : Module.Basis κ ℝ E)
    {x : M} (hx : x ∈ e.baseSet) (i : ι) (k : κ) :
    e.localFrameCoeff I c k x (e.localFrame b i x) = c.repr (b i) k := by
  rw [e.localFrameCoeff_apply_of_mem_baseSet c hx,
    e.localFrame_apply_of_mem_baseSet b hx]
  simp only [Trivialization.basisAt, Module.Basis.map_apply, Module.Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]

end ChangeOfBasis

variable [Module.Finite ℝ E]

theorem chartBasisVecFiber_eq_localFrame (α : M) :
    chartBasisVecFiber (I := I) α =
      (trivializationAt E (TangentSpace I) α).localFrame (chartModelBasis E) := by
  funext i x
  by_cases hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet
  · rw [Trivialization.localFrame_apply_of_mem_baseSet _ _ hx]
    rw [chartBasisVecFiber, Trivialization.symmL_apply _ hx]
    rfl
  · rw [Trivialization.localFrame_apply_of_notMem _ _ hx]
    exact Trivialization.symmL_apply_of_notMem _ hx _

theorem chartBasisVecFiber_isLocalFrame (α : M) :
    IsLocalFrameOn I E 1 (chartBasisVecFiber (I := I) α)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  rw [chartBasisVecFiber_eq_localFrame]
  exact (trivializationAt E (TangentSpace I) α).isLocalFrameOn_localFrame_baseSet
    I 1 (chartModelBasis E)

end DifferentialGeometry.Tensor.Coordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/Frame/ChangeOfBasis.lean ======

-- ====== begin DifferentialGeometry/Geometry/Coordinates/Connection/ChangeOfBasis.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {ι κ : Type*} [Fintype ι]

theorem christoffelSymbolInFrame_change_basis
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (b : Module.Basis ι ℝ E) (c : Module.Basis κ ℝ E)
    {x : M} (hx : x ∈ e.baseSet) (i j k : κ) :
    christoffelSymbolInFrame cov (e.localFrame c)
      (e.isLocalFrameOn_localFrame_baseSet I 1 c) x i j k =
      ∑ a, ∑ d, ∑ m,
        (b.repr (c j) a * b.repr (c i) d * c.repr (b m) k) *
          christoffelSymbolInFrame cov (e.localFrame b)
            (e.isLocalFrameOn_localFrame_baseSet I 1 b) x d a m := by
  classical
  have hdiff (a : ι) : MDiffAt (T% (e.localFrame b a)) x :=
    ((e.isLocalFrameOn_localFrame_baseSet I 1 b).contMDiffAt
      e.open_baseSet hx a).mdifferentiableAt one_ne_zero
  have hterm (a : ι) :
      MDiffAt (T% (b.repr (c j) a • e.localFrame b a)) x :=
    mdifferentiableAt_const.smul_section (hdiff a)
  have hcov : (cov (e.localFrame c j) x) (e.localFrame c i x) =
      ∑ a, ∑ d, (b.repr (c j) a * b.repr (c i) d) •
        (cov (e.localFrame b a) x) (e.localFrame b d x) := by
    rw [localFrame_eq_sum_repr e b c j]
    rw [covariantDerivative_finset_sum_tangent cov Finset.univ _ _ hterm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cov.isCovariantDerivativeOnUniv.smul_const _ (hdiff a)]
    simp only [smul_apply]
    rw [congrFun (localFrame_eq_sum_repr e b c i) x]
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
  change e.localFrameCoeff I c k x
    ((cov (e.localFrame c j) x) (e.localFrame c i x)) = _
  rw [hcov, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [covariantDerivative_eq_sum_christoffel cov (e.localFrame b)
    (e.isLocalFrameOn_localFrame_baseSet I 1 b) hx d a]
  simp only [Finset.smul_sum, map_sum, map_smul, smul_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  change (b.repr (c j) a * b.repr (c i) d *
      christoffelSymbolInFrame cov (e.localFrame b)
        (e.isLocalFrameOn_localFrame_baseSet I 1 b) x d a m) *
      e.localFrameCoeff I c k x (e.localFrame b m x) = _
  rw [localFrame_coeff_localFrame e b c hx]
  ring

end DifferentialGeometry.Tensor.Coordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/Connection/ChangeOfBasis.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartBridge/Connection/Frame.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Tensor.Coordinates

open Geometry.Connection Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [I.Boundaryless]

theorem christoffelSymbolInFrame_chartBasisVecFiber
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (i j k : Fin (Module.finrank ℝ E)) :
    christoffelSymbolInFrame (LeviCivita (I := I) g)
      (chartBasisVecFiber (I := I) α) (chartBasisVecFiber_isLocalFrame α) x i j k =
      chartChristoffel g α i j k (extChartAt I α x) := by
  classical
  have hx' := chartLeviCivitaGoodSet_mem_baseSet hx
  let hframe := chartBasisVecFiber_isLocalFrame (I := I) α
  unfold christoffelSymbolInFrame
  rw [LeviCivita_chartBasisVec_alpha_basis_apply g α i j hx]
  change hframe.coeff k x _ = _
  have hcoeff (r : Fin (Module.finrank ℝ E)) :
      hframe.coeff k x (chartBasisVecFiber (I := I) α r x) =
        if r = k then 1 else 0 := by
    rw [IsLocalFrameOn.coeff, dite_eq_left hx', ← hframe.toBasisAt_coe hx' r]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [map_sum, map_smul, smul_eq_mul, hcoeff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem chartChristoffel_eq_sum_coordinateFrame
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ coordinateFrameSet (I := I) α)
    (i j k : Fin (Module.finrank ℝ E)) :
    chartChristoffel g α i j k (extChartAt I α x) =
      ∑ a, ∑ d, ∑ m,
        ((Module.finBasis ℝ E).repr (chartModelBasis E j) a *
          (Module.finBasis ℝ E).repr (chartModelBasis E i) d *
          (chartModelBasis E).repr (Module.finBasis ℝ E m) k) *
        christoffelSymbolInFrame (LeviCivita (I := I) g)
          (coordinateFrameAt (I := I) α) (coordinateFrameAt_isLocalFrame_one α)
          x d a m := by
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source, extChartAt_source]
    exact hx
  have hmodel : christoffelSymbolInFrame (LeviCivita (I := I) g)
      ((trivializationAt E (TangentSpace I) α).localFrame (chartModelBasis E))
      ((trivializationAt E (TangentSpace I) α).isLocalFrameOn_localFrame_baseSet
        I 1 (chartModelBasis E)) x i j k =
      chartChristoffel g α i j k (extChartAt I α x) := by
    simpa only [chartBasisVecFiber_eq_localFrame] using
      christoffelSymbolInFrame_chartBasisVecFiber g α hxgood i j k
  rw [← hmodel]
  exact christoffelSymbolInFrame_change_basis (LeviCivita (I := I) g)
    (trivializationAt E (TangentSpace I) α) (Module.finBasis ℝ E) (chartModelBasis E)
    (chartLeviCivitaGoodSet_mem_baseSet hxgood) i j k

end DifferentialGeometry.Tensor.Coordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartBridge/Connection/Frame.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/DifferenceContinuity.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Filter
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

private theorem connectionDifferenceLowAt_chart_tendsto_zero
    {T : Type*} {l : Filter T}
    (g₁ g₂ : T → SmoothRiemannianMetric I M)
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      Tendsto (fun t => chartGramMatrix (I := I) (g₁ t) x x i j) l
        (𝓝 (chartGramMatrix (I := I) g₀ x x i j)))
    (hconn₁ : ∀ i j k : Fin (Module.finrank ℝ E),
      Tendsto (fun t => chartChristoffel (I := I) (g₁ t) x i j k (extChartAt I x x)) l
        (𝓝 (chartChristoffel (I := I) g₀ x i j k (extChartAt I x x))))
    (hconn₂ : ∀ i j k : Fin (Module.finrank ℝ E),
      Tendsto (fun t => chartChristoffel (I := I) (g₂ t) x i j k (extChartAt I x x)) l
        (𝓝 (chartChristoffel (I := I) g₀ x i j k (extChartAt I x x))))
    (K : Fin 3 → Fin (Module.finrank ℝ E)) :
    Tendsto (fun t => connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x
      (fun a => chartBasisVecFiber (I := I) x (K a) x)) l (𝓝 0) := by
  have hterm (m : Fin (Module.finrank ℝ E)) :
      Tendsto (fun t =>
        (chartChristoffel (I := I) (g₁ t) x (K 0) (K 1) m (extChartAt I x x) -
          chartChristoffel (I := I) (g₂ t) x (K 0) (K 1) m (extChartAt I x x)) *
            chartGramMatrix (I := I) (g₁ t) x x m (K 2)) l (𝓝 0) := by
    simpa only [sub_self, zero_mul] using
      ((hconn₁ (K 0) (K 1) m).sub (hconn₂ (K 0) (K 1) m)).mul (hgram m (K 2))
  simpa only [connChartComp (g₁ _) (g₂ _) x K
      (self_mem_chartLeviCivitaGoodSet (I := I) (α := x)), Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun m _ => hterm m)

theorem tendsto_connectionDifferenceSq_zero_of_chartChristoffel
    {T : Type*} {l : Filter T}
    (g₁ g₂ : T → SmoothRiemannianMetric I M)
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      Tendsto (fun t => chartGramMatrix (I := I) (g₁ t) x x i j) l
        (𝓝 (chartGramMatrix (I := I) g₀ x x i j)))
    (hconn₁ : ∀ i j k : Fin (Module.finrank ℝ E),
      Tendsto (fun t => chartChristoffel (I := I) (g₁ t) x i j k (extChartAt I x x)) l
        (𝓝 (chartChristoffel (I := I) g₀ x i j k (extChartAt I x x))))
    (hconn₂ : ∀ i j k : Fin (Module.finrank ℝ E),
      Tendsto (fun t => chartChristoffel (I := I) (g₂ t) x i j k (extChartAt I x x)) l
        (𝓝 (chartChristoffel (I := I) g₀ x i j k (extChartAt I x x)))) :
    Tendsto (fun t => connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x) l (𝓝 0) := by
  exact DifferentialGeometry.Tensor0SBundle.tendsto_normSq0S_zero_of_chart_components
    g₁ g₀ x (fun t => connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) hgram
    (connectionDifferenceLowAt_chart_tendsto_zero g₁ g₂ g₀ x hgram hconn₁ hconn₂)

end DifferentialGeometry.PDE.RicciFlow

end

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private theorem leviCivita_difference_eq_sum
    (g g₀ : SmoothRiemannianMetric I M) (x : M)
    (u w : TangentSpace I x)
    (hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    CovariantDerivative.difference (LeviCivita (I := I) g) (LeviCivita (I := I) g₀) x u w =
      ∑ j, ∑ i,
        ((chartBasisFamily (I := I) x hx).repr u j *
          (chartBasisFamily (I := I) x hx).repr w i) •
          ∑ k, (chartChristoffel (I := I) g x i j k (extChartAt I x x) -
            chartChristoffel (I := I) g₀ x i j k (extChartAt I x x)) •
              chartBasisVecFiber (I := I) x k x := by
  classical
  let b := chartBasisFamily (I := I) x hx
  let A := CovariantDerivative.difference
    (LeviCivita (I := I) g) (LeviCivita (I := I) g₀) x
  have hchart (i j : Fin (Module.finrank ℝ E)) :
      A (b j) (b i) =
        ∑ k, (chartChristoffel (I := I) g x i j k (extChartAt I x x) -
          chartChristoffel (I := I) g₀ x i j k (extChartAt I x x)) •
            chartBasisVecFiber (I := I) x k x := by
    dsimp only [A, b]
    rw [chartBasisFamily_apply, chartBasisFamily_apply,
      christoffelSymbolDifference_expansion _ _ _ (chartBasisVecFiber_isLocalFrame x) hx]
    refine Finset.sum_congr rfl fun k _ => ?_
    apply congrArg (fun c : ℝ => c • chartBasisVecFiber (I := I) x k x)
    rw [christoffelSymbolDifferenceInFrame_eq_sub _ _ _ _ i j k
      (chartBasisVec_alpha_mdifferentiableAt (I := I) x j
        (self_mem_chartLeviCivitaGoodSet (I := I) (α := x))),
      christoffelSymbolInFrame_chartBasisVecFiber g x
        (self_mem_chartLeviCivitaGoodSet (I := I) (α := x)),
      christoffelSymbolInFrame_chartBasisVecFiber g₀ x
        (self_mem_chartLeviCivitaGoodSet (I := I) (α := x))]
  have hu : A u = ∑ j, b.repr u j • A (b j) := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [map_sum, map_smul]
  have hw (j) : A (b j) w = ∑ i, b.repr w i • A (b j) (b i) := by
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul]
  change A u w = _
  rw [hu]
  simp only [sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hw j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, hchart]

theorem tendsto_leviCivita_difference_zero_of_chartChristoffel
    {T : Type*} {l : Filter T}
    (g : T → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M)
    (x : M)
    (hconn : ∀ i j k : Fin (Module.finrank ℝ E),
      Tendsto (fun t => chartChristoffel (I := I) (g t) x i j k (extChartAt I x x)) l
        (𝓝 (chartChristoffel (I := I) g₀ x i j k (extChartAt I x x))))
    (u w : TangentSpace I x) :
    Tendsto (fun t => CovariantDerivative.difference
      (LeviCivita (I := I) (g t)) (LeviCivita (I := I) g₀) x u w) l (𝓝 0) := by
  classical
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  let b := chartBasisFamily (I := I) x hx
  have hsum (i j) : Tendsto (fun t =>
      ∑ k, (chartChristoffel (I := I) (g t) x i j k (extChartAt I x x) -
        chartChristoffel (I := I) g₀ x i j k (extChartAt I x x)) •
          chartBasisVecFiber (I := I) x k x) l (𝓝 0) := by
    simpa only [sub_self, zero_smul, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun k _ =>
        ((hconn i j k).sub (tendsto_const_nhds (x :=
          chartChristoffel (I := I) g₀ x i j k (extChartAt I x x)))).smul
          (tendsto_const_nhds (x := chartBasisVecFiber (I := I) x k x)))
  have h := tendsto_finsetSum Finset.univ fun j _ =>
    tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_const_nhds (x := b.repr u j * b.repr w i)).smul (hsum i j)
  simpa only [b, leviCivita_difference_eq_sum _ _ x u w hx,
    smul_zero, Finset.sum_const_zero] using h

theorem tendsto_leviCivita_difference_pairing_zero_of_chartChristoffel
    {T : Type*} {l : Filter T}
    (g : T → SmoothRiemannianMetric I M) (g₀ h : SmoothRiemannianMetric I M)
    (x : M)
    (hconn : ∀ i j k : Fin (Module.finrank ℝ E),
      Tendsto (fun t => chartChristoffel (I := I) (g t) x i j k (extChartAt I x x)) l
        (𝓝 (chartChristoffel (I := I) g₀ x i j k (extChartAt I x x))))
    (u w v : TangentSpace I x) :
    Tendsto (fun t => h.inner x (CovariantDerivative.difference
      (LeviCivita (I := I) (g t)) (LeviCivita (I := I) g₀) x u w) v) l (𝓝 0) := by
  have ht := tendsto_leviCivita_difference_zero_of_chartChristoffel g g₀ x hconn u w
  have hc : Continuous (fun z : TangentSpace I x => h.inner x z v) :=
    (h.inner x).continuous.clm_apply continuous_const
  simpa only [Function.comp_def, map_zero, zero_apply] using
    hc.continuousAt.tendsto.comp ht

end DifferentialGeometry.Geometry.Connection

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/DifferenceContinuity.lean ======
