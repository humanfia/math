-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/Uniform/DerivativeNorm.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Derivatives/TensorIdentification.lean, DifferentialGeometry/Geometry/Metric/TensorInner/FiberNorm/SlotSubstitutionBound.lean, DifferentialGeometry/Geometry/Curvature/RoughLaplacian/MovingFrame/CurvatureTraceFiberEnergy.lean, DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/MetricTraceIntertwining.lean, DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Pointwise/FirstOrder/Bounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.CurvatureOperator.Derivatives.RicciEndomorphism
import Submission.DG.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame
import Submission.DG.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
import Submission.DG.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.OperatorNorm
import Submission.DG.Geometry.Connection.MetricCompatibility.Commutation.SecondOrder
import Submission.DG.Geometry.Curvature.CurvatureOperator.Derivatives.Slotwise
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.Chebyshev
import Submission.DG.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative
import Submission.DG.Geometry.Connection.MetricCompatibility.Commutation.ParallelNaturality
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.TensorRS
import Submission.DG.Tensor.RSTensor.Coordinates.Field
import Submission.DG.Geometry.Curvature.RoughLaplacian.MovingFrame.CurvatureTraceSmoothness
import Submission.DG.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.Proportional
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Bound
import Submission.DG.Geometry.Curvature.SecondOrderDefect.GradientSlotLeibniz
import Submission.DG.Geometry.Curvature.Bochner.Tensor.Pointwise.Basic
import Submission.DG.Geometry.Curvature.RoughLaplacian.Commutator.FixedFieldThirdOrder
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
import Submission.DG.Analysis.Integration.L2.Tensor.FiberNormBounds
import Submission.DG.Geometry.Connection.TensorNabla.FiberNorm.FrameSum
import Submission.DG.Geometry.Curvature.SecondOrderDefect.MetricTraceFrame
import Submission.DG.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Parseval
import Submission.DG.Geometry.Curvature.CurvatureOperator.Derivatives.Pointwise

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/Uniform/DerivativeNorm.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor0SNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_self_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    0 ≤ g.inner x v v := by
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0]; simp
  · exact (g.pos x v hv0).le

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma nablaBaseSlotCurv_eq_of_leftMidRight
    (g : SmoothRiemannianMetric I M)
    (X X' Y Y' Z Z' : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (hXX' : (X : Π b : M, TangentSpace I b) x = X' x)
    (hYY' : (Y : Π b : M, TangentSpace I b) x = Y' x)
    (hZZ' : (Z : Π b : M, TangentSpace I b) x = Z' x) (u : TangentSpace I x) :
    nablaBaseSlotCurv (I := I) g X Y Z x u = nablaBaseSlotCurv (I := I) g X' Y' Z' x u := by
  classical
  rw [nablaBaseSlotCurv_eq_of_leftMid (I := I) g X X' Y Y' Z x hXX' hYY' u]
  have hext : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b => smoothExtensionTangent (I := I) x u b)) :=
    smoothExtensionTangent_contMDiff (I := I) x u
  have hswap : ∀ W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      nablaBaseSlotCurv (I := I) g X' Y' W x u =
        - nablaBaseSlotCurv (I := I) g X' W Y' x u := by
    intro W
    rw [nablaBaseSlotCurv_eq_nablaCurvSec, nablaBaseSlotCurv_eq_nablaCurvSec]
    exact nablaCurvSec_swap23 (g := g) Y'.contMDiff W.contMDiff hext
  rw [hswap Z, hswap Z']
  exact neg_inj.mpr
    (nablaBaseSlotCurv_eq_of_leftMid (I := I) g X' X' Z Z' Y' x rfl hZZ' u)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma nablaBaseSlotCurv_chartBasisVec_alpha_value
    (g : SmoothRiemannianMetric I M) (α : M)
    (p q r s : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (Sp Sq Sr : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hSp : (Sp : Π b : M, TangentSpace I b) x = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x)
    (hSq : (Sq : Π b : M, TangentSpace I b) x = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q x)
    (hSr : (Sr : Π b : M, TangentSpace I b) x = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α r x) :
    nablaBaseSlotCurv (I := I) g Sp Sq Sr x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α s x) =
      ∑ l : Fin (Module.finrank ℝ E),
        nablaChartRiemannCoeff (I := I) g α p q r s l (extChartAt I α x) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x := by
  classical
  obtain ⟨Xp, Up, hXp_sm, hUp_open, hxUp, hUp_good, hXp_eq⟩ :=
    exists_globalSmooth_chartBasisVec_ext_alpha (I := I) α p hx
  obtain ⟨Xq, Uq, hXq_sm, hUq_open, hxUq, hUq_good, hXq_eq⟩ :=
    exists_globalSmooth_chartBasisVec_ext_alpha (I := I) α q hx
  obtain ⟨Xr, Ur, hXr_sm, hUr_open, hxUr, hUr_good, hXr_eq⟩ :=
    exists_globalSmooth_chartBasisVec_ext_alpha (I := I) α r hx
  obtain ⟨Xs, Us, hXs_sm, hUs_open, hxUs, hUs_good, hXs_eq⟩ :=
    exists_globalSmooth_chartBasisVec_ext_alpha (I := I) α s hx
  set U : Set M := Up ∩ Uq ∩ Ur ∩ Us with hU_def
  have hU_open : IsOpen U := (((hUp_open.inter hUq_open).inter hUr_open).inter hUs_open)
  have hxU : x ∈ U := ⟨⟨⟨hxUp, hxUq⟩, hxUr⟩, hxUs⟩
  have hU_good : U ⊆ chartLeviCivitaGoodSet (I := I) α :=
    fun y hy => hUp_good hy.1.1.1
  have hXp_eqU : ∀ y ∈ U, Xp y = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p y :=
    fun y hy => hXp_eq y hy.1.1.1
  have hXq_eqU : ∀ y ∈ U, Xq y = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q y :=
    fun y hy => hXq_eq y hy.1.1.2
  have hXr_eqU : ∀ y ∈ U, Xr y = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α r y :=
    fun y hy => hXr_eq y hy.1.2
  have hXs_eqU : ∀ y ∈ U, Xs y = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α s y :=
    fun y hy => hXs_eq y hy.2
  set Pp : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ContMDiffSection.mk Xp hXp_sm with hPp_def
  set Pq : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ContMDiffSection.mk Xq hXq_sm with hPq_def
  set Pr : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ContMDiffSection.mk Xr hXr_sm with hPr_def
  have hPp_x : (Pp : Π b : M, TangentSpace I b) x = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x :=
    hXp_eqU x hxU
  have hPq_x : (Pq : Π b : M, TangentSpace I b) x = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q x :=
    hXq_eqU x hxU
  have hPr_x : (Pr : Π b : M, TangentSpace I b) x = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α r x :=
    hXr_eqU x hxU
  rw [nablaBaseSlotCurv_eq_of_leftMidRight (I := I) g Sp Pp Sq Pq Sr Pr x
      (hSp.trans hPp_x.symm) (hSq.trans hPq_x.symm) (hSr.trans hPr_x.symm)
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α s x)]
  rw [nablaBaseSlotCurv_eq_nablaCurvSec]
  have hacted :
      nablaCurvSec (LeviCivita (I := I) g) (fun b => Pp b) (fun b => Pq b) (fun b => Pr b)
          (fun b => smoothExtensionTangent (I := I) x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α s x) b) x =
        nablaCurvSec (LeviCivita (I := I) g) (fun b => Pp b) (fun b => Pq b) (fun b => Pr b)
          (fun b => Xs b) x := by
    set Es : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ContMDiffSection.mk (smoothExtensionTangent (I := I) x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α s x))
        (smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α s x))
      with hEs_def
    set Ps : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ContMDiffSection.mk Xs hXs_sm with hPs_def
    have hval : (Es : Π b : M, TangentSpace I b) x = (Ps : Π b : M, TangentSpace I b) x := by
      rw [hEs_def, hPs_def]
      change smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α s x) x = Xs x
      rw [smoothExtensionTangent_eq, hXs_eqU x hxU]
    exact nablaCurvSec_eq_of_acted_eq (g := g) Pp Pq Pr Es Ps x hval
  rw [hacted]
  exact nablaCurvSec_chartBasisVec_alpha_frame_expand (I := I) g α p q r s hx
    hXp_sm hXq_sm hXr_sm hXs_sm hU_open hxU hU_good hXp_eqU hXq_eqU hXr_eqU hXs_eqU

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma nablaBaseSlotCurv_zero_left
    (g : SmoothRiemannianMetric I M)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (u : TangentSpace I x) :
    nablaBaseSlotCurv (I := I) g 0 Y Z x u = 0 := by
  have h := nablaBaseSlotCurv_add_left (I := I) g 0 0 Y Z x u
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma nablaBaseSlotCurv_zero_Z
    (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (u : TangentSpace I x) :
    nablaBaseSlotCurv (I := I) g X Y 0 x u = 0 := by
  classical
  have hext : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b => smoothExtensionTangent (I := I) x u b)) :=
    smoothExtensionTangent_contMDiff (I := I) x u
  have hswap : ∀ W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      nablaBaseSlotCurv (I := I) g X Y W x u = - nablaBaseSlotCurv (I := I) g X W Y x u := by
    intro W
    rw [nablaBaseSlotCurv_eq_nablaCurvSec, nablaBaseSlotCurv_eq_nablaCurvSec]
    exact nablaCurvSec_swap23 (g := g) Y.contMDiff W.contMDiff hext
  rw [hswap 0]
  have h := nablaBaseSlotCurv_add_right (I := I) g X 0 0 Y x u
  rw [add_zero] at h
  rw [add_eq_left.mp h.symm, neg_zero]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma nablaBaseSlotCurv_finsetSum_left
    (g : SmoothRiemannianMetric I M) {ι : Type*} (t : Finset ι)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (u : TangentSpace I x) :
    nablaBaseSlotCurv (I := I) g (∑ i ∈ t, X i) Y Z x u =
      ∑ i ∈ t, nablaBaseSlotCurv (I := I) g (X i) Y Z x u := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [nablaBaseSlotCurv_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, nablaBaseSlotCurv_add_left, ih, Finset.sum_insert ha]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma nablaBaseSlotCurv_finsetSum_right
    (g : SmoothRiemannianMetric I M) {ι : Type*} (t : Finset ι)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (u : TangentSpace I x) :
    nablaBaseSlotCurv (I := I) g X (∑ i ∈ t, Y i) Z x u =
      ∑ i ∈ t, nablaBaseSlotCurv (I := I) g X (Y i) Z x u := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h := nablaBaseSlotCurv_add_right (I := I) g X 0 0 Z x u
      rw [add_zero] at h
      exact add_eq_left.mp h.symm
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, nablaBaseSlotCurv_add_right, ih, Finset.sum_insert ha]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma nablaBaseSlotCurv_smul_Z
    (g : SmoothRiemannianMetric I M) (c : ℝ)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (u : TangentSpace I x) :
    nablaBaseSlotCurv (I := I) g X Y (c • Z) x u =
      c • nablaBaseSlotCurv (I := I) g X Y Z x u := by
  classical
  have hext : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b => smoothExtensionTangent (I := I) x u b)) :=
    smoothExtensionTangent_contMDiff (I := I) x u
  have hswap : ∀ W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      nablaBaseSlotCurv (I := I) g X Y W x u = - nablaBaseSlotCurv (I := I) g X W Y x u := by
    intro W
    rw [nablaBaseSlotCurv_eq_nablaCurvSec, nablaBaseSlotCurv_eq_nablaCurvSec]
    exact nablaCurvSec_swap23 (g := g) Y.contMDiff W.contMDiff hext
  rw [hswap (c • Z), nablaBaseSlotCurv_smul_right, hswap Z, smul_neg]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma nablaBaseSlotCurv_finsetSum_Z
    (g : SmoothRiemannianMetric I M) {ι : Type*} (t : Finset ι)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Z : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (u : TangentSpace I x) :
    nablaBaseSlotCurv (I := I) g X Y (∑ i ∈ t, Z i) x u =
      ∑ i ∈ t, nablaBaseSlotCurv (I := I) g X Y (Z i) x u := by
  classical
  have hext : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b => smoothExtensionTangent (I := I) x u b)) :=
    smoothExtensionTangent_contMDiff (I := I) x u
  have hswap : ∀ W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      nablaBaseSlotCurv (I := I) g X Y W x u = - nablaBaseSlotCurv (I := I) g X W Y x u := by
    intro W
    rw [nablaBaseSlotCurv_eq_nablaCurvSec, nablaBaseSlotCurv_eq_nablaCurvSec]
    exact nablaCurvSec_swap23 (g := g) Y.contMDiff W.contMDiff hext
  rw [hswap (∑ i ∈ t, Z i)]
  have hY : nablaBaseSlotCurv (I := I) g X (∑ i ∈ t, Z i) Y x u =
      ∑ i ∈ t, nablaBaseSlotCurv (I := I) g X (Z i) Y x u := by
    classical
    induction t using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        have h := nablaBaseSlotCurv_add_right (I := I) g X 0 0 Y x u
        rw [add_zero] at h
        exact add_eq_left.mp h.symm
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, nablaBaseSlotCurv_add_right, ih, Finset.sum_insert ha]
  rw [hY, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← hswap (Z i)]

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma nablaBaseSlotCurv_finsetSum_smul_acted
    (g : SmoothRiemannianMetric I M) {ι : Type*} (t : Finset ι)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (d : ι → ℝ) (v : ι → TangentSpace I x) :
    nablaBaseSlotCurv (I := I) g X Y Z x (∑ i ∈ t, d i • v i) =
      ∑ i ∈ t, d i • nablaBaseSlotCurv (I := I) g X Y Z x (v i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h := nablaBaseSlotCurv_add_acted (I := I) g X Y Z x 0 0
      rw [add_zero] at h
      exact add_eq_left.mp h.symm
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, nablaBaseSlotCurv_add_acted,
        nablaBaseSlotCurv_smul_acted, ih, Finset.sum_insert ha]

private def chartFrameExtSection
    (α : M) (p : Fin (Module.finrank ℝ E)) (x : M) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ContMDiffSection.mk (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x))
    (smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma chartFrameExtSection_value
    (α : M) (p : Fin (Module.finrank ℝ E)) (x : M) :
    (chartFrameExtSection (I := I) α p x : Π b : M, TangentSpace I b) x =
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x := by
  change smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x) x = _
  rw [smoothExtensionTangent_eq]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma nablaBaseSlotCurv_chartCoord_expand
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (Sp Sq Sr : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (w : TangentSpace I x) :
    nablaBaseSlotCurv (I := I) g Sp Sq Sr x w =
      ∑ l : Fin (Module.finrank ℝ E),
        (∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
          ∑ r : Fin (Module.finrank ℝ E), ∑ s : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).repr (Sp x) p *
              (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).repr (Sq x) q *
              (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).repr (Sr x) r *
              (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).repr w s *
              nablaChartRiemannCoeff (I := I) g α p q r s l (extChartAt I α x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x := by
  classical
  set n := Module.finrank ℝ E with hn_def
  set a : Fin n → ℝ := fun p => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).repr (Sp x) p with ha_def
  set b : Fin n → ℝ := fun q => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).repr (Sq x) q with hb_def
  set c : Fin n → ℝ := fun r => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).repr (Sr x) r with hc_def
  set ev : Fin n → ℝ := fun s => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).repr w s with hev_def
  set P : Fin n → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    fun p => chartFrameExtSection (I := I) α p x with hP_def
  have hSp_decomp : (Sp : Π z : M, TangentSpace I z) x =
      (∑ p : Fin n, a p • P p : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x := by
    rw [ContMDiffSection.finset_sum_apply]
    have hrep := (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).sum_repr (Sp x)
    rw [← hrep]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, ha_def, chartFrameExtSection_value,
      DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
  have hSq_decomp : (Sq : Π z : M, TangentSpace I z) x =
      (∑ q : Fin n, b q • P q : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x := by
    rw [ContMDiffSection.finset_sum_apply]
    have hrep := (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).sum_repr (Sq x)
    rw [← hrep]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, hb_def, chartFrameExtSection_value,
      DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
  have hSr_decomp : (Sr : Π z : M, TangentSpace I z) x =
      (∑ r : Fin n, c r • P r : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x := by
    rw [ContMDiffSection.finset_sum_apply]
    have hrep := (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).sum_repr (Sr x)
    rw [← hrep]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, hc_def, chartFrameExtSection_value,
      DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
  have hw_decomp : w = ∑ s : Fin n, ev s • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α s x := by
    have hrep := (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).sum_repr w
    rw [← hrep]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [hev_def, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
  rw [nablaBaseSlotCurv_eq_of_leftMidRight (I := I) g Sp (∑ p : Fin n, a p • P p)
      Sq (∑ q : Fin n, b q • P q) Sr (∑ r : Fin n, c r • P r) x hSp_decomp hSq_decomp hSr_decomp w]
  conv_lhs => rw [hw_decomp]
  rw [nablaBaseSlotCurv_finsetSum_smul_acted]
  have hper_s : ∀ s : Fin n,
      nablaBaseSlotCurv (I := I) g (∑ p : Fin n, a p • P p) (∑ q : Fin n, b q • P q)
          (∑ r : Fin n, c r • P r) x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α s x) =
        ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
          (a p * b q * c r) •
            nablaBaseSlotCurv (I := I) g (P p) (P q) (P r) x
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α s x) := by
    intro s
    rw [nablaBaseSlotCurv_finsetSum_left]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [nablaBaseSlotCurv_smul_left, nablaBaseSlotCurv_finsetSum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [nablaBaseSlotCurv_smul_right, nablaBaseSlotCurv_finsetSum_Z, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [nablaBaseSlotCurv_smul_Z, smul_smul, smul_smul]
  rw [Finset.sum_congr rfl (fun s _ => by rw [hper_s s])]
  have hPval : ∀ (p q r s : Fin n),
      nablaBaseSlotCurv (I := I) g (P p) (P q) (P r) x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α s x) =
        ∑ l : Fin n,
          nablaChartRiemannCoeff (I := I) g α p q r s l (extChartAt I α x) •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x := by
    intro p q r s
    exact nablaBaseSlotCurv_chartBasisVec_alpha_value (I := I) g α p q r s hx (P p) (P q) (P r)
      (chartFrameExtSection_value (I := I) α p x) (chartFrameExtSection_value (I := I) α q x)
      (chartFrameExtSection_value (I := I) α r x)
  have hLHS : (∑ s : Fin n, ev s •
        ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
          (a p * b q * c r) •
            nablaBaseSlotCurv (I := I) g (P p) (P q) (P r) x
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α s x)) =
      ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ l : Fin n,
        (a p * b q * c r * ev s *
          nablaChartRiemannCoeff (I := I) g α p q r s l (extChartAt I α x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x := by
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hPval p q r s, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [smul_smul]
    congr 2
    ring
  rw [hLHS]
  rw [show (∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ l : Fin n,
        (a p * b q * c r * ev s *
          nablaChartRiemannCoeff (I := I) g α p q r s l (extChartAt I α x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x) =
      ∑ l : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (a p * b q * c r * ev s *
          nablaChartRiemannCoeff (I := I) g α p q r s l (extChartAt I α x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x from by
    set F : Fin n → Fin n → Fin n → Fin n → Fin n → TangentSpace I x :=
      fun s p q r l =>
        (a p * b q * c r * ev s *
          nablaChartRiemannCoeff (I := I) g α p q r s l (extChartAt I α x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x with hF_def
    have e1 : (∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ l : Fin n, F s p q r l) =
        ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ l : Fin n, ∑ r : Fin n, F s p q r l := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      refine Finset.sum_congr rfl (fun p _ => ?_)
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_comm]
    have e2 : (∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ l : Fin n, ∑ r : Fin n, F s p q r l) =
        ∑ s : Fin n, ∑ p : Fin n, ∑ l : Fin n, ∑ q : Fin n, ∑ r : Fin n, F s p q r l := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_comm]
    have e3 : (∑ s : Fin n, ∑ p : Fin n, ∑ l : Fin n, ∑ q : Fin n, ∑ r : Fin n, F s p q r l) =
        ∑ s : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, F s p q r l := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.sum_comm]
    have e4 : (∑ s : Fin n, ∑ l : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, F s p q r l) =
        ∑ l : Fin n, ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, F s p q r l := by
      rw [Finset.sum_comm]
    rw [e1, e2, e3, e4]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_comm]]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_smul]

private def nablaChartRiemannEuclid (g : SmoothRiemannianMetric I M) (α : M)
    (p q r s l : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y => nablaChartRiemannCoeff (I := I) g α p q r s l (toEuclidean.symm y)

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma nablaChartRiemannEuclid_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (p q r s l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (nablaChartRiemannEuclid (I := I) g α p q r s l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hE : ContDiffOn ℝ ∞ (nablaChartRiemannCoeff (I := I) g α p q r s l)
      ((extChartAt I α).target) := by
    have htarget_open : IsOpen ((extChartAt I α).target : Set E) :=
      isOpen_extChartAt_target (I := I) α
    rw [show ((extChartAt I α).target : Set E) =
        interior ((extChartAt I α).target : Set E) from htarget_open.interior_eq.symm]
    exact nablaChartRiemannCoeff_contDiffOn_interior (I := I) g α p q r s l
  have hcomp : ContDiffOn ℝ ∞
      (nablaChartRiemannCoeff (I := I) g α p q r s l ∘
        (toEuclidean.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E))
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine hE.comp ?_ ?_
    · exact (toEuclidean (E := E)).symm.contDiff.contDiffOn
    · intro y hy
      exact DifferentialGeometry.Analysis.Laplacian.MetricExtension.toEuclidean_symm_mem_target
        (I := I) (M := M) hy
  exact hcomp

omit [BoundarylessManifold I M] in
private lemma exists_nablaChartRiemannData_uniform_bound_pouTsupport
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ (p q r s l : Fin (Module.finrank ℝ E)),
          |nablaChartRiemannCoeff (I := I) g α p q r s l ((extChartAt I α) b)| ≤ C := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  set K_set : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    (fun b : M => (toEuclidean (E := E)) ((extChartAt I α) b)) ''
      tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
    with hK_set_def
  have hK_compact : IsCompact K_set :=
    pouTsupport_image_isCompact (I := I) (M := M) α
  have hK_sub : K_set ⊆ chartTargetEuclid (I := I) (M := M) α :=
    pouTsupport_image_subset_chartTargetEuclid (I := I) (M := M) α
  have h_each : ∀ idx : ((Fin n × Fin n) × (Fin n × Fin n)) × Fin n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ K_set,
        |nablaChartRiemannEuclid (I := I) g α idx.1.1.1 idx.1.1.2 idx.1.2.1 idx.1.2.2 idx.2 y| ≤
           C := by
    intro idx
    exact exists_sup_bound_of_contDiffOn_on_compact_subset hK_compact hK_sub
      (nablaChartRiemannEuclid_contDiffOn (I := I) (M := M) g α
        idx.1.1.1 idx.1.1.2 idx.1.2.1 idx.1.2.2 idx.2)
  choose C_fn hC_fn_nn hC_fn_bd using h_each
  set C : ℝ :=
    (Finset.univ : Finset (((Fin n × Fin n) × (Fin n × Fin n)) × Fin n)).sup'
      Finset.univ_nonempty C_fn with hC_def
  have hC_nn : 0 ≤ C := by
    rcases Finset.univ_nonempty
      (α := ((Fin n × Fin n) × (Fin n × Fin n)) × Fin n) with ⟨idx₀, _⟩
    exact (hC_fn_nn idx₀).trans
      (Finset.le_sup'_of_le C_fn (Finset.mem_univ idx₀) (le_refl _))
  refine ⟨C, hC_nn, ?_⟩
  intro b hb_tsupp p q r s l
  set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean (E := E)) ((extChartAt I α) b) with hy_def
  have hy_K : y ∈ K_set := ⟨b, hb_tsupp, rfl⟩
  have hval : nablaChartRiemannEuclid (I := I) g α p q r s l y =
      nablaChartRiemannCoeff (I := I) g α p q r s l ((extChartAt I α) b) := by
    rw [nablaChartRiemannEuclid, hy_def]
    congr 1
    exact toEuclidean.symm_apply_apply ((extChartAt I α) b)
  have hbd_idx := hC_fn_bd (((p, q), (r, s)), l) y hy_K
  have hidx_le : C_fn (((p, q), (r, s)), l) ≤ C :=
    Finset.le_sup'_of_le C_fn (Finset.mem_univ (((p, q), (r, s)), l)) (le_refl _)
  calc |nablaChartRiemannCoeff (I := I) g α p q r s l ((extChartAt I α) b)|
      = |nablaChartRiemannEuclid (I := I) g α p q r s l y| := by rw [hval]
    _ ≤ C_fn (((p, q), (r, s)), l) := hbd_idx
    _ ≤ C := hidx_le


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
private lemma pouTsupport_subset_goodSet (α : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
      chartLeviCivitaGoodSet (I := I) α := by
  intro b hb
  have heq : chartLeviCivitaGoodSet (I := I) α = (chartAt H α).source := by
    rw [DifferentialGeometry.Geometry.Connection.chartLeviCivitaGoodSet_eq_extChartAt_source
          (I := I) α]
    exact extChartAt_source_eq_chartAt_source (I := I) α
  rw [heq]
  exact chartAtlasPOU_isSubordinate I M α hb


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma gInner_self_eq_chartGram_quadForm
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) (v : TangentSpace I x) :
    g.inner x v v =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j *
            (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx).repr v i *
            (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx).repr v j := by
  classical
  set c : Fin (Module.finrank ℝ E) → ℝ :=
    fun i => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx).repr v i with hc_def
  have hv : v = ∑ i, c i • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x := by
    have h := (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx).sum_repr v
    rw [← h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc_def, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) α hx i]
  have hdot := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_dotProduct_mulVec (I := I) g α x c
  have hgi : g.inner x (∑ i, c i • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
        (∑ j, c j • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
      = ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j * c i * c j := by
    rw [← hdot]
    simp only [dotProduct, Matrix.mulVec, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  calc g.inner x v v
      = g.inner x (∑ i, c i • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
          (∑ j, c j • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) := by rw [← hv]
    _ = _ := hgi

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma chartCoord_sq_sum_le
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    {cg : ℝ} (hcg : 0 < cg)
    (hcgbound : ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      cg * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j * ξ i * ξ j)
    (v : TangentSpace I x) :
    (∑ p : Fin (Module.finrank ℝ E), (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx).repr v p ^ 2) ≤
      cg⁻¹ * g.inner x v v := by
  set ξ : Fin (Module.finrank ℝ E) → ℝ := fun p => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx).repr v p
    with hξ_def
  have hlow : cg * (∑ p, ξ p ^ 2) ≤ g.inner x v v := by
    rw [gInner_self_eq_chartGram_quadForm (I := I) g α hx v]; exact hcgbound ξ
  rw [inv_mul_eq_div, le_div_iff₀' hcg]; exact hlow


private lemma sum4_prod_factor {ι : Type*} [Fintype ι] (F G H K : ι → ℝ) :
    (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι, F p * G q * H r * K s) =
      (∑ p : ι, F p) * (∑ q : ι, G q) * (∑ r : ι, H r) * (∑ s : ι, K s) := by
  classical
  have hs : (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι, F p * G q * H r * K s) =
      ∑ p : ι, ∑ q : ι, ∑ r : ι, (F p * G q * H r) * (∑ s : ι, K s) :=
    Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ =>
      Finset.sum_congr rfl (fun r _ => by rw [Finset.mul_sum])))
  rw [hs]
  have hr : (∑ p : ι, ∑ q : ι, ∑ r : ι, (F p * G q * H r) * (∑ s : ι, K s)) =
      ∑ p : ι, ∑ q : ι, (F p * G q) * (∑ r : ι, H r) * (∑ s : ι, K s) :=
    Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by
      rw [← Finset.sum_mul, ← Finset.mul_sum]))
  rw [hr]
  have hq : (∑ p : ι, ∑ q : ι, (F p * G q) * (∑ r : ι, H r) * (∑ s : ι, K s)) =
      ∑ p : ι, F p * (∑ q : ι, G q) * (∑ r : ι, H r) * (∑ s : ι, K s) :=
    Finset.sum_congr rfl (fun p _ => by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum])
  rw [hq, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma W_chartFrame_expand
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (B : Fin (Module.finrank ℝ E) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Ba : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (u : TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E), nablaBaseSlotCurv (I := I) g (B i) (B i) Ba x u) =
      ∑ l : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
          ∑ r : Fin (Module.finrank ℝ E), ∑ s : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).repr (B i x) p *
              (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).repr (B i x) q *
              (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).repr (Ba x) r *
              (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hxbase).repr u s *
              nablaChartRiemannCoeff (I := I) g α p q r s l (extChartAt I α x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x := by
  classical
  rw [Finset.sum_congr rfl (fun i _ => nablaBaseSlotCurv_chartCoord_expand (I := I) g α hx hxbase
    (B i) (B i) Ba u)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_smul]


private lemma diffCurv_arith_core
    {CR Sa Su T N G U : ℝ}
    (_hCR : 0 ≤ CR) (_hSa : 0 ≤ Sa) (_hSu : 0 ≤ Su) (hT : 0 ≤ T)
    (hN : 0 ≤ N) (hG : 0 ≤ G) (hU : 0 ≤ U)
    (hSa_sq : Sa ^ 2 ≤ N * G) (hSu_sq : Su ^ 2 ≤ N * G * U) (hT_le : T ≤ N ^ 2 * G) :
    (CR * Sa * Su * T) ^ 2 ≤ CR ^ 2 * (N ^ 6 * G ^ 4) * U := by
  have hT_sq : T ^ 2 ≤ (N ^ 2 * G) ^ 2 := pow_le_pow_left₀ hT hT_le 2
  have hNG_nn : 0 ≤ N ^ 2 * G := by positivity
  calc (CR * Sa * Su * T) ^ 2 = CR ^ 2 * (Sa ^ 2 * (Su ^ 2 * T ^ 2)) := by ring
    _ ≤ CR ^ 2 * ((N * G) * ((N * G * U) * (N ^ 2 * G) ^ 2)) := by
        gcongr
    _ = CR ^ 2 * (N ^ 6 * G ^ 4) * U := by ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma nablaBaseSlotCurv_frameSum_normSq_le_chartConstants_mul_normSq_u
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hx_good : x ∈ chartLeviCivitaGoodSet (I := I) α)
    {CR CG cg : ℝ} (hCR : 0 ≤ CR) (hCG : 0 ≤ CG) (hcg : 0 < cg)
    (hCRbound : ∀ p q r s l : Fin (Module.finrank ℝ E),
      |nablaChartRiemannCoeff (I := I) g α p q r s l (extChartAt I α x)| ≤ CR)
    (hCGbound : ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j * ξ i * ξ j ≤
        CG * ∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2)
    (hcgbound : ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      cg * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j * ξ i * ξ j)
    (B : Fin (Module.finrank ℝ E) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Ba : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hBon : ∀ i : Fin (Module.finrank ℝ E), g.inner x (B i x) (B i x) = 1)
    (hBaon : g.inner x (Ba x) (Ba x) = 1)
    (u : TangentSpace I x) :
    g.inner x
        (∑ i : Fin (Module.finrank ℝ E), nablaBaseSlotCurv (I := I) g (B i) (B i) Ba x u)
        (∑ i : Fin (Module.finrank ℝ E), nablaBaseSlotCurv (I := I) g (B i) (B i) Ba x u) ≤
      CG * CR ^ 2 * (Module.finrank ℝ E : ℝ) ^ 7 * cg⁻¹ ^ 4 * g.inner x u u := by
  classical
  set bi : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun i p
    => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr (B i x) p
    with hbi_def
  set ca : Fin (Module.finrank ℝ E) → ℝ := fun r => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr
                                                      (Ba x) r with hca_def
  set du : Fin (Module.finrank ℝ E) → ℝ := fun s => (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr u s
                                                      with hdu_def
  set R : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin
    (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun p q r s l => nablaChartRiemannCoeff (I := I) g α p q r s l (extChartAt I α x) with hR_def
  set coeff : Fin (Module.finrank ℝ E) → ℝ := fun l =>
    ∑ i : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
      ∑ r : Fin (Module.finrank ℝ E), ∑ s : Fin (Module.finrank ℝ E),
      bi i p * bi i q * ca r * du s * R p q r s l with hcoeff_def
  have hWexp :
      (∑ i : Fin (Module.finrank ℝ E), nablaBaseSlotCurv (I := I) g (B i) (B i) Ba x u) =
        ∑ l : Fin (Module.finrank ℝ E), coeff l • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x := by
    rw [W_chartFrame_expand (I := I) g α hx_good hx_base B Ba u]
  have hgnorm_le :
      g.inner x (∑ i : Fin (Module.finrank ℝ E), nablaBaseSlotCurv (I := I) g (B i) (B i) Ba x u)
          (∑ i : Fin (Module.finrank ℝ E), nablaBaseSlotCurv (I := I) g (B i) (B i) Ba x u) ≤
        CG * ∑ l : Fin (Module.finrank ℝ E), coeff l ^ 2 := by
    rw [hWexp]
    have hdot := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_dotProduct_mulVec (I := I) g α x coeff
    have heq : g.inner x (∑ l : Fin (Module.finrank ℝ E), coeff l • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l
      x)
          (∑ l' : Fin (Module.finrank ℝ E), coeff l' • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l' x) =
        ∑ l : Fin (Module.finrank ℝ E), ∑ l' : Fin (Module.finrank ℝ E), DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g
          α x l l' * coeff l * coeff l' := by
      rw [← hdot]
      simp only [dotProduct, Matrix.mulVec, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, Pi.star_apply, star_trivial]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l' _ => ?_)
      ring
    rw [heq]
    exact hCGbound coeff
  set Sbi : Fin (Module.finrank ℝ E) → ℝ := fun i => ∑ p : Fin (Module.finrank ℝ E), |bi i p| with
                                                       hSbi_def
  set Sa : ℝ := ∑ r : Fin (Module.finrank ℝ E), |ca r| with hSa_def
  set Su : ℝ := ∑ s : Fin (Module.finrank ℝ E), |du s| with hSu_def
  have hSbi_nn : ∀ i, 0 ≤ Sbi i := fun i => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hSa_nn : 0 ≤ Sa := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hSu_nn : 0 ≤ Su := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hcoeff_abs : ∀ l, |coeff l| ≤ ∑ i : Fin (Module.finrank ℝ E), CR *
    (Sbi i * Sbi i * Sa * Su) := by
    intro l
    rw [hcoeff_def]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
    have hinner : |∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin
      (Module.finrank ℝ E), ∑ s : Fin (Module.finrank ℝ E),
          bi i p * bi i q * ca r * du s * R p q r s l| ≤
        ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin
          (Module.finrank ℝ E), ∑ s : Fin (Module.finrank ℝ E),
          |bi i p| * |bi i q| * |ca r| * |du s| * CR := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun p _ => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun q _ => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun r _ => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun s _ => ?_))
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hCRbound p q r s l) (by positivity)
    refine le_trans hinner ?_
    have hfac : (∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin
      (Module.finrank ℝ E), ∑ s : Fin (Module.finrank ℝ E),
          |bi i p| * |bi i q| * |ca r| * |du s| * CR) =
        (Sbi i) * (Sbi i) * Sa * Su * CR := by
      rw [hSbi_def, hSa_def, hSu_def]
      rw [show (∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin
        (Module.finrank ℝ E), ∑ s : Fin (Module.finrank ℝ E),
            |bi i p| * |bi i q| * |ca r| * |du s| * CR) =
          (∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin
            (Module.finrank ℝ E), ∑ s : Fin (Module.finrank ℝ E),
            |bi i p| * |bi i q| * |ca r| * |du s|) * CR from by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_mul]]
      rw [sum4_prod_factor (fun p => |bi i p|) (fun q => |bi i q|) (fun r => |ca r|)
        (fun s => |du s|)]
    rw [hfac]; exact le_of_eq (by ring)
  set T : ℝ := ∑ i : Fin (Module.finrank ℝ E), Sbi i * Sbi i with hT_def
  have hT_nn : 0 ≤ T := Finset.sum_nonneg (fun i _ => mul_nonneg (hSbi_nn i) (hSbi_nn i))
  have hcoeff_abs' : ∀ l, |coeff l| ≤ CR * Sa * Su * T := by
    intro l
    refine le_trans (hcoeff_abs l) ?_
    rw [hT_def, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl (fun i _ => by ring))
  have hcoeff_sq : ∀ l, coeff l ^ 2 ≤ (CR * Sa * Su * T) ^ 2 := by
    intro l
    calc coeff l ^ 2 = |coeff l| ^ 2 := (sq_abs _).symm
      _ ≤ (CR * Sa * Su * T) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hcoeff_abs' l) 2
  have hsum_coeff_sq : ∑ l : Fin (Module.finrank ℝ E), coeff l ^ 2 ≤ (Module.finrank ℝ E : ℝ) *
    (CR * Sa * Su * T) ^ 2 := by
    calc ∑ l : Fin (Module.finrank ℝ E), coeff l ^ 2 ≤ ∑ _l : Fin (Module.finrank ℝ E),
           (CR * Sa * Su * T) ^ 2 :=
          Finset.sum_le_sum (fun l _ => hcoeff_sq l)
      _ = (Module.finrank ℝ E : ℝ) * (CR * Sa * Su * T) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hCheb : ∀ (v : TangentSpace I x),
    (∑ p : Fin (Module.finrank ℝ E), |(DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr v p|) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr v p ^ 2 := by
    intro v
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
      (f := fun p => |(DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr v p|)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have heq : ∑ p : Fin (Module.finrank ℝ E), |(DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr v p| ^ 2
      =
        ∑ p : Fin (Module.finrank ℝ E), (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr v p ^ 2 :=
      Finset.sum_congr rfl (fun p _ => sq_abs _)
    rw [heq] at h
    exact h
  have hcg_inv_nn : (0 : ℝ) ≤ cg⁻¹ := le_of_lt (inv_pos.mpr hcg)
  have hn_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have hguu_nn : 0 ≤ g.inner x u u := metric_inner_self_nonneg (I := I) g x u
  have hSa_sq : Sa ^ 2 ≤ (Module.finrank ℝ E : ℝ) * cg⁻¹ := by
    have h1 : Sa ^ 2 ≤ (Module.finrank ℝ E : ℝ) * (cg⁻¹ * g.inner x (Ba x) (Ba x)) := by
      refine le_trans (hCheb (Ba x)) ?_
      gcongr
      exact chartCoord_sq_sum_le (I := I) g α hx_base hcg hcgbound (Ba x)
    rw [hBaon, mul_one] at h1; exact h1
  have hSu_sq : Su ^ 2 ≤ (Module.finrank ℝ E : ℝ) * cg⁻¹ * g.inner x u u := by
    have h1 : Su ^ 2 ≤ (Module.finrank ℝ E : ℝ) * (cg⁻¹ * g.inner x u u) := by
      refine le_trans (hCheb u) ?_
      gcongr
      exact chartCoord_sq_sum_le (I := I) g α hx_base hcg hcgbound u
    rw [← mul_assoc] at h1; exact h1
  have hSbi_sq : ∀ i, Sbi i ^ 2 ≤ (Module.finrank ℝ E : ℝ) * cg⁻¹ := by
    intro i
    have hcoord : (∑ p : Fin (Module.finrank ℝ E), (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx_base).repr
      (B i x) p ^ 2) ≤ cg⁻¹ := by
      refine le_trans (chartCoord_sq_sum_le (I := I) g α hx_base hcg hcgbound (B i x)) ?_
      rw [hBon i, mul_one]
    refine le_trans (hCheb (B i x)) ?_
    gcongr
  have hT_le : T ≤ (Module.finrank ℝ E : ℝ) ^ 2 * cg⁻¹ := by
    have hstep : T ≤ ∑ _i : Fin (Module.finrank ℝ E), (Module.finrank ℝ E : ℝ) * cg⁻¹ := by
      rw [hT_def]
      exact Finset.sum_le_sum (fun i _ => by rw [← sq]; exact hSbi_sq i)
    refine le_trans hstep ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((Module.finrank ℝ E : ℝ) ^ 2 * cg⁻¹) = (Module.finrank ℝ E : ℝ) *
      ((Module.finrank ℝ E : ℝ) * cg⁻¹) from by ring]
  have hSaTU_sq : (CR * Sa * Su * T) ^ 2 ≤
      CR ^ 2 * ((Module.finrank ℝ E : ℝ) ^ 6 * cg⁻¹ ^ 4) * g.inner x u u :=
    diffCurv_arith_core hCR hSa_nn hSu_nn hT_nn hn_nn hcg_inv_nn hguu_nn hSa_sq hSu_sq hT_le
  have hcoeffsum_le : ∑ l : Fin (Module.finrank ℝ E), coeff l ^ 2 ≤
      CR ^ 2 * (Module.finrank ℝ E : ℝ) ^ 7 * cg⁻¹ ^ 4 * g.inner x u u := by
    calc ∑ l : Fin (Module.finrank ℝ E), coeff l ^ 2 ≤ (Module.finrank ℝ E : ℝ) * (CR * Sa * Su * T)
           ^ 2 := hsum_coeff_sq
      _ ≤ (Module.finrank ℝ E : ℝ) *
        (CR ^ 2 * ((Module.finrank ℝ E : ℝ) ^ 6 * cg⁻¹ ^ 4) * g.inner x u u) := by gcongr
      _ = CR ^ 2 * (Module.finrank ℝ E : ℝ) ^ 7 * cg⁻¹ ^ 4 * g.inner x u u := by ring
  calc g.inner x
        (∑ i : Fin (Module.finrank ℝ E), nablaBaseSlotCurv (I := I) g (B i) (B i) Ba x u)
        (∑ i : Fin (Module.finrank ℝ E), nablaBaseSlotCurv (I := I) g (B i) (B i) Ba x u)
      ≤ CG * ∑ l : Fin (Module.finrank ℝ E), coeff l ^ 2 := hgnorm_le
    _ ≤ CG * (CR ^ 2 * (Module.finrank ℝ E : ℝ) ^ 7 * cg⁻¹ ^ 4 * g.inner x u u) :=
          mul_le_mul_of_nonneg_left hcoeffsum_le hCG
    _ = CG * CR ^ 2 * (Module.finrank ℝ E : ℝ) ^ 7 * cg⁻¹ ^ 4 * g.inner x u u := by ring

theorem exists_continuous_nablaCurvSec_frameSum_gNorm_envelope
    (g : SmoothRiemannianMetric I M) :
    ∃ Kw : M → ℝ, Continuous Kw ∧ (∀ x : M, 0 ≤ Kw x) ∧
      ∀ (x : M) (a : Fin (Module.finrank ℝ E)) (u : TangentSpace I x),
        g.inner x
            (nablaBaseSlotCurvFrameSumCLM (I := I) g
              (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
                (smoothOrthoFrame_smooth (I := I) g x i))
              (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
                (smoothOrthoFrame_smooth (I := I) g x a)) x u)
            (nablaBaseSlotCurvFrameSumCLM (I := I) g
              (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
                (smoothOrthoFrame_smooth (I := I) g x i))
              (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
                (smoothOrthoFrame_smooth (I := I) g x a)) x u) ≤
          Kw x * g.inner x u u := by
  classical
  have hCR_ex : ∀ α : M, ∃ C : ℝ, 0 ≤ C ∧
      ∀ b ∈ tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x),
        ∀ p q r s l : Fin (Module.finrank ℝ E),
          |nablaChartRiemannCoeff (I := I) g α p q r s l (extChartAt I α b)| ≤ C := by
    intro α
    obtain ⟨C, hC0, hCbound⟩ :=
      exists_nablaChartRiemannData_uniform_bound_pouTsupport (I := I) g α
    exact ⟨C, hC0, fun b hb p q r s l => hCbound hb p q r s l⟩
  have hCG_ex : ∀ α : M, ∃ C : ℝ, 0 ≤ C ∧
      ∀ b ∈ tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x),
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          ∑ i, ∑ j, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j * ξ i * ξ j ≤ C * ∑ i, ξ i ^ 2 := by
    intro α
    obtain ⟨C, hC0, hCbound⟩ :=
      exists_chartGramMatrix_quadForm_upper_bound_on_pouTsupport (I := I) g α
    refine ⟨C, hC0, fun b hb ξ => ?_⟩
    refine le_trans (le_of_eq ?_) (hCbound hb ξ)
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
  choose CR hCR0 hCRbound using hCR_ex
  choose CG hCG0 hCGbound using hCG_ex
  choose cg hcg0 hcgbound using fun α =>
    exists_chartGramMatrix_quadForm_lower_bound_on_pouTsupport (I := I) g α
  set Kα : M → ℝ := fun α =>
    CG α * CR α ^ 2 * (Module.finrank ℝ E : ℝ) ^ 7 * (cg α)⁻¹ ^ 4 with hKα_def
  have hKα_nonneg : ∀ α, 0 ≤ Kα α := by
    intro α
    rw [hKα_def]
    have hcgα : 0 < cg α := hcg0 α
    have hinv : 0 ≤ (cg α)⁻¹ ^ 4 := by positivity
    have hCRα : 0 ≤ CR α := hCR0 α
    have hCGα : 0 ≤ CG α := hCG0 α
    positivity
  refine ⟨fun _ => ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), Kα α, continuous_const,
    fun _ => Finset.sum_nonneg (fun α _ => hKα_nonneg α), ?_⟩
  intro x a u
  simp only [nablaBaseSlotCurvFrameSumCLM_apply]
  have hsum := DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one
    (I := I) (M := M) x
  have hex_pos : ∃ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ((chartAtlasPOU I M) α) x ≠ 0 := by
    by_contra hno
    have hzero : ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ((chartAtlasPOU I M) α) x = 0 :=
      Finset.sum_eq_zero (fun α hα => by
        by_contra hne; exact hno ⟨α, hα, hne⟩)
    rw [hzero] at hsum; exact one_ne_zero hsum.symm
  obtain ⟨α, hα_mem, hα_pos⟩ := hex_pos
  have hx_tsupport : x ∈ tsupport
      (fun y : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y) :=
    subset_tsupport _ hα_pos
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) α :=
    pouTsupport_subset_goodSet (I := I) α hx_tsupport
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx_good
  have hBon : ∀ i : Fin (Module.finrank ℝ E),
      g.inner x ((ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
          (smoothOrthoFrame_smooth (I := I) g x i)) x)
        ((ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
          (smoothOrthoFrame_smooth (I := I) g x i)) x) = 1 := by
    intro i
    have := smoothOrthoFrame_orthonormal_at_center (I := I) g x i i
    rw [ite_eq_left rfl] at this
    simpa using this
  have hBaon :
      g.inner x ((ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
          (smoothOrthoFrame_smooth (I := I) g x a)) x)
        ((ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
          (smoothOrthoFrame_smooth (I := I) g x a)) x) = 1 := by
    have := smoothOrthoFrame_orthonormal_at_center (I := I) g x a a
    rw [ite_eq_left rfl] at this
    simpa using this
  have hpt := nablaBaseSlotCurv_frameSum_normSq_le_chartConstants_mul_normSq_u (I := I) g α hx_base
    hx_good
    (CR := CR α) (CG := CG α) (cg := cg α) (hCR0 α) (hCG0 α) (hcg0 α)
    (fun p q r s l => hCRbound α x hx_tsupport p q r s l)
    (fun ξ => hCGbound α x hx_tsupport ξ)
    (fun ξ => hcgbound α x hx_tsupport ξ)
    (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
      (smoothOrthoFrame_smooth (I := I) g x i))
    (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
      (smoothOrthoFrame_smooth (I := I) g x a)) hBon hBaon u
  have hKα_le : Kα α ≤ ∑ β ∈ chartAtlasPOUFinset (I := I) (M := M), Kα β :=
    Finset.single_le_sum (fun β _ => hKα_nonneg β) hα_mem
  have hguu_nonneg : 0 ≤ g.inner x u u := metric_inner_self_nonneg (I := I) g x u
  calc g.inner x
        (∑ i : Fin (Module.finrank ℝ E), nablaBaseSlotCurv (I := I) g
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame_smooth (I := I) g x i))
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame_smooth (I := I) g x i))
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
            (smoothOrthoFrame_smooth (I := I) g x a)) x u)
        (∑ i : Fin (Module.finrank ℝ E), nablaBaseSlotCurv (I := I) g
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame_smooth (I := I) g x i))
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame_smooth (I := I) g x i))
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
            (smoothOrthoFrame_smooth (I := I) g x a)) x u)
      ≤ Kα α * g.inner x u u := by rw [hKα_def]; exact hpt
    _ ≤ (∑ β ∈ chartAtlasPOUFinset (I := I) (M := M), Kα β) * g.inner x u u := by
        gcongr

theorem exists_uniform_nablaCurvSec_LeviCivita_gNorm_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧
      ∀ (x : M) (a : Fin (Module.finrank ℝ E)) (u : TangentSpace I x),
        g.inner x
            (nablaBaseSlotCurvFrameSumCLM (I := I) g
              (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
                (smoothOrthoFrame_smooth (I := I) g x i))
              (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
                (smoothOrthoFrame_smooth (I := I) g x a)) x u)
            (nablaBaseSlotCurvFrameSumCLM (I := I) g
              (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
                (smoothOrthoFrame_smooth (I := I) g x i))
              (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
                (smoothOrthoFrame_smooth (I := I) g x a)) x u) ≤
          Kw * g.inner x u u := by
  classical
  obtain ⟨Kw, hKw_cont, hKw_nonneg, hKw_bound⟩ :=
    exists_continuous_nablaCurvSec_frameSum_gNorm_envelope (I := I) (M := M) g
  have hKpt := (isCompact_univ (X := M)).image hKw_cont
  obtain ⟨C₀, hC₀⟩ := hKpt.bddAbove
  refine ⟨max C₀ 0, le_max_right _ _, ?_⟩
  intro x a u
  have hKw_le : Kw x ≤ max C₀ 0 :=
    le_trans (hC₀ ⟨x, Set.mem_univ _, rfl⟩) (le_max_left _ _)
  have huu_nonneg : 0 ≤ g.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g x u
  calc
    g.inner x
        (nablaBaseSlotCurvFrameSumCLM (I := I) g
          (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame_smooth (I := I) g x i))
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
            (smoothOrthoFrame_smooth (I := I) g x a)) x u)
        (nablaBaseSlotCurvFrameSumCLM (I := I) g
          (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame_smooth (I := I) g x i))
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
            (smoothOrthoFrame_smooth (I := I) g x a)) x u)
        ≤ Kw x * g.inner x u u := hKw_bound x a u
    _ ≤ max C₀ 0 * g.inner x u u := mul_le_mul_of_nonneg_right hKw_le huu_nonneg

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Bounds/Uniform/DerivativeNorm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Derivatives/TensorIdentification.lean ======
section

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold Set CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor0SNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem nablaTensorCurvSec_tensor0SCov_eq_nablaTensor0SCurv
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : Π b : M, Tensor0SSpace s I b) (x : M) :
    nablaTensorCurvSec (I := I) g
        (tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
        (fun b => X b) (fun b => Y b) (fun b => Z b) A x =
      nablaTensor0SCurv (I := I) g s X Y Z A x :=
  rfl

omit [CompleteSpace E] in
theorem nablaTensorCurvSec_diag_frameSum_eq_nablaTensor0SCurv_diag_frameSum
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : Π b : M, Tensor0SSpace s I b) (x : M) :
    ∑ i : Fin (Module.finrank ℝ E),
        nablaTensorCurvSec (I := I) g
          (tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
          (fun b => Z b) A x =
      ∑ i : Fin (Module.finrank ℝ E),
        nablaTensor0SCurv (I := I) g s
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame_smooth (I := I) g x i))
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame_smooth (I := I) g x i)) Z A x :=
  Finset.sum_congr rfl fun i _ =>
    nablaTensorCurvSec_tensor0SCov_eq_nablaTensor0SCurv (I := I) g s
      (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
        (smoothOrthoFrame_smooth (I := I) g x i))
      (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
        (smoothOrthoFrame_smooth (I := I) g x i)) Z A x

end Curvature
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Derivatives/TensorIdentification.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/TensorInner/FiberNorm/SlotSubstitutionBound.lean ======
section


open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold Set FiberBundle NormedSpace Filter
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry
namespace TensorMetric

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma gFrame_adjoint_parseval_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (W : TangentSpace I x →L[ℝ] TangentSpace I x) (Kw : ℝ) (hKw : 0 ≤ Kw)
    (hW : ∀ u : TangentSpace I x, g.inner x (W u) (W u) ≤ Kw * g.inner x u u)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hpars : ∀ u : TangentSpace I x, ∑ i : Fin n, g.inner x (e i) u ^ 2 = g.inner x u u)
    (v : TangentSpace I x) :
    ∑ m : Fin n, g.inner x v (W (e m)) ^ 2 ≤ Kw * g.inner x v v := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hb : Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) := cd.toNormedAddCommGroupOfTopology hc hb
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hb
  have : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ _
  have hinner_eq : ∀ u w : TangentSpace I x, (inner ℝ u w : ℝ) = g.inner x u w := fun u w => rfl
  let W' := ContinuousLinearMap.adjoint W
  have hadj : ∀ u w : TangentSpace I x, g.inner x (W' w) u = g.inner x w (W u) := by
    intro u w
    rw [← hinner_eq (W' w) u, ← hinner_eq w (W u)]
    exact ContinuousLinearMap.adjoint_inner_left W u w
  have hsym : ∀ u w, g.inner x u w = g.inner x w u := by
    intro u w; rw [← hinner_eq u w, ← hinner_eq w u]; exact real_inner_comm w u
  have hParv : ∑ m : Fin n, g.inner x (W' v) (e m) ^ 2 = g.inner x (W' v) (W' v) := by
    have hp := hpars (W' v)
    rw [← hp]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hsym (W' v) (e m)]
  have heq : ∑ m : Fin n, g.inner x v (W (e m)) ^ 2 = g.inner x (W' v) (W' v) := by
    rw [← hParv]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← hadj (e m) v]
  rw [heq]
  have hnorm : ‖W'‖ = ‖W‖ := by simp [W']
  have hWvv : g.inner x (W' v) (W' v) = ‖W' v‖ ^ 2 := by
    rw [← hinner_eq (W' v) (W' v)]; exact real_inner_self_eq_norm_sq (W' v)
  have hvv : g.inner x v v = ‖v‖ ^ 2 := by
    rw [← hinner_eq v v]; exact real_inner_self_eq_norm_sq v
  rw [hWvv, hvv]
  have hle1 : ‖W' v‖ ≤ ‖W'‖ * ‖v‖ := W'.le_opNorm v
  have hsq : ‖W' v‖ ^ 2 ≤ (‖W'‖ * ‖v‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (W' v)]) hle1
  have hsqrtKw : ∀ u : TangentSpace I x, ‖W u‖ ≤ Real.sqrt Kw * ‖u‖ := by
    intro u
    have hWu : ‖W u‖ ^ 2 ≤ Kw * ‖u‖ ^ 2 := by
      have := hW u
      rw [← hinner_eq (W u) (W u), ← hinner_eq u u, real_inner_self_eq_norm_sq (W u),
        real_inner_self_eq_norm_sq u] at this
      exact this
    have hbnn : 0 ≤ Real.sqrt Kw * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hsqle : ‖W u‖ ^ 2 ≤ (Real.sqrt Kw * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hKw]; exact hWu
    have hroot := Real.sqrt_le_sqrt hsqle
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hbnn] at hroot
  have hWnorm_le : ‖W‖ ≤ Real.sqrt Kw :=
    ContinuousLinearMap.opNorm_le_bound W (Real.sqrt_nonneg _) hsqrtKw
  have hWsq_le : ‖W‖ ^ 2 ≤ Kw := by
    calc ‖W‖ ^ 2 ≤ (Real.sqrt Kw) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg W, Real.sqrt_nonneg Kw]) hWnorm_le
      _ = Kw := Real.sq_sqrt hKw
  calc ‖W' v‖ ^ 2 ≤ (‖W'‖ * ‖v‖) ^ 2 := hsq
    _ = ‖W‖ ^ 2 * ‖v‖ ^ 2 := by rw [hnorm]; ring
    _ ≤ Kw * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hWsq_le (sq_nonneg _)

def embedRS (x : M) (s : ℕ) (A0 : Tensor0SSpace s I x) : TensorRSSpace 0 s I x :=
  ContinuousLinearMap.smulRight (Tensor0SBundle.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) x) A0

lemma embedRS_unitZeroSec_apply (x : M) (s : ℕ) (A0 : Tensor0SSpace s I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from embedRS (I := I) (M := M) x s A0)
      (unitZeroSec (I := I) (M := M) x) = A0 := by
  rw [embedRS, ContinuousLinearMap.smulRight_apply]
  have he : Tensor0SBundle.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) x
      (unitZeroSec (I := I) (M := M) x) = (1 : ℝ) := by
    rw [Tensor0SSpace.evalScalar_apply, unitZeroSec_apply]
    rfl
  rw [he, one_smul]

omit [FiniteDimensional ℝ E] in
lemma toModel_tensorSlotSubstCLM_apply (s : ℕ) (x : M) (k : Fin s)
    (W : TangentSpace I x →L[ℝ] TangentSpace I x)
    (A0 : Tensor0SSpace s I x) (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
      (tensorSlotSubstCLM (I := I) s x (tangentSlotCLM (I := I) s k W) A0) m =
      Tensor0SSpace.eval A0 (Function.update m k (W (m k))) := by
  have hupd : (fun i => tangentSlotCLM (I := I) s k W i (m i)) =
      Function.update m k (W (m k)) := by
    funext i
    by_cases h : i = k
    · subst h; rw [tangentSlotCLM_self, Function.update_self]
    · rw [tangentSlotCLM_other (I := I) s k W h, ContinuousLinearMap.id_apply,
        Function.update_of_ne h]
  have happ := tensorSlotSubstCLM_apply (I := I) s x (tangentSlotCLM (I := I) s k W) A0 m
  rw [hupd] at happ
  change (show ContinuousMultilinearMap ℝ (fun _ : Fin s => TangentSpace I x) ℝ from
      tensorSlotSubstCLM (I := I) s x (tangentSlotCLM (I := I) s k W) A0) m = _
  with_unfolding_all exact happ

lemma fiberNormSqComponent_embedRS
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) (A0 : Tensor0SSpace s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n) (J : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x 0 s (embedRS (I := I) (M := M) x s A0) n e K₀ J =
      Tensor0SSpace.eval A0 (fun k => e (J k)) := by
  rw [fiberNormSqComponent]
  have hscal : (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 x).symm
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k => g.inner x (e (K₀ k)))) =
      unitZeroSec (I := I) (M := M) x := by
    apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 x).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, unitZeroSec_apply]
    apply ContinuousMultilinearMap.ext
    intro m
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply]
    change (∏ _i : Fin 0, (1 : ℝ)) = Tensor0SSpace.toModel
      (unitZeroSec (I := I) (M := M) x)
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i))
    rw [unitZeroSec_apply, Tensor0SSpace.toModel_ofModel,
      ContinuousMultilinearMap.constOfIsEmpty_apply]
    simp
  rw [hscal, embedRS_unitZeroSec_apply]

omit [FiniteDimensional ℝ E] in
lemma toModel_update_sum_slot (s : ℕ) (x : M) (A0 : Tensor0SSpace s I x) (k : Fin s)
    {n : ℕ} (e : Fin n → TangentSpace I x) (a : Fin n → ℝ) (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval A0 (Function.update m k (∑ j, a j • e j)) =
      ∑ j, a j * Tensor0SSpace.eval A0 (Function.update m k (e j)) := by
  classical
  change (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x A0)
      (Function.update m k (∑ j, a j • e j)) = _
  have h := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x A0).toMultilinearMap.map_update_sum
    (Finset.univ) k (fun j : Fin n => a j • e j) m
  simp only [ContinuousMultilinearMap.coe_coe] at h
  rw [h]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← smul_eq_mul]
  exact (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x A0).map_update_smul
    m k (a j) (e j)

omit [FiniteDimensional ℝ E] in
private lemma gFrame_gram_sum_sq (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (d : Fin n → ℝ)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    g.inner x (∑ j, d j • e j) (∑ l, d l • e l) = ∑ j, d j ^ 2 := by
  classical
  have hbil : g.inner x (∑ j, d j • e j) (∑ l, d l • e l)
      = ∑ j, ∑ l, (d j * d l) * g.inner x (e j) (e l) := by
    rw [show g.inner x (∑ j, d j • e j) = ∑ j, d j • g.inner x (e j) from by
      rw [map_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); rw [map_smul]]
    rw [sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_smul, smul_eq_mul]; ring
  rw [hbil]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single j]
  · rw [horth j j, ite_eq_left rfl, mul_one]; ring
  · intro l _ hl; rw [horth j l, ite_eq_right (fun h => hl h.symm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma frame_double_sum_slotSub_le
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (A0 : Tensor0SSpace s I x) (k : Fin s)
    (W : TangentSpace I x →L[ℝ] TangentSpace I x) (Kw : ℝ) (hKw : 0 ≤ Kw)
    (hW : ∀ u : TangentSpace I x, g.inner x (W u) (W u) ≤ Kw * g.inner x u u)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hpars : ∀ u : TangentSpace I x, ∑ i : Fin n, g.inner x (e i) u ^ 2 = g.inner x u u)
    (hexpand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i) :
    ∑ J : Fin s → Fin n,
        (Tensor0SSpace.eval A0 (Function.update (fun i => e (J i)) k (W (e (J k))))) ^ 2 ≤
      Kw * ∑ J : Fin s → Fin n, (Tensor0SSpace.eval A0 (fun i => e (J i))) ^ 2 := by
  classical
  set c : (Fin s → Fin n) → ℝ := fun J => Tensor0SSpace.eval A0 (fun i => e (J i)) with hc
  set vof : (Fin s → Fin n) → TangentSpace I x := fun J =>
    ∑ j : Fin n, c (Function.update J k j) • e j with hvof
  have hA : ∀ J : Fin s → Fin n,
      Tensor0SSpace.eval A0 (Function.update (fun i => e (J i)) k (W (e (J k)))) =
        g.inner x (vof J) (W (e (J k))) := by
    intro J
    have hWe : W (e (J k)) = ∑ j : Fin n, g.inner x (e j) (W (e (J k))) • e j := hexpand _
    have hstepA : Tensor0SSpace.eval A0 (Function.update (fun i => e (J i)) k (W (e (J k))))
        = ∑ j : Fin n, g.inner x (e j) (W (e (J k))) * c (Function.update J k j) := by
      conv_lhs => rw [hWe]
      refine (toModel_update_sum_slot (I := I) s x A0 k e
        (fun j => g.inner x (e j) (W (e (J k)))) (fun i => e (J i))).trans ?_
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hc]
      congr 2
      funext i
      by_cases h : i = k <;> simp [h]
    rw [hstepA, hvof]
    rw [show g.inner x (∑ j : Fin n, c (Function.update J k j) • e j) (W (e (J k)))
        = ∑ j : Fin n, c (Function.update J k j) * g.inner x (e j) (W (e (J k))) from by
      rw [show g.inner x (∑ j : Fin n, c (Function.update J k j) • e j)
          = ∑ j : Fin n, c (Function.update J k j) • g.inner x (e j) from by
        rw [map_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); rw [map_smul]]
      rw [sum_apply]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [smul_apply, smul_eq_mul]]
    refine Finset.sum_congr rfl (fun j _ => ?_); ring
  rw [Finset.sum_congr rfl (fun J _ => by rw [hA J] : ∀ J ∈ Finset.univ,
    (Tensor0SSpace.eval A0 (Function.update (fun i => e (J i)) k (W (e (J k))))) ^ 2
      = (g.inner x (vof J) (W (e (J k)))) ^ 2)]
  set ee := Equiv.funSplitAt k (Fin n) with hee
  have hreg : ∑ J : Fin s → Fin n, (g.inner x (vof J) (W (e (J k)))) ^ 2 =
      ∑ ρ : {i : Fin s // i ≠ k} → Fin n, ∑ m : Fin n,
        (g.inner x (vof (ee.symm (m, ρ))) (W (e ((ee.symm (m, ρ)) k)))) ^ 2 := by
    rw [← (Equiv.sum_comp ee.symm
      (fun J : Fin s → Fin n => (g.inner x (vof J) (W (e (J k)))) ^ 2))]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hreg]
  have hkval : ∀ (m : Fin n) (ρ : {i : Fin s // i ≠ k} → Fin n), (ee.symm (m, ρ)) k = m := by
    intro m ρ; rw [hee]; simp [Equiv.funSplitAt, Equiv.piSplitAt]
  have hupd : ∀ (m : Fin n) (ρ : {i : Fin s // i ≠ k} → Fin n) (j : Fin n),
      Function.update (ee.symm (m, ρ)) k j = ee.symm (j, ρ) := by
    intro m ρ j; rw [hee]; funext i
    by_cases h : i = k
    · subst h; rw [Function.update_self]; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · rw [Function.update_of_ne h]; simp [Equiv.funSplitAt, Equiv.piSplitAt, h]
  have hvof_eq : ∀ (m : Fin n) (ρ : {i : Fin s // i ≠ k} → Fin n),
      vof (ee.symm (m, ρ)) = ∑ j : Fin n, c (ee.symm (j, ρ)) • e j := by
    intro m ρ; rw [hvof]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hupd m ρ j]
  have hper : ∀ ρ : {i : Fin s // i ≠ k} → Fin n,
      ∑ m : Fin n, (g.inner x (vof (ee.symm (m, ρ))) (W (e ((ee.symm (m, ρ)) k)))) ^ 2 ≤
        Kw * ∑ j : Fin n, c (ee.symm (j, ρ)) ^ 2 := by
    intro ρ
    set vρ := ∑ j : Fin n, c (ee.symm (j, ρ)) • e j with hvρ
    have hrw : ∀ m : Fin n,
        (g.inner x (vof (ee.symm (m, ρ))) (W (e ((ee.symm (m, ρ)) k)))) ^ 2 =
          g.inner x vρ (W (e m)) ^ 2 := by
      intro m; rw [hvof_eq m ρ, hkval m ρ]
    rw [Finset.sum_congr rfl (fun m _ => hrw m)]
    refine le_trans (gFrame_adjoint_parseval_le (I := I) (M := M) g x W Kw hKw hW e hpars vρ) ?_
    rw [gFrame_gram_sum_sq (I := I) (M := M) g x e (fun j => c (ee.symm (j, ρ))) horth]
  refine le_trans (Finset.sum_le_sum (fun ρ _ => hper ρ)) ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hKw
  rw [← (Equiv.sum_comp ee.symm (fun J : Fin s → Fin n => c J ^ 2))]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

omit [FiniteDimensional ℝ E] in
private lemma toModel_slotSub_apply (x : M) (s : ℕ)
    (A0 : Tensor0SSpace s I x) (W : TangentSpace I x →L[ℝ] TangentSpace I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (J : Fin s → Fin n) :
    Tensor0SSpace.eval
      (- ∑ k : Fin s, tensorSlotSubstCLM (I := I) s x (tangentSlotCLM (I := I) s k W) A0)
      (fun i => e (J i)) =
    - ∑ k : Fin s, Tensor0SSpace.eval A0
      (Function.update (fun i => e (J i)) k (W (e (J k)))) := by
  rw [Tensor0SSpace.eval_neg]
  change -(Tensor0SSpace.eval
      (∑ k : Fin s, tensorSlotSubstCLM (I := I) s x
        (tangentSlotCLM (I := I) s k W) A0) (fun i => e (J i))) = _
  rw [Tensor0SSpace.eval_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [toModel_tensorSlotSubstCLM_apply]

theorem riemannianFiberNormSq_slotSub_le
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) (A0 : Tensor0SSpace s I x)
    (W : TangentSpace I x →L[ℝ] TangentSpace I x) (Kw : ℝ) (hKw : 0 ≤ Kw)
    (hW : ∀ u : TangentSpace I x, g.inner x (W u) (W u) ≤ Kw * g.inner x u u) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (embedRS (I := I) (M := M) x s
          (- ∑ k : Fin s, tensorSlotSubstCLM (I := I) s x (tangentSlotCLM (I := I) s k W) A0)) ≤
      (s ^ 2 * Kw) * riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (embedRS (I := I) (M := M) x s A0) := by
  classical
  obtain ⟨n, e, _bse, hn, _hbse, horth, hpars, hexpand, hreprS⟩ :=
    exists_tangent_orthonormalBasisS_with_norm_sum (I := I) (M := M) g s x
  set K₀ : Fin 0 → Fin n := fun k => k.elim0 with hK₀
  set Q := - ∑ k : Fin s, tensorSlotSubstCLM (I := I) s x (tangentSlotCLM (I := I) s k W) A0 with hQ
  rw [riemannianFiberNormSq_eq_sum_componentS_sq (I := I) (M := M) g x s e hreprS
    (embedRS (I := I) (M := M) x s Q) K₀]
  rw [riemannianFiberNormSq_eq_sum_componentS_sq (I := I) (M := M) g x s e hreprS
    (embedRS (I := I) (M := M) x s A0) K₀]
  have hcompQ : ∀ J : Fin s → Fin n,
      fiberNormSqComponent (I := I) (M := M) g x 0 s (embedRS (I := I) (M := M) x s Q) n e K₀ J =
        - ∑ k : Fin s, Tensor0SSpace.eval A0
            (Function.update (fun i => e (J i)) k (W (e (J k)))) := by
    intro J
    rw [fiberNormSqComponent_embedRS (I := I) (M := M) g x s Q e K₀ J]
    rw [hQ]
    exact toModel_slotSub_apply (I := I) (M := M) x s A0 W e J
  have hcompA : ∀ J : Fin s → Fin n,
      fiberNormSqComponent (I := I) (M := M) g x 0 s (embedRS (I := I) (M := M) x s A0) n e K₀ J =
        Tensor0SSpace.eval A0 (fun i => e (J i)) := by
    intro J; rw [fiberNormSqComponent_embedRS (I := I) (M := M) g x s A0 e K₀ J]
  simp_rw [hcompQ, hcompA]
  have hsq : ∀ J : Fin s → Fin n,
      (- ∑ k : Fin s, Tensor0SSpace.eval A0
          (Function.update (fun i => e (J i)) k (W (e (J k))))) ^ 2
      ≤ (s : ℝ) * ∑ k : Fin s, (Tensor0SSpace.eval A0
          (Function.update (fun i => e (J i)) k (W (e (J k))))) ^ 2 := by
    intro J
    rw [neg_pow, neg_one_sq, one_mul]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin s)))
      (f := fun k => Tensor0SSpace.eval A0 (Function.update (fun i => e (J i)) k (W (e (J k)))))
    simpa using h
  refine le_trans (Finset.sum_le_sum (fun J _ => hsq J)) ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hslot : ∀ k : Fin s,
      ∑ J : Fin s → Fin n,
        (Tensor0SSpace.eval A0 (Function.update (fun i => e (J i)) k (W (e (J k))))) ^ 2 ≤
      Kw * ∑ J : Fin s → Fin n, (Tensor0SSpace.eval A0 (fun i => e (J i))) ^ 2 :=
    fun k => frame_double_sum_slotSub_le (I := I) (M := M) g x s A0 k W Kw hKw hW e horth hpars
               hexpand
  calc (s : ℝ) * ∑ k : Fin s, ∑ J : Fin s → Fin n,
          (Tensor0SSpace.eval A0 (Function.update (fun i => e (J i)) k (W (e (J k))))) ^ 2
      ≤ (s : ℝ) * ∑ _k : Fin s,
          Kw * ∑ J : Fin s → Fin n, (Tensor0SSpace.eval A0 (fun i => e (J i))) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hslot k))
          (Nat.cast_nonneg _)
    _ = (s ^ 2 * Kw) * ∑ J : Fin s → Fin n, (Tensor0SSpace.eval A0 (fun i => e (J i))) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end TensorMetric
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/TensorInner/FiberNorm/SlotSubstitutionBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RoughLaplacian/MovingFrame/CurvatureTraceFiberEnergy.lean ======
section


open DifferentialGeometry.TensorMetric
  (coframeS
    coframeS_apply
    covariantTensorInnerPointwise
    fiberNormSqSummand
    lowerAllUpperIndices
    lowerAllUpperIndices_apply
    riemannianFiberNormSq
    riemannianFiberNormSq_eq_tensorInnerPointwise
    riemannianFiberNormSq_nonneg
    riemannianFiberNormSq_slot0Curry_le_of_frame
    riemannianFiberNormSq_sum_le_card_mul
    slot0Curry
    slot0Curry_apply
    tensor00Scalar
    tensor00Scalar_apply
    tensorInnerPointwise
    tensorInnerPointwise_0s_eq_diag_sum_orthoFrame)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] in
private lemma g_inner_self_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    0 ≤ g.inner x v v := by
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0]; simp
  · exact (g.pos x v hv0).le

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
private lemma riemannianFiberNormSq_eq_sum_toModel_sq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (Tr : TensorRSSpace 0 s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hn : n = Module.finrank ℝ (TangentSpace I x))
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x Tr =
      ∑ ψ : Fin s → Fin n,
        Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Tr)
              (unitZeroSec (I := I) (M := M) x))
            (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (ψ k))) ^ 2 := by
  classical
  subst hn
  have : Nonempty (Fin (Module.finrank ℝ (TangentSpace I x))) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))⟩⟩
  have he_li : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g.inner x (e k) (∑ j ∈ fs, c j • e j) = 0 := by rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs, g.inner x (e k) (c j • e j) = c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [(g.inner x (e k)).map_smul (c j) (e j), smul_eq_mul, horth k j]
    rw [Finset.sum_congr rfl h_pull, Finset.sum_eq_single_of_mem k hk_mem] at h_zero
    · rwa [ite_eq_left rfl, mul_one] at h_zero
    · intro j _ hjk; rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) =
      Module.finrank ℝ (TangentSpace I x) := Fintype.card_fin _
  set bse : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank he_li hcard with hbse_def
  have hbse_eq : ∀ i, bse i = e i := by
    intro i; rw [hbse_def]; exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank he_li hcard)
      i
  have hbse_orth : ∀ i j, g.inner x (bse i) (bse j) = if i = j then (1 : ℝ) else 0 := by
    intro i j; rw [hbse_eq i, hbse_eq j]; exact horth i j
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g 0 s x Tr]
  rw [show tensorInnerPointwise (I := I) (M := M) g 0 s x
        (TensorRSSpace.toModel Tr) (TensorRSSpace.toModel Tr) =
      covariantTensorInnerPointwise (I := I) (M := M) (0 + s) g x
        (lowerAllUpperIndices (I := I) (M := M) g 0 s x (TensorRSSpace.toModel Tr))
        (lowerAllUpperIndices (I := I) (M := M) g 0 s x (TensorRSSpace.toModel Tr)) from rfl]
  rw [tensorInnerPointwise_0s_eq_diag_sum_orthoFrame (I := I) (M := M) g x (0 + s)
    bse hbse_orth _ _]
  have hkey : ∀ ξ : Fin (0 + s) → Fin (Module.finrank ℝ (TangentSpace I x)),
      lowerAllUpperIndices (I := I) (M := M) g 0 s x
          (TensorRSSpace.toModel Tr)
            (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (bse (ξ k))) =
        Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Tr)
              (unitZeroSec (I := I) (M := M) x))
            (fun j : Fin s => tangentSpaceModelContinuousLinearEquiv (I := I) x
              (bse (ξ (Fin.natAdd 0 j)))) := by
    intro ξ
    rw [lowerAllUpperIndices_apply (I := I) (M := M) g 0 s x (TensorRSSpace.toModel Tr)
      (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (bse (ξ k)))]
    rw [toModel_tensorRS_apply (I := I) (M := M) 0 s x Tr (unitZeroSec (I := I) (M := M) x)]
    rw [unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel]
    rw [separableFormAt_zero (I := I) (M := M) g x
      (fun i : Fin 0 => tangentSpaceModelContinuousLinearEquiv (I := I) x
        (bse (ξ (Fin.castAdd s i))))]
  have hstep : ∀ ξ : Fin (0 + s) → Fin (Module.finrank ℝ (TangentSpace I x)),
      lowerAllUpperIndices (I := I) (M := M) g 0 s x
            (TensorRSSpace.toModel Tr)
              (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (bse (ξ k))) *
          lowerAllUpperIndices (I := I) (M := M) g 0 s x
            (TensorRSSpace.toModel Tr)
              (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (bse (ξ k))) =
        Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Tr)
              (unitZeroSec (I := I) (M := M) x))
            (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x
              (e (ξ (Fin.natAdd 0 k)))) ^ 2 := by
    intro ξ
    rw [hkey ξ, ← pow_two]
    congr 2
    funext k
    rw [hbse_eq]
  refine Eq.trans (Finset.sum_congr rfl (fun ξ _ => hstep ξ)) ?_
  refine Fintype.sum_bijective
    (fun ξ : Fin (0 + s) → Fin (Module.finrank ℝ (TangentSpace I x)) =>
      fun k : Fin s => ξ (Fin.natAdd 0 k))
    ?_ _ _ (fun ξ => rfl)
  refine ⟨fun ξ₁ ξ₂ h => ?_, fun φ => ⟨fun k => φ (Fin.cast (Nat.zero_add s) k), ?_⟩⟩
  · funext k
    have hk : k = Fin.natAdd 0 (Fin.cast (Nat.zero_add s) k) := by ext; simp
    rw [hk]; exact congrFun h (Fin.cast (Nat.zero_add s) k)
  · funext k
    change φ (Fin.cast (Nat.zero_add s) (Fin.natAdd 0 k)) = φ k
    have : Fin.cast (Nat.zero_add s) (Fin.natAdd 0 k) = k := by ext; simp
    rw [this]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
private lemma orthoWeighted_frame_sum_collapse
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (Tr : Fin n → TensorRSSpace 0 s I x) (a₀ : Fin n) (m : Fin s → E) :
    ∑ a : Fin n, g.inner x (e a) (e a₀) •
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Tr a)
            (unitZeroSec (I := I) (M := M) x)) m =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Tr a₀)
          (unitZeroSec (I := I) (M := M) x)) m := by
  classical
  rw [Finset.sum_eq_single a₀]
  · rw [horth a₀ a₀, ite_eq_left rfl, one_smul]
  · intro b _ hb
    rw [horth b a₀, ite_eq_right hb, zero_smul]
  · intro h; exact absurd (Finset.mem_univ a₀) h

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
private lemma frame_field_energy_eq_sum_trace_fiberNormSq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hn : n = Module.finrank ℝ (TangentSpace I x))
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (Tr : Fin n → TensorRSSpace 0 s I x)
    (field : TangentSpace I x → (Fin s → E) → ℝ)
    (hfield : ∀ (w : TangentSpace I x) (m : Fin s → E),
      field w m = ∑ a : Fin n, g.inner x (e a) w •
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Tr a)
            (unitZeroSec (I := I) (M := M) x)) m) :
    ∑ φ : Fin (s + 1) → Fin n,
        field (e (φ 0))
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (Fin.tail φ k))) ^ 2 =
      ∑ a : Fin n, riemannianFiberNormSq (I := I) (M := M) g 0 s x (Tr a) := by
  classical
  have hcollapse : ∀ φ : Fin (s + 1) → Fin n,
      field (e (φ 0))
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (Fin.tail φ k))) ^ 2 =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Tr (φ 0))
            (unitZeroSec (I := I) (M := M) x))
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (Fin.tail φ k))) ^ 2 := by
    intro φ
    rw [hfield (e (φ 0))
      (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (Fin.tail φ k)))]
    rw [orthoWeighted_frame_sum_collapse (I := I) (M := M) g s x e horth Tr (φ 0)
      (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (Fin.tail φ k)))]
  rw [Finset.sum_congr rfl (fun φ (_ : φ ∈ Finset.univ) => hcollapse φ)]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => Fin n))
        (fun (pr : Fin n × (Fin s → Fin n)) =>
          Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Tr pr.1)
              (unitZeroSec (I := I) (M := M) x))
            (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (pr.2 k))) ^ 2)
        (fun φ : Fin (s + 1) → Fin n =>
          Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Tr (φ 0))
              (unitZeroSec (I := I) (M := M) x))
            (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (Fin.tail φ k))) ^ 2)
        (fun pr => by
          have hcons : (Fin.consEquiv (fun _ : Fin (s + 1) => Fin n)) pr =
              Fin.cons pr.1 pr.2 := rfl
          simp only [hcons]
          rw [Fin.cons_zero, Fin.tail_cons])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a₀ _ => ?_)
  rw [riemannianFiberNormSq_eq_sum_toModel_sq (I := I) (M := M) g s x (Tr a₀) e hn horth]

omit [CompactSpace M] in
theorem genuineTrace_le_of
    (g : SmoothRiemannianMetric I M) (s : ℕ) {C : ℝ} (hC_nonneg : 0 ≤ C)
    (hC_bound : ∀ (x : M) (v w : TangentSpace I x) (T : TensorRSSpace 0 s I x),
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (riemannOp (tensorCov (I := I) g 0 s) x v w T) ≤
        C * g.inner x v v * g.inner x w w *
          riemannianFiberNormSq (I := I) (M := M) g 0 s x T)
    (S : SmoothCcTensor g 0 s) (x : M) (v : TangentSpace I x)
    (hv : g.inner x v v = 1) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (genuineCurvTraceFixedFrameCurvatureOnly (I := I) g s
          (smoothExtensionTangent (I := I) x v) (smoothOrthoFrame (I := I) g x)
          (fun y : M => S.toSection y) x) ≤
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * C) *
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  set F : Fin n → TensorRSSpace 0 s I x := fun i =>
    riemannSec (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
      (smoothExtensionTangent (I := I) x v)
      (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
        (fun y : M => S.toSection y)) x with hF_def
  have htrace : genuineCurvTraceFixedFrameCurvatureOnly (I := I) g s
      (smoothExtensionTangent (I := I) x v) (smoothOrthoFrame (I := I) g x)
      (fun y : M => S.toSection y) x = ∑ i : Fin n, F i := by
    rw [genuineCurvTraceFixedFrameCurvatureOnly]
  rw [htrace]
  have hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (smoothExtensionTangent (I := I) x v)) :=
    smoothExtensionTangent_contMDiff (I := I) x v
  have hS_total : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y (S.toSection y)) :=
    S.toSection.contMDiff
  have hFop : ∀ i : Fin n, F i =
      riemannOp (tensorCov (I := I) g 0 s) x
        (smoothOrthoFrame (I := I) g x i x) (smoothExtensionTangent (I := I) x v x)
        (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
          (fun y : M => S.toSection y) x) := by
    intro i
    rw [hF_def]
    exact tensor3rdCurv_pure_R_eq_riemannOp (I := I) g 0 s i hW hS_total
  have hcovApply_le : ∀ i : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
            (fun y : M => S.toSection y) x) ≤
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
    intro i
    set eF : Fin n → TangentSpace I x := fun a => smoothOrthoFrame (I := I) g x a x with heF_def
    have hnF : n = Module.finrank ℝ (TangentSpace I x) := hn_def
    have horthF : ∀ a b : Fin n, g.inner x (eF a) (eF b) = if a = b then (1 : ℝ) else 0 := by
      intro a b
      rw [heF_def]
      exact smoothOrthoFrame_orthonormal_at_center (I := I) g x a b
    set K₀ : Fin 0 → Fin n := fun k => k.elim0 with hK₀
    have hweight : ∀ (m : ℕ),
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k => g.inner x (eF (K₀ k))) : Tensor0SSpace 0 I x) =
          unitZeroSec (I := I) (M := M) x := by
      intro _
      have hcf : ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k => g.inner x (eF (K₀ k))) : Tensor0SSpace 0 I x) =
          coframeS (I := I) (M := M) g x 0 eF K₀ := rfl
      rw [hcf]
      apply Tensor0SSpace.toModel_injective
      apply ContinuousMultilinearMap.ext
      intro m
      have hL : Tensor0SSpace.toModel (coframeS (I := I) (M := M) g x 0 eF K₀) m = 1 := by
        have h1 : Tensor0SSpace.toModel (coframeS (I := I) (M := M) g x 0 eF K₀) m =
            coframeS (I := I) (M := M) g x 0 eF K₀ (fun k : Fin 0 => k.elim0) := by
          apply congrArg
          funext k
          exact k.elim0
        rw [h1, coframeS_apply (I := I) (M := M) g x 0 eF K₀ (fun k : Fin 0 => k.elim0)]
        simp
      have hR : Tensor0SSpace.toModel (unitZeroSec (I := I) (M := M) x) m = 1 := by
        rw [unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel,
          ContinuousMultilinearMap.constOfIsEmpty_apply]
      rw [hL, hR]
    have hcoframe : coframeS (I := I) (M := M) g x 0 eF K₀ =
        unitZeroSec (I := I) (M := M) x := by
      change ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k => g.inner x (eF (K₀ k))) : Tensor0SSpace 0 I x) = _
      exact hweight 0
    have hreprS : ∀ U : TensorRSSpace 0 s I x,
        riemannianFiberNormSq (I := I) (M := M) g 0 s x U =
          ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
            fiberNormSqSummand (I := I) (M := M) g x 0 s U n eF K J := by
      intro U
      rw [riemannianFiberNormSq_eq_sum_toModel_sq (I := I) (M := M) g s x U eF hnF horthF]
      rw [Finset.sum_eq_single (fun k : Fin 0 => k.elim0)]
      · refine Finset.sum_congr rfl (fun J _ => ?_)
        rw [fiberNormSqSummand, hweight s]
        rfl
      · intro K _ hK
        exact absurd (Subsingleton.elim K (fun k : Fin 0 => k.elim0)) hK
      · intro h
        exact absurd (Finset.mem_univ (fun k : Fin 0 => k.elim0)) h
    have hreprSucc : ∀ U : TensorRSSpace 0 (s + 1) I x,
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x U =
          ∑ K : Fin 0 → Fin n, ∑ J : Fin (s + 1) → Fin n,
            fiberNormSqSummand (I := I) (M := M) g x 0 (s + 1) U n eF K J := by
      intro U
      rw [riemannianFiberNormSq_eq_sum_toModel_sq (I := I) (M := M) g (s + 1) x U eF hnF horthF]
      rw [Finset.sum_eq_single (fun k : Fin 0 => k.elim0)]
      · refine Finset.sum_congr rfl (fun J _ => ?_)
        rw [fiberNormSqSummand, hweight (s + 1)]
        rfl
      · intro K _ hK
        exact absurd (Subsingleton.elim K (fun k : Fin 0 => k.elim0)) hK
      · intro h
        exact absurd (Finset.mem_univ (fun k : Fin 0 => k.elim0)) h
    have hslice_eq :
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (slot0Curry (I := I) (M := M) g x s eF K₀
              ((covGrad (I := I) (M := M) g 0 s S).toSection x) i) =
          riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
              (fun y : M => S.toSection y) x) := by
      rw [riemannianFiberNormSq_eq_sum_toModel_sq (I := I) (M := M) g s x _ eF hnF horthF,
        riemannianFiberNormSq_eq_sum_toModel_sq (I := I) (M := M) g s x _ eF hnF horthF]
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      congr 2
      have hslot : (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
              slot0Curry (I := I) (M := M) g x s eF K₀
                ((covGrad (I := I) (M := M) g 0 s S).toSection x) i)
              (unitZeroSec (I := I) (M := M) x) =
            tensor0SCurry (I := I) (M := M) s x
              ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
                (covGrad (I := I) (M := M) g 0 s S).toSection x)
                (unitZeroSec (I := I) (M := M) x)) (eF i) := by
        rw [slot0Curry_apply (I := I) (M := M) g x s eF K₀
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) i
          (unitZeroSec (I := I) (M := M) x)]
        rw [hcoframe]
        have hscalar : tensor00Scalar (I := I) (M := M) x
            (unitZeroSec (I := I) (M := M) x) = 1 := by
          rw [tensor00Scalar_apply (I := I) (M := M) x _ (fun k : Fin 0 => k.elim0)]
          have hone : Tensor0SSpace.toModel (unitZeroSec (I := I) (M := M) x)
              (fun k : Fin 0 => k.elim0) = (1 : ℝ) := by
            rw [unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel]
            simp
          rw [← hone]
          rfl
        rw [hscalar, one_smul]
      rw [hslot]
      rw [curry_covGrad_unit_eval (I := I) (M := M) g s S x (eF i)]
      rw [covApply_apply, heF_def]
      rfl
    rw [← hslice_eq]
    exact riemannianFiberNormSq_slot0Curry_le_of_frame (I := I) (M := M) g s x eF K₀
      hreprS hreprSucc ((covGrad (I := I) (M := M) g 0 s S).toSection x) i
  have hgv : g.inner x (smoothExtensionTangent (I := I) x v x)
      (smoothExtensionTangent (I := I) x v x) = 1 := by
    rw [smoothExtensionTangent_eq x v]
    exact hv
  have hper : ∀ i : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (F i) ≤
        C * riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
    intro i
    rw [hFop i]
    have hgB : g.inner x (smoothOrthoFrame (I := I) g x i x)
        (smoothOrthoFrame (I := I) g x i x) = 1 := by
      have h := smoothOrthoFrame_orthonormal_at_center (I := I) g x i i
      rwa [ite_eq_left rfl] at h
    have hbound := hC_bound x (smoothOrthoFrame (I := I) g x i x)
      (smoothExtensionTangent (I := I) x v x)
      (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
        (fun y : M => S.toSection y) x)
    rw [hgB, hgv, mul_one, mul_one] at hbound
    refine le_trans hbound ?_
    refine mul_le_mul_of_nonneg_left ?_ hC_nonneg
    exact hcovApply_le i
  calc riemannianFiberNormSq (I := I) (M := M) g 0 s x (∑ i : Fin n, F i)
      ≤ (n : ℝ) * ∑ i : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 s x (F i) := by
        have h := riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g 0 s x
          (Finset.univ : Finset (Fin n)) F
        rwa [Finset.card_univ, Fintype.card_fin] at h
    _ ≤ (n : ℝ) * ∑ _i : Fin n, C *
          riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hper i))
          (Nat.cast_nonneg n)
    _ = (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * C) *
          riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_def]
        ring

theorem exists_uniform_genuineCurvTracePureR_fiberNormSq_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ Kpure : ℕ → ℝ, (∀ s, 0 ≤ Kpure s) ∧
      ∀ (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M) (v : TangentSpace I x),
        g.inner x v v = 1 →
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (genuineCurvTraceFixedFrameCurvatureOnly (I := I) g s
              (smoothExtensionTangent (I := I) x v) (smoothOrthoFrame (I := I) g x)
              (fun y : M => S.toSection y) x) ≤
          Kpure s *
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
              ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
  classical
  have huniform : ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : M) (v w : TangentSpace I x) (T : TensorRSSpace 0 s I x),
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (riemannOp (tensorCov (I := I) g 0 s) x v w T) ≤
          C * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 s x T := by
    intro s
    obtain ⟨Ccurv, hCcurv_cont, hCcurv_nonneg, hCcurv_bound⟩ :=
      exists_continuous_riemannianFiberNormSq_riemannOp_tensorCov_proportional
        (I := I) (M := M) g s
    have hCpt := (isCompact_univ (X := M)).image hCcurv_cont
    obtain ⟨C₀, hC₀⟩ := hCpt.bddAbove
    refine ⟨max C₀ 0, le_max_right _ _, fun x v w T => ?_⟩
    have hCcurv_le : Ccurv x ≤ max C₀ 0 :=
      le_trans (hC₀ ⟨x, Set.mem_univ _, rfl⟩) (le_max_left _ _)
    have hfactor_nonneg :
        0 ≤ g.inner x v v * g.inner x w w *
          riemannianFiberNormSq (I := I) (M := M) g 0 s x T :=
      mul_nonneg
        (mul_nonneg (g_inner_self_nonneg (I := I) (M := M) g x v)
          (g_inner_self_nonneg (I := I) (M := M) g x w))
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 s x T)
    have hstep : Ccurv x * g.inner x v v * g.inner x w w *
          riemannianFiberNormSq (I := I) (M := M) g 0 s x T ≤
        max C₀ 0 * g.inner x v v * g.inner x w w *
          riemannianFiberNormSq (I := I) (M := M) g 0 s x T := by
      have h := mul_le_mul_of_nonneg_right hCcurv_le hfactor_nonneg
      nlinarith [h]
    exact le_trans (hCcurv_bound x v w T) hstep
  choose C hC_nonneg hC_bound using huniform
  refine ⟨fun s => (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * C s), fun s => ?_, ?_⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC_nonneg s))
  intro s S x v hv
  set n : ℕ := Module.finrank ℝ E with hn_def
  set F : Fin n → TensorRSSpace 0 s I x := fun i =>
    riemannSec (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
      (smoothExtensionTangent (I := I) x v)
      (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
        (fun y : M => S.toSection y)) x with hF_def
  have htrace : genuineCurvTraceFixedFrameCurvatureOnly (I := I) g s
      (smoothExtensionTangent (I := I) x v) (smoothOrthoFrame (I := I) g x)
      (fun y : M => S.toSection y) x = ∑ i : Fin n, F i := by
    rw [genuineCurvTraceFixedFrameCurvatureOnly]
  rw [htrace]
  have hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (smoothExtensionTangent (I := I) x v)) :=
    smoothExtensionTangent_contMDiff (I := I) x v
  have hS_total : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y (S.toSection y)) :=
    S.toSection.contMDiff
  have hFop : ∀ i : Fin n, F i =
      riemannOp (tensorCov (I := I) g 0 s) x
        (smoothOrthoFrame (I := I) g x i x) (smoothExtensionTangent (I := I) x v x)
        (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
          (fun y : M => S.toSection y) x) := by
    intro i; rw [hF_def]
    exact tensor3rdCurv_pure_R_eq_riemannOp (I := I) g 0 s i hW hS_total
  have hcovApply_le : ∀ i : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
            (fun y : M => S.toSection y) x) ≤
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
    intro i
    set eF : Fin n → TangentSpace I x := fun a => smoothOrthoFrame (I := I) g x a x with heF_def
    have hnF : n = Module.finrank ℝ (TangentSpace I x) := hn_def
    have horthF : ∀ a b : Fin n, g.inner x (eF a) (eF b) = if a = b then (1 : ℝ) else 0 := by
      intro a b; rw [heF_def]; exact smoothOrthoFrame_orthonormal_at_center (I := I) g x a b
    set K₀ : Fin 0 → Fin n := fun k => k.elim0 with hK₀
    have hweight : ∀ (m : ℕ),
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k => g.inner x (eF (K₀ k))) : Tensor0SSpace 0 I x) =
          unitZeroSec (I := I) (M := M) x := by
      intro _
      have hcf : ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k => g.inner x (eF (K₀ k))) : Tensor0SSpace 0 I x) =
          coframeS (I := I) (M := M) g x 0 eF K₀ := rfl
      rw [hcf]
      apply Tensor0SSpace.toModel_injective
      apply ContinuousMultilinearMap.ext
      intro m
      have hL : Tensor0SSpace.toModel (coframeS (I := I) (M := M) g x 0 eF K₀) m = 1 := by
        have h1 : Tensor0SSpace.toModel (coframeS (I := I) (M := M) g x 0 eF K₀) m =
            coframeS (I := I) (M := M) g x 0 eF K₀ (fun k : Fin 0 => k.elim0) := by
          apply congrArg; funext k; exact k.elim0
        rw [h1, coframeS_apply (I := I) (M := M) g x 0 eF K₀ (fun k : Fin 0 => k.elim0)]
        simp
      have hR : Tensor0SSpace.toModel (unitZeroSec (I := I) (M := M) x) m = 1 := by
        rw [unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel,
          ContinuousMultilinearMap.constOfIsEmpty_apply]
      rw [hL, hR]
    have hcoframe : coframeS (I := I) (M := M) g x 0 eF K₀ =
        unitZeroSec (I := I) (M := M) x := by
      change ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k => g.inner x (eF (K₀ k))) : Tensor0SSpace 0 I x) = _
      exact hweight 0
    have hreprS : ∀ U : TensorRSSpace 0 s I x,
        riemannianFiberNormSq (I := I) (M := M) g 0 s x U =
          ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
            fiberNormSqSummand (I := I) (M := M) g x 0 s U n eF K J := by
      intro U
      rw [riemannianFiberNormSq_eq_sum_toModel_sq (I := I) (M := M) g s x U eF hnF horthF]
      rw [Finset.sum_eq_single (fun k : Fin 0 => k.elim0)]
      · refine Finset.sum_congr rfl (fun J _ => ?_)
        rw [fiberNormSqSummand, hweight s]; rfl
      · intro K _ hK; exact absurd (Subsingleton.elim K (fun k : Fin 0 => k.elim0)) hK
      · intro h; exact absurd (Finset.mem_univ (fun k : Fin 0 => k.elim0)) h
    have hreprSucc : ∀ U : TensorRSSpace 0 (s + 1) I x,
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x U =
          ∑ K : Fin 0 → Fin n, ∑ J : Fin (s + 1) → Fin n,
            fiberNormSqSummand (I := I) (M := M) g x 0 (s + 1) U n eF K J := by
      intro U
      rw [riemannianFiberNormSq_eq_sum_toModel_sq (I := I) (M := M) g (s + 1) x U eF hnF horthF]
      rw [Finset.sum_eq_single (fun k : Fin 0 => k.elim0)]
      · refine Finset.sum_congr rfl (fun J _ => ?_)
        rw [fiberNormSqSummand, hweight (s + 1)]; rfl
      · intro K _ hK; exact absurd (Subsingleton.elim K (fun k : Fin 0 => k.elim0)) hK
      · intro h; exact absurd (Finset.mem_univ (fun k : Fin 0 => k.elim0)) h
    have hslice_eq :
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (slot0Curry (I := I) (M := M) g x s eF K₀
              ((covGrad (I := I) (M := M) g 0 s S).toSection x) i) =
          riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
              (fun y : M => S.toSection y) x) := by
      rw [riemannianFiberNormSq_eq_sum_toModel_sq (I := I) (M := M) g s x _ eF hnF horthF,
        riemannianFiberNormSq_eq_sum_toModel_sq (I := I) (M := M) g s x _ eF hnF horthF]
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      congr 2
      have hslot : (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
              slot0Curry (I := I) (M := M) g x s eF K₀
                ((covGrad (I := I) (M := M) g 0 s S).toSection x) i)
              (unitZeroSec (I := I) (M := M) x) =
            tensor0SCurry (I := I) (M := M) s x
              ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
                (covGrad (I := I) (M := M) g 0 s S).toSection x)
                (unitZeroSec (I := I) (M := M) x)) (eF i) := by
        rw [slot0Curry_apply (I := I) (M := M) g x s eF K₀
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) i
          (unitZeroSec (I := I) (M := M) x)]
        rw [hcoframe]
        have hscalar : tensor00Scalar (I := I) (M := M) x (unitZeroSec (I := I) (M := M) x) =
          1 := by
          rw [tensor00Scalar_apply (I := I) (M := M) x _ (fun k : Fin 0 => k.elim0)]
          have hone : Tensor0SSpace.toModel (unitZeroSec (I := I) (M := M) x)
              (fun k : Fin 0 => k.elim0) = (1 : ℝ) := by
            rw [unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel]
            simp
          rw [← hone]; rfl
        rw [hscalar, one_smul]
      rw [hslot]
      rw [curry_covGrad_unit_eval (I := I) (M := M) g s S x (eF i)]
      rw [covApply_apply, heF_def]
      rfl
    rw [← hslice_eq]
    exact riemannianFiberNormSq_slot0Curry_le_of_frame (I := I) (M := M) g s x eF K₀
      hreprS hreprSucc ((covGrad (I := I) (M := M) g 0 s S).toSection x) i
  have hgv : g.inner x (smoothExtensionTangent (I := I) x v x)
    (smoothExtensionTangent (I := I) x v x)
      = 1 := by rw [smoothExtensionTangent_eq x v]; exact hv
  have hper : ∀ i : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (F i) ≤
        C s * riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
    intro i
    rw [hFop i]
    have hgB : g.inner x (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x) =
      1 := by
      have := smoothOrthoFrame_orthonormal_at_center (I := I) g x i i; rwa [ite_eq_left rfl] at this
    have hbound := hC_bound s x (smoothOrthoFrame (I := I) g x i x)
      (smoothExtensionTangent (I := I) x v x)
      (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
        (fun y : M => S.toSection y) x)
    rw [hgB, hgv, mul_one, mul_one] at hbound
    refine le_trans hbound ?_
    refine mul_le_mul_of_nonneg_left ?_ (hC_nonneg s)
    exact hcovApply_le i
  calc riemannianFiberNormSq (I := I) (M := M) g 0 s x (∑ i : Fin n, F i)
      ≤ (n : ℝ) * ∑ i : Fin n, riemannianFiberNormSq (I := I) (M := M) g 0 s x (F i) := by
        have := riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g 0 s x
          (Finset.univ : Finset (Fin n)) F
        rwa [Finset.card_univ, Fintype.card_fin] at this
    _ ≤ (n : ℝ) * ∑ _i : Fin n, C s *
          riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hper i)) (Nat.cast_nonneg n)
    _ = (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * C s) *
          riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_def]
        ring

theorem genuineThirdCurvFieldFibPureR_fiberNormEnergy_le
    (g : SmoothRiemannianMetric I M) :
    ∃ C₁ : ℕ → ℝ, (∀ s, 0 ≤ C₁ s) ∧
      ∀ (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
        {n : ℕ} (e : Fin n → TangentSpace I x),
        n = Module.finrank ℝ (TangentSpace I x) →
        (∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) →
        ∑ φ : Fin (s + 1) → Fin n,
            genuineThirdCurvFieldFibPureR (I := I) (M := M) g s S x e (e (φ 0))
              (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x
                (e (Fin.tail φ k))) ^ 2 ≤
          C₁ s ^ 2 *
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
              ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
  classical
  obtain ⟨Kpure, hKpure_nn, hKpure⟩ :=
    exists_uniform_genuineCurvTracePureR_fiberNormSq_bound (I := I) (M := M) g
  refine ⟨fun s => Real.sqrt ((Module.finrank ℝ E : ℝ) * Kpure s), fun s => Real.sqrt_nonneg _,
    fun s S x n e hn horth => ?_⟩
  set Tr : Fin n → TensorRSSpace 0 s I x := fun a =>
    genuineCurvTraceFixedFrameCurvatureOnly (I := I) g s
      (smoothExtensionTangent (I := I) x (e a)) (smoothOrthoFrame (I := I) g x)
      (fun y : M => S.toSection y) x with hTr
  have hfield : ∀ (w : TangentSpace I x) (m : Fin s → E),
      genuineThirdCurvFieldFibPureR (I := I) (M := M) g s S x e w m =
        ∑ a : Fin n, g.inner x (e a) w •
          Tensor0SSpace.toModel
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Tr a)
              (unitZeroSec (I := I) (M := M) x)) m := by
    intro w m; rw [genuineThirdCurvFieldFibPureR]
  rw [frame_field_energy_eq_sum_trace_fiberNormSq (I := I) (M := M) g s x e hn horth Tr
    (genuineThirdCurvFieldFibPureR (I := I) (M := M) g s S x e) hfield]
  have hCsq : (Real.sqrt ((Module.finrank ℝ E : ℝ) * Kpure s)) ^ 2 =
      (Module.finrank ℝ E : ℝ) * Kpure s :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hKpure_nn s))
  rw [hCsq]
  have hper : ∀ a : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (Tr a) ≤
        Kpure s * riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
    intro a
    have hunit : g.inner x (e a) (e a) = 1 := by rw [horth a a, ite_eq_left rfl]
    exact hKpure s S x (e a) hunit
  calc ∑ a : Fin n, riemannianFiberNormSq (I := I) (M := M) g 0 s x (Tr a)
      ≤ ∑ _a : Fin n, Kpure s * riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x) :=
        Finset.sum_le_sum (fun a _ => hper a)
    _ = (Module.finrank ℝ E : ℝ) * Kpure s *
          riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show (n : ℝ) = (Module.finrank ℝ E : ℝ) from by
          rw [hn]; rfl]
        ring

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RoughLaplacian/MovingFrame/CurvatureTraceFiberEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/MetricTraceIntertwining.lean ======
section

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricTrace2_covDeriv_comm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (x : M) (w : TangentSpace I x) :
    (tensorCov (I := I) g r s).toFun
        (fun y : M => metricTrace2 (I := I) g r s (tensorSecondCovDeriv (I := I) g r s)
          (fun z : M => T.toSection z) y) x w =
      ∑ i : Fin (Module.finrank ℝ E),
        (tensorCov (I := I) g r s).toFun
          (fun y : M => tensorSecondCovDeriv (I := I) g r s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (fun z : M => T.toSection z) y) x w := by
  have hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T.toSection y)) :=
    T.toSection.contMDiff
  rw [show (fun y : M => metricTrace2 (I := I) g r s (tensorSecondCovDeriv (I := I) g r s)
        (fun z : M => T.toSection z) y) =
      (fun y : M => rawTensorConnLap (I := I) g r s (fun z : M => T.toSection z) y) from by
    funext y
    exact (rawTensorConnLap_eq_metricTrace2 (I := I) g r s
      (fun z : M => T.toSection z) y).symm]
  exact covDeriv_rawConnLap_eq_frozenFrameTrace_sum (I := I) g r s hT x w

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricTrace2_covDeriv_comm_map
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (x : M) :
    (tensorCov (I := I) g r s).toFun
        (fun y : M => metricTrace2 (I := I) g r s (tensorSecondCovDeriv (I := I) g r s)
          (fun z : M => T.toSection z) y) x =
      ∑ i : Fin (Module.finrank ℝ E),
        (tensorCov (I := I) g r s).toFun
          (fun y : M => tensorSecondCovDeriv (I := I) g r s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (fun z : M => T.toSection z) y) x := by
  refine ContinuousLinearMap.ext (fun w => ?_)
  rw [sum_apply]
  exact metricTrace2_covDeriv_comm (I := I) g r s T x w

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/MetricTraceIntertwining.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Pointwise/FirstOrder/Bounds.lean ======
section


open DifferentialGeometry.TensorMetric
  (embedRS
    exists_tangent_orthonormalBasisS_with_norm_sum
    fiberNormSqComponent
    fiberNormSqComponent_embedRS
    fiberNormSqComponent_smul
    fiberNormSqComponent_sum
    fiberNormSqSummand
    riemannianFiberNormSq
    riemannianFiberNormSq_add_le
    riemannianFiberNormSq_eq_sum_componentS_sq
    riemannianFiberNormSq_nonneg
    riemannianFiberNormSq_slot0Curry_le_of_frame
    riemannianFiberNormSq_slotSub_le
    riemannianFiberNormSq_sub_le
    riemannianFiberNormSq_succ_eq_sum_slot0Curry_of_frame
    riemannianFiberNormSq_sum_le_card_mul
    slot0Curry
    slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec
    tensor00Scalar
    tensor00Scalar_apply
    tensor0SAsRS_apply
    tensor0SToTensorRS
    toModel_tensorSlotSubstCLM_apply)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
private lemma riemannianFiberNormSq_succ_eq_sum_slot0Curry_smoothOrthoFrame
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (T : TensorRSSpace 0 (s + 1) I x) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x T =
      ∑ a : Fin (Module.finrank ℝ E),
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (slot0Curry (I := I) (M := M) g x s
            (fun a => smoothOrthoFrame (I := I) g x a x) (fun k : Fin 0 => k.elim0) T a) := by
  classical
  set e : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun a => smoothOrthoFrame (I := I) g x a x with he
  have hn : (Module.finrank ℝ E) = Module.finrank ℝ (TangentSpace I x) := rfl
  have horth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := fun i j =>
    smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have hreprS : ∀ S : TensorRSSpace 0 s I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
        ∑ K : Fin 0 → Fin (Module.finrank ℝ E), ∑ J : Fin s → Fin (Module.finrank ℝ E),
          fiberNormSqSummand (I := I) (M := M) g x 0 s S (Module.finrank ℝ E) e K J := fun S =>
    riemannianFiberNormSq_eq_sum_fiberNormSqSummand_of_orthoFrame (I := I) (M := M) g s x S e hn horth
  have hreprSucc : ∀ S : TensorRSSpace 0 (s + 1) I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x S =
        ∑ K : Fin 0 → Fin (Module.finrank ℝ E), ∑ J : Fin (s + 1) → Fin (Module.finrank ℝ E),
          fiberNormSqSummand (I := I) (M := M) g x 0 (s + 1) S (Module.finrank ℝ E) e K J := fun
            S =>
    riemannianFiberNormSq_eq_sum_fiberNormSqSummand_of_orthoFrame (I := I) (M := M) g (s + 1) x S e hn horth
  exact riemannianFiberNormSq_succ_eq_sum_slot0Curry_of_frame (I := I) (M := M) g s x e
    (fun k : Fin 0 => k.elim0) hreprS hreprSucc T

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] in
private lemma tensor0S_eq_of_toModel_eq' {t : ℕ} {x : M} {T T' : Tensor0SSpace t I x}
    (h : ∀ v : Fin t → E, Tensor0SSpace.toModel T v = Tensor0SSpace.toModel T' v) : T = T' :=
  Tensor0SSpace.toModel_injective (ContinuousMultilinearMap.ext h)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
lemma tensor00Scalar_unitZeroSec (x : M) :
    tensor00Scalar (I := I) (M := M) x (unitZeroSec (I := I) (M := M) x) = 1 := by
  rw [tensor00Scalar_apply (I := I) (M := M) x _ (fun k : Fin 0 => k.elim0)]
  rw [show ((unitZeroSec (I := I) (M := M) x) (fun k : Fin 0 => k.elim0) : ℝ) =
      Tensor0SSpace.toModel (unitZeroSec (I := I) (M := M) x) (fun k : Fin 0 => k.elim0) from rfl]
  rw [unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.constOfIsEmpty_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
lemma tensor0S_zero_span (x : M) (τ : Tensor0SSpace 0 I x) :
    τ = tensor00Scalar (I := I) (M := M) x τ • unitZeroSec (I := I) (M := M) x := by
  apply tensor0S_eq_of_toModel_eq' (I := I) (M := M)
  intro v
  rw [show v = (fun k : Fin 0 => k.elim0) from funext (fun k => k.elim0)]
  rw [Tensor0SSpace.toModel_smul, smul_apply]
  rw [show Tensor0SSpace.toModel (unitZeroSec (I := I) (M := M) x)
      (fun k : Fin 0 => k.elim0) = 1 from by
    rw [unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel,
      ContinuousMultilinearMap.constOfIsEmpty_apply]]
  rw [show Tensor0SSpace.toModel τ (fun k : Fin 0 => k.elim0) =
      tensor00Scalar (I := I) (M := M) x τ from
    (tensor00Scalar_apply (I := I) (M := M) x τ (fun k : Fin 0 => k.elim0)).symm]
  rw [smul_eq_mul, mul_one]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
lemma tensor0SAsRS_unit_recover (t : ℕ) (x : M) (W : TensorRSSpace 0 t I x) :
    tensor0SToTensorRS (I := I) (M := M) x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from W)
          (unitZeroSec (I := I) (M := M) x)) = W := by
  apply tensorRSSpace_ext (𝕜 := ℝ) 0 t x
  intro τ
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
        tensor0SToTensorRS (I := I) (M := M) x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from W)
            (unitZeroSec (I := I) (M := M) x))) τ =
      tensor00Scalar (I := I) (M := M) x τ •
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from W)
          (unitZeroSec (I := I) (M := M) x)) from
    tensor0SAsRS_apply (I := I) (M := M) x _ τ]
  conv_rhs => rw [tensor0S_zero_span (I := I) (M := M) x τ]
  rw [ContinuousLinearMap.map_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
lemma tensor0SAsRS_sub (t : ℕ) (x : M) (C D : Tensor0SSpace t I x) :
    tensor0SToTensorRS (I := I) (M := M) x (C - D) =
      tensor0SToTensorRS (I := I) (M := M) x C - tensor0SToTensorRS (I := I) (M := M) x D := by
  have h : (tensor0SToTensorRS (I := I) (M := M) x (C - D) :
        Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x) =
      (tensor0SToTensorRS (I := I) (M := M) x C :
        Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x) -
        (tensor0SToTensorRS (I := I) (M := M) x D :
          Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x) := by
    apply ContinuousLinearMap.ext
    intro τ
    change tensor00Scalar (I := I) (M := M) x τ • (C - D) =
      tensor00Scalar (I := I) (M := M) x τ • C - tensor00Scalar (I := I) (M := M) x τ • D
    apply tensor0S_eq_of_toModel_eq' (I := I) (M := M)
    intro v
    rw [Tensor0SSpace.toModel_smul, Tensor0SSpace.toModel_sub, Tensor0SSpace.toModel_sub,
      Tensor0SSpace.toModel_smul, Tensor0SSpace.toModel_smul]
    simp only [smul_apply, sub_apply,
      smul_eq_mul]
    ring
  exact h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private lemma tensor0SAsRS_add' (t : ℕ) (x : M) (C D : Tensor0SSpace t I x) :
    tensor0SToTensorRS (I := I) (M := M) x (C + D) =
      tensor0SToTensorRS (I := I) (M := M) x C + tensor0SToTensorRS (I := I) (M := M) x D := by
  have h : (tensor0SToTensorRS (I := I) (M := M) x (C + D) :
        Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x) =
      (tensor0SToTensorRS (I := I) (M := M) x C :
        Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x) +
        (tensor0SToTensorRS (I := I) (M := M) x D :
          Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x) := by
    apply ContinuousLinearMap.ext
    intro τ
    change tensor00Scalar (I := I) (M := M) x τ • (C + D) =
      tensor00Scalar (I := I) (M := M) x τ • C + tensor00Scalar (I := I) (M := M) x τ • D
    rw [smul_add]
  exact h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private lemma tensor0SAsRS_sum' {ι : Type*} (s_dummy : Finset ι) (t : ℕ) (x : M)
    (C : ι → Tensor0SSpace t I x) :
    tensor0SToTensorRS (I := I) (M := M) x (∑ i ∈ s_dummy, C i) =
      ∑ i ∈ s_dummy, tensor0SToTensorRS (I := I) (M := M) x (C i) := by
  classical
  induction s_dummy using Finset.induction with
  | empty => simp [tensor0SToTensorRS]
  | insert a t' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      have h : (tensor0SToTensorRS (I := I) (M := M) x (C a + ∑ i ∈ t', C i) :
            Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x) =
          (tensor0SToTensorRS (I := I) (M := M) x (C a) :
            Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x) +
            (tensor0SToTensorRS (I := I) (M := M) x (∑ i ∈ t', C i) :
              Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x) := by
        apply ContinuousLinearMap.ext
        intro τ
        change tensor00Scalar (I := I) (M := M) x τ • (C a + ∑ i ∈ t', C i) =
          tensor00Scalar (I := I) (M := M) x τ • (C a) +
            tensor00Scalar (I := I) (M := M) x τ • (∑ i ∈ t', C i)
        rw [smul_add]
      exact h

omit [CompactSpace M] [I.Boundaryless] in
private lemma frameSum_secondCovDeriv_pair_eq_riemannSec
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) :
    ∑ i : Fin (Module.finrank ℝ E),
        (tensorSecondCovDeriv (I := I) g 0 s
            (fun y : M => (LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) y (X y))
            (smoothOrthoFrame (I := I) g x i) (fun y : M => S.toSection y) x +
          tensorSecondCovDeriv (I := I) g 0 s (smoothOrthoFrame (I := I) g x i)
            (fun y : M => (LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) y (X y))
            (fun y : M => S.toSection y) x) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          (g.inner x
              ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x (X x))
              (smoothOrthoFrame (I := I) g x j x)) •
            riemannSec (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x j)
              (smoothOrthoFrame (I := I) g x i) (fun y : M => S.toSection y) x +
        ∑ i : Fin (Module.finrank ℝ E),
          riemannSec (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
            (fun y : M => (LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) y (X y))
            (fun y : M => S.toSection y) x := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn
  set B : Fin n → Π b : M, TangentSpace I b := fun i => smoothOrthoFrame (I := I) g x i with hB
  set w : Fin n → Π b : M, TangentSpace I b :=
    fun i y => (LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) y (X y) with hw
  set Sf : Π b : M, TensorRSSpace 0 s I b := fun y => S.toSection y with hSf
  set a : Fin n → Fin n → ℝ :=
    fun i j => g.inner x (w i x) (smoothOrthoFrame (I := I) g x j x) with ha
  have hBsm : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, B i b⟩ : TotalSpace E (TangentSpace I))) := fun i =>
    smoothOrthoFrame_smooth (I := I) g x i
  have hwsm : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, w i b⟩ : TotalSpace E (TangentSpace I))) := fun i =>
    covApply_contMDiff (cov := LeviCivita (I := I) g) hX (hBsm i)
  have hBon : ∀ i j : Fin n,
      g.inner x (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x j x) =
        if i = j then (1 : ℝ) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have hric : ∀ i : Fin n,
      tensorSecondCovDeriv (I := I) g 0 s (B i) (w i) Sf x -
          tensorSecondCovDeriv (I := I) g 0 s (w i) (B i) Sf x =
        riemannSec (tensorCov (I := I) g 0 s) (B i) (w i) Sf x := by
    intro i
    exact tensorSecondCovDeriv_antisymm_eq_riemannSec (I := I) g 0 s Sf
      ((hBsm i x).mdifferentiableAt (by simp)) ((hwsm i x).mdifferentiableAt (by simp))
  have hpair : ∀ i : Fin n,
      tensorSecondCovDeriv (I := I) g 0 s (w i) (B i) Sf x +
          tensorSecondCovDeriv (I := I) g 0 s (B i) (w i) Sf x =
        (2 : ℝ) • tensorSecondCovDeriv (I := I) g 0 s (w i) (B i) Sf x +
          riemannSec (tensorCov (I := I) g 0 s) (B i) (w i) Sf x := by
    intro i
    have hr := hric i
    rw [two_smul]
    linear_combination (norm := module) hr
  rw [Finset.sum_congr rfl (fun i _ => hpair i)]
  rw [Finset.sum_add_distrib]
  congr 1
  have hfsh : ∀ i : Fin n,
      tensorSecondCovDeriv (I := I) g 0 s (w i) (B i) Sf x =
        firstSlotHessMap (I := I) g 0 s (B i) Sf x (w i x) :=
    fun i => tensorSecondCovDeriv_eq_firstSlotHessMap (I := I) g 0 s (w i) (B i) Sf x
  have hexp : ∀ i : Fin n,
      w i x = ∑ j : Fin n, a i j • smoothOrthoFrame (I := I) g x j x := by
    intro i
    have := orthonormal_frame_vector_expansion (I := I) g x (w i x)
      (fun j => smoothOrthoFrame (I := I) g x j x) hBon
    simpa [ha] using this
  have hfsh2 : ∀ i : Fin n,
      tensorSecondCovDeriv (I := I) g 0 s (w i) (B i) Sf x =
        ∑ j : Fin n, a i j • firstSlotHessMap (I := I) g 0 s (B i) Sf x
          (smoothOrthoFrame (I := I) g x j x) := by
    intro i
    rw [hfsh i, hexp i, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ContinuousLinearMap.map_smul]
  have hfshread : ∀ i j : Fin n,
      firstSlotHessMap (I := I) g 0 s (B i) Sf x (smoothOrthoFrame (I := I) g x j x) =
        tensorSecondCovDeriv (I := I) g 0 s (B j) (B i) Sf x := by
    intro i j
    rw [tensorSecondCovDeriv_eq_firstSlotHessMap (I := I) g 0 s (B j) (B i) Sf x]
  have hsumT6 : ∑ i : Fin n, tensorSecondCovDeriv (I := I) g 0 s (w i) (B i) Sf x =
      ∑ i : Fin n, ∑ j : Fin n,
        a i j • tensorSecondCovDeriv (I := I) g 0 s (B j) (B i) Sf x := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hfsh2 i]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hfshread i j]
  have hskew : ∀ i j : Fin n, a i j = - a j i := by
    intro i j
    simp only [ha, hw]
    rw [smoothOrthoFrame_cov_skew (I := I) g x i j (X x),
      g.symm x (smoothOrthoFrame (I := I) g x i x) _]
  have hricBB : ∀ i j : Fin n,
      tensorSecondCovDeriv (I := I) g 0 s (B j) (B i) Sf x -
          tensorSecondCovDeriv (I := I) g 0 s (B i) (B j) Sf x =
        riemannSec (tensorCov (I := I) g 0 s) (B j) (B i) Sf x := by
    intro i j
    exact tensorSecondCovDeriv_antisymm_eq_riemannSec (I := I) g 0 s Sf
      ((hBsm j x).mdifferentiableAt (by simp)) ((hBsm i x).mdifferentiableAt (by simp))
  have hkey : (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n,
        a i j • tensorSecondCovDeriv (I := I) g 0 s (B j) (B i) Sf x) =
      ∑ i : Fin n, ∑ j : Fin n,
        a i j • riemannSec (tensorCov (I := I) g 0 s) (B j) (B i) Sf x := by
    have hswap : (∑ i : Fin n, ∑ j : Fin n,
          a i j • tensorSecondCovDeriv (I := I) g 0 s (B i) (B j) Sf x) =
        - ∑ i : Fin n, ∑ j : Fin n,
          a i j • tensorSecondCovDeriv (I := I) g 0 s (B j) (B i) Sf x := by
      have hstep : (∑ i : Fin n, ∑ j : Fin n,
            a i j • tensorSecondCovDeriv (I := I) g 0 s (B i) (B j) Sf x) =
          ∑ i : Fin n, ∑ j : Fin n,
            (- a j i) • tensorSecondCovDeriv (I := I) g 0 s (B i) (B j) Sf x := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hskew i j]
      rw [hstep]
      simp only [neg_smul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    have hdiff : (∑ i : Fin n, ∑ j : Fin n,
          a i j • tensorSecondCovDeriv (I := I) g 0 s (B j) (B i) Sf x) -
        (∑ i : Fin n, ∑ j : Fin n,
          a i j • tensorSecondCovDeriv (I := I) g 0 s (B i) (B j) Sf x) =
        ∑ i : Fin n, ∑ j : Fin n,
          a i j • riemannSec (tensorCov (I := I) g 0 s) (B j) (B i) Sf x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← smul_sub, hricBB i j]
    rw [← hdiff, hswap, two_smul]
    abel
  rw [show (∑ i : Fin n, (2 : ℝ) • tensorSecondCovDeriv (I := I) g 0 s (w i) (B i) Sf x) =
      (2 : ℝ) • ∑ i : Fin n, tensorSecondCovDeriv (I := I) g 0 s (w i) (B i) Sf x from
    (Finset.smul_sum).symm]
  rw [hsumT6, hkey]

omit [NeZero (Module.finrank ℝ E)] in
private lemma covGradBundleEquiv_secondCovDeriv_eq_covGrad_secondCovDerivCc
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {V : Π b : M, TangentSpace I b}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) :
    covGradBundleEquiv (I := I) (M := M) 0 s x
        ((tensorCov (I := I) g 0 s).toFun
          (fun y : M => tensorSecondCovDeriv (I := I) g 0 s V V
            (fun z : M => S.toSection z) y) x) =
      (covGrad (I := I) (M := M) g 0 s (secondCovDerivCc (I := I) (M := M) g s hV S)).toSection
        x := by
  rw [covGrad_toSection_apply (I := I) (M := M) g 0 s
    (secondCovDerivCc (I := I) (M := M) g s hV S) x]
  rfl

private noncomputable def secondCovDerivCommutatorSum
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    (V X : Π b : M, TangentSpace I b) (x : M) : Tensor0SSpace s I x :=
  (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
      riemannSec (tensorCov (I := I) g 0 s) V X
        (covApply (tensorCov (I := I) g 0 s) V (fun y : M => S.toSection y)) x)
      (unitZeroSec (I := I) (M := M) x) +
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
      covApply (tensorCov (I := I) g 0 s) V
        (fun y : M => riemannSec (tensorCov (I := I) g 0 s) V X
          (fun z : M => S.toSection z) y) x)
      (unitZeroSec (I := I) (M := M) x) +
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
      riemannOp (tensorCov (I := I) g 0 s) x
        ((LeviCivita (I := I) g).toFun X x (V x)) (V x) (S.toSection x))
      (unitZeroSec (I := I) (M := M) x) +
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
      riemannOp (tensorCov (I := I) g 0 s) x (X x)
        ((LeviCivita (I := I) g).toFun V x (V x)) (S.toSection x))
      (unitZeroSec (I := I) (M := M) x) -
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
      (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x
        (riemannOp (LeviCivita (I := I) g) x (V x) (X x) (V x)))
      (unitZeroSec (I := I) (M := M) x) -
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
      tensorSecondCovDeriv (I := I) g 0 s
        (fun y : M => (LeviCivita (I := I) g).toFun V y (X y)) V
        (fun y : M => S.toSection y) x)
      (unitZeroSec (I := I) (M := M) x) -
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
      tensorSecondCovDeriv (I := I) g 0 s V
        (fun y : M => (LeviCivita (I := I) g).toFun V y (X y))
        (fun y : M => S.toSection y) x)
      (unitZeroSec (I := I) (M := M) x)

omit [NeZero (Module.finrank ℝ E)] in
private lemma slot0Curry_secondCovDeriv_sub_eq_commutatorSum
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {V X : Π b : M, TangentSpace I b}
    (hVs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I))))
    (hXs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) :
    tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            tensorSecondCovDeriv (I := I) g 0 (s + 1) V V
                (fun y : M => (covGrad (I := I) (M := M) g 0 s S).toSection y) x)
            (unitZeroSec (I := I) (M := M) x)) (X x) -
        tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            (covGrad (I := I) (M := M) g 0 s
              (secondCovDerivCc (I := I) (M := M) g s hVs S)).toSection x)
            (unitZeroSec (I := I) (M := M) x)) (X x) =
      secondCovDerivCommutatorSum (I := I) (M := M) g s S V X x := by
  classical
  apply tensor0S_eq_of_toModel_eq' (I := I) (M := M)
  intro m
  rw [Tensor0SSpace.toModel_sub]
  rw [secondCovDerivCommutatorSum]
  exact secondCovDeriv_covGrad_sub_covGrad_secondCovDeriv_slot0_eq (I := I) g s S hVs hXs x m

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma wrap_carrierSevenInner_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    (V X : Π b : M, TangentSpace I b) (x : M) :
    tensor0SToTensorRS (I := I) (M := M) x
      (secondCovDerivCommutatorSum (I := I) (M := M) g s S V X x) =
      riemannSec (tensorCov (I := I) g 0 s) V X
          (covApply (tensorCov (I := I) g 0 s) V (fun y : M => S.toSection y)) x +
        covApply (tensorCov (I := I) g 0 s) V
          (fun y : M => riemannSec (tensorCov (I := I) g 0 s) V X
            (fun z : M => S.toSection z) y) x +
        riemannOp (tensorCov (I := I) g 0 s) x
          ((LeviCivita (I := I) g).toFun X x (V x)) (V x) (S.toSection x) +
        riemannOp (tensorCov (I := I) g 0 s) x (X x)
          ((LeviCivita (I := I) g).toFun V x (V x)) (S.toSection x) -
        (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x
          (riemannOp (LeviCivita (I := I) g) x (V x) (X x) (V x)) -
        tensorSecondCovDeriv (I := I) g 0 s
          (fun y : M => (LeviCivita (I := I) g).toFun V y (X y)) V
          (fun y : M => S.toSection y) x -
        tensorSecondCovDeriv (I := I) g 0 s V
          (fun y : M => (LeviCivita (I := I) g).toFun V y (X y))
          (fun y : M => S.toSection y) x := by
  rw [secondCovDerivCommutatorSum]
  rw [tensor0SAsRS_sub, tensor0SAsRS_sub, tensor0SAsRS_sub,
    tensor0SAsRS_add', tensor0SAsRS_add', tensor0SAsRS_add']
  rw [tensor0SAsRS_unit_recover, tensor0SAsRS_unit_recover, tensor0SAsRS_unit_recover,
    tensor0SAsRS_unit_recover, tensor0SAsRS_unit_recover, tensor0SAsRS_unit_recover,
    tensor0SAsRS_unit_recover]

private lemma slot0_read_curv_eq_sum_carrier
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {X : Π b : M, TangentSpace I b}
    (hXs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) :
    tensor0SToTensorRS (I := I) (M := M) x
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            (pointwiseTensorCurv (I := I) (M := M) g s S).toSection x)
            (unitZeroSec (I := I) (M := M) x)) (X x)) =
      ∑ i : Fin (Module.finrank ℝ E),
        tensor0SToTensorRS (I := I) (M := M) x
          (secondCovDerivCommutatorSum (I := I) (M := M) g s S
            (smoothOrthoFrame (I := I) g x i) X x) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn
  set D : Fin n → Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x := fun i =>
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      tensorSecondCovDeriv (I := I) g 0 (s + 1) (smoothOrthoFrame (I := I) g x i)
          (smoothOrthoFrame (I := I) g x i)
          (fun y : M => (covGrad (I := I) (M := M) g 0 s S).toSection y) x) -
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (covGrad (I := I) (M := M) g 0 s
        (secondCovDerivCc (I := I) (M := M) g s
          (smoothOrthoFrame_smooth (I := I) g x i) S)).toSection x) with hD
  have hcurv : (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (pointwiseTensorCurv (I := I) (M := M) g s S).toSection x) = ∑ i : Fin n, D i := by
    rw [pointwiseTensorCurv_toSection_eq_frame_sum (I := I) (M := M) g s S x]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hD]
    rw [covGradBundleEquiv_secondCovDeriv_eq_covGrad_secondCovDerivCc (I := I) (M := M) g s S
      (smoothOrthoFrame_smooth (I := I) g x i) x]
  rw [hcurv]
  rw [sum_apply, map_sum, sum_apply,
    tensor0SAsRS_sum']
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hD]
  rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        tensorSecondCovDeriv (I := I) g 0 (s + 1) (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame (I := I) g x i)
            (fun y : M => (covGrad (I := I) (M := M) g 0 s S).toSection y) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g 0 s
            (secondCovDerivCc (I := I) (M := M) g s
              (smoothOrthoFrame_smooth (I := I) g x i) S)).toSection x))
        (unitZeroSec (I := I) (M := M) x) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        tensorSecondCovDeriv (I := I) g 0 (s + 1) (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame (I := I) g x i)
            (fun y : M => (covGrad (I := I) (M := M) g 0 s S).toSection y) x)
        (unitZeroSec (I := I) (M := M) x) -
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (covGrad (I := I) (M := M) g 0 s
          (secondCovDerivCc (I := I) (M := M) g s
            (smoothOrthoFrame_smooth (I := I) g x i) S)).toSection x)
        (unitZeroSec (I := I) (M := M) x) from by
    rw [sub_apply]]
  rw [map_sub, sub_apply]
  congr 1
  exact slot0Curry_secondCovDeriv_sub_eq_commutatorSum (I := I) (M := M) g s S
    (smoothOrthoFrame_smooth (I := I) g x i) hXs x

omit [CompactSpace M] [I.Boundaryless] in
private lemma frameSum_secondCovDeriv_pair_eq_zero
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) :
    ∑ i : Fin (Module.finrank ℝ E),
        (tensorSecondCovDeriv (I := I) g 0 s
            (fun y : M => (LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) y (X y))
            (smoothOrthoFrame (I := I) g x i) (fun y : M => S.toSection y) x +
          tensorSecondCovDeriv (I := I) g 0 s (smoothOrthoFrame (I := I) g x i)
            (fun y : M => (LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) y (X y))
            (fun y : M => S.toSection y) x) = 0 := by
  classical
  rw [frameSum_secondCovDeriv_pair_eq_riemannSec (I := I) (M := M) g s S hX x]
  set n : ℕ := Module.finrank ℝ E with hn
  set B : Fin n → Π b : M, TangentSpace I b := fun i => smoothOrthoFrame (I := I) g x i with hB
  set w : Fin n → Π b : M, TangentSpace I b :=
    fun i y => (LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) y (X y) with hw
  set Sf : Π b : M, TensorRSSpace 0 s I b := fun y => S.toSection y with hSf
  set a : Fin n → Fin n → ℝ :=
    fun i j => g.inner x (w i x) (smoothOrthoFrame (I := I) g x j x) with ha
  have hBsm : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, B i b⟩ : TotalSpace E (TangentSpace I))) := fun i =>
    smoothOrthoFrame_smooth (I := I) g x i
  have hwsm : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, w i b⟩ : TotalSpace E (TangentSpace I))) := fun i =>
    covApply_contMDiff (cov := LeviCivita (I := I) g) hX (hBsm i)
  have hBon : ∀ i j : Fin n,
      g.inner x (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x j x) =
        if i = j then (1 : ℝ) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have hexp : ∀ i : Fin n, w i x = ∑ j : Fin n, a i j • B j x := by
    intro i
    have := orthonormal_frame_vector_expansion (I := I) g x (w i x)
      (fun j => smoothOrthoFrame (I := I) g x j x) hBon
    simpa [ha, hB] using this
  have hsec_to_op : ∀ Y : Π b : M, TangentSpace I b,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => (⟨b, Y b⟩ : TotalSpace E (TangentSpace I))) →
      ∀ i : Fin n, riemannSec (tensorCov (I := I) g 0 s) (B i) Y Sf x =
        riemannOp (tensorCov (I := I) g 0 s) x (B i x) (Y x) (Sf x) := by
    intro Y hY i
    exact riemannSec_eq_riemannOp_smooth (cov := tensorCov (I := I) g 0 s)
      (hBsm i) hY S.toSection.contMDiff
  have hfirst : (∑ i : Fin n, ∑ j : Fin n,
        a i j • riemannSec (tensorCov (I := I) g 0 s) (B j) (B i) Sf x) =
      ∑ i : Fin n, ∑ j : Fin n,
        a i j • riemannOp (tensorCov (I := I) g 0 s) x (B j x) (B i x) (Sf x) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
      rw [hsec_to_op (B i) (hBsm i) j]))
  have hsecond : (∑ i : Fin n,
        riemannSec (tensorCov (I := I) g 0 s) (B i) (w i) Sf x) =
      ∑ i : Fin n, ∑ j : Fin n,
        a i j • riemannOp (tensorCov (I := I) g 0 s) x (B i x) (B j x) (Sf x) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hsec_to_op (w i) (hwsm i) i, hexp i]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ContinuousLinearMap.map_smul, smul_apply]
  rw [hfirst, hsecond]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [riemannOp_swap (cov := tensorCov (I := I) g 0 s) x (B i x) (B j x)]
  rw [smul_neg]
  abel

lemma slot0_read_curv_eq_frameFree
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {X : Π b : M, TangentSpace I b}
    (hXs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) :
    tensor0SToTensorRS (I := I) (M := M) x
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            (pointwiseTensorCurv (I := I) (M := M) g s S).toSection x)
            (unitZeroSec (I := I) (M := M) x)) (X x)) =
      ∑ i : Fin (Module.finrank ℝ E),
          nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) X
            (fun y : M => S.toSection y) x +
        (2 : ℝ) • ∑ i : Fin (Module.finrank ℝ E),
          riemannSec (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i) X
            (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
              (fun y : M => S.toSection y)) x -
        ∑ i : Fin (Module.finrank ℝ E),
          (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x
            (riemannOp (LeviCivita (I := I) g) x (smoothOrthoFrame (I := I) g x i x) (X x)
              (smoothOrthoFrame (I := I) g x i x)) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn
  set B : Fin n → Π b : M, TangentSpace I b := fun i => smoothOrthoFrame (I := I) g x i with hB
  set Sf : Π b : M, TensorRSSpace 0 s I b := fun y => S.toSection y with hSf
  have hBsm : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, B i b⟩ : TotalSpace E (TangentSpace I))) := fun i =>
    smoothOrthoFrame_smooth (I := I) g x i
  have hBBsm : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, covApply (LeviCivita (I := I) g) (B i) (B i) b⟩
        : TotalSpace E (TangentSpace I))) := fun i =>
    covApply_contMDiff (cov := LeviCivita (I := I) g) (hBsm i) (hBsm i)
  have hBXsm : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, covApply (LeviCivita (I := I) g) (B i) X b⟩
        : TotalSpace E (TangentSpace I))) := fun i =>
    covApply_contMDiff (cov := LeviCivita (I := I) g) (hBsm i) hXs
  have hper : ∀ i : Fin n,
      tensor0SToTensorRS (I := I) (M := M) x
        (secondCovDerivCommutatorSum (I := I) (M := M) g s S (B i) X x) =
        nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s) (B i) (B i) X Sf x +
          (2 : ℝ) • riemannSec (tensorCov (I := I) g 0 s) (B i) X
            (covApply (tensorCov (I := I) g 0 s) (B i) Sf) x -
          (tensorCov (I := I) g 0 s).toFun Sf x
            (riemannOp (LeviCivita (I := I) g) x (B i x) (X x) (B i x)) -
          (tensorSecondCovDeriv (I := I) g 0 s
              (fun y : M => (LeviCivita (I := I) g).toFun (B i) y (X y)) (B i) Sf x +
            tensorSecondCovDeriv (I := I) g 0 s (B i)
              (fun y : M => (LeviCivita (I := I) g).toFun (B i) y (X y)) Sf x) := by
    intro i
    rw [wrap_carrierSevenInner_eq (I := I) (M := M) g s S (B i) X x]
    have hC2eq : covApply (tensorCov (I := I) g 0 s) (B i)
        (fun y : M => riemannSec (tensorCov (I := I) g 0 s) (B i) X Sf y) x =
        nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s) (B i) (B i) X Sf x +
          riemannSec (tensorCov (I := I) g 0 s)
            (covApply (LeviCivita (I := I) g) (B i) (B i)) X Sf x +
          riemannSec (tensorCov (I := I) g 0 s) (B i)
            (covApply (LeviCivita (I := I) g) (B i) X) Sf x +
          riemannSec (tensorCov (I := I) g 0 s) (B i) X
            (covApply (tensorCov (I := I) g 0 s) (B i) Sf) x := by
      have hdef := nablaTensorCurvSec_def (I := I) g (tensorCov (I := I) g 0 s) (B i) (B i) X Sf x
      have hC2_unfold : covApply (tensorCov (I := I) g 0 s) (B i)
          (fun y : M => riemannSec (tensorCov (I := I) g 0 s) (B i) X Sf y) x =
          (tensorCov (I := I) g 0 s).toFun
            (fun b => riemannSec (tensorCov (I := I) g 0 s) (B i) X Sf b) x (B i x) := rfl
      rw [hC2_unfold]
      rw [hdef]
      abel
    rw [hC2eq]
    have hC3op : riemannOp (tensorCov (I := I) g 0 s) x
          ((LeviCivita (I := I) g).toFun X x (B i x)) (B i x) (Sf x) =
        -riemannSec (tensorCov (I := I) g 0 s) (B i)
          (covApply (LeviCivita (I := I) g) (B i) X) Sf x := by
      rw [riemannSec_eq_riemannOp_tensorCov (I := I) g 0 s (hBsm i) (hBXsm i) S.toSection.contMDiff]
      rw [riemannOp_swap (cov := tensorCov (I := I) g 0 s) x (B i x)
        ((covApply (LeviCivita (I := I) g) (B i) X) x), neg_neg]
      rfl
    have hC4op : riemannOp (tensorCov (I := I) g 0 s) x (X x)
          ((LeviCivita (I := I) g).toFun (B i) x (B i x)) (Sf x) =
        -riemannSec (tensorCov (I := I) g 0 s)
          (covApply (LeviCivita (I := I) g) (B i) (B i)) X Sf x := by
      rw [riemannSec_eq_riemannOp_tensorCov (I := I) g 0 s (hBBsm i) hXs S.toSection.contMDiff]
      rw [riemannOp_swap (cov := tensorCov (I := I) g 0 s) x
        ((covApply (LeviCivita (I := I) g) (B i) (B i)) x) (X x), neg_neg]
      rfl
    rw [hC3op, hC4op, two_smul]
    abel
  rw [slot0_read_curv_eq_sum_carrier (I := I) (M := M) g s S hXs x]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hper i)]
  have hC6C7 := frameSum_secondCovDeriv_pair_eq_zero (I := I) (M := M) g s S hXs x
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show (∑ i : Fin n,
        (tensorSecondCovDeriv (I := I) g 0 s
            (fun y : M => (LeviCivita (I := I) g).toFun (B i) y (X y)) (B i) Sf x +
          tensorSecondCovDeriv (I := I) g 0 s (B i)
            (fun y : M => (LeviCivita (I := I) g).toFun (B i) y (X y)) Sf x)) = 0 from hC6C7]
  rw [Finset.smul_sum]
  abel

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
private lemma fiberNormSqComponent_eq_eval_unitEval
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) (T : TensorRSSpace 0 s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n) (J : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g x 0 s T n e K₀ J =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T)
          (unitZeroSec (I := I) (M := M) x))
        (fun k => e (J k)) := by
  rw [fiberNormSqComponent]
  have hscal : (tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 0 x).symm
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
          (fun k => g.inner x (e (K₀ k)))) =
      unitZeroSec (I := I) (M := M) x := by
    apply Tensor0SSpace.toModel_injective
    apply ContinuousMultilinearMap.ext
    intro m
    have hL : Tensor0SSpace.toModel
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 0 x).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
            (fun k => g.inner x (e (K₀ k))))) m = 1 := by
      rw [Tensor0SSpace.toModel_apply_model_vector]
      change (tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 0 x
          ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) 0 x).symm
            ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
              (fun k => g.inner x (e (K₀ k))))))
          (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)) = 1
      rw [ContinuousLinearEquiv.apply_symm_apply]
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebra_apply]
      simp
    have hR : Tensor0SSpace.toModel (unitZeroSec (I := I) (M := M) x) m = 1 := by
      rw [unitZeroSec_apply, Tensor0SSpace.toModel_ofModel,
        ContinuousMultilinearMap.constOfIsEmpty_apply]
    rw [hL, hR]
  rw [hscal]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
private lemma riemannianFiberNormSq_eq_embedRS_unitEval
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) (T : TensorRSSpace 0 s I x) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x T =
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (embedRS (I := I) (M := M) x s
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T)
            (unitZeroSec (I := I) (M := M) x))) := by
  classical
  obtain ⟨n, e, _bse, _hn, _hbse, _horth, _hpars, _hexpand, hreprS⟩ :=
    exists_tangent_orthonormalBasisS_with_norm_sum (I := I) (M := M) g s x
  set K₀ : Fin 0 → Fin n := fun k => k.elim0 with hK₀
  rw [riemannianFiberNormSq_eq_sum_componentS_sq (I := I) (M := M) g x s e hreprS T K₀]
  rw [riemannianFiberNormSq_eq_sum_componentS_sq (I := I) (M := M) g x s e hreprS
    (embedRS (I := I) (M := M) x s
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T)
        (unitZeroSec (I := I) (M := M) x))) K₀]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [fiberNormSqComponent_eq_eval_unitEval (I := I) (M := M) g x s T e K₀ J]
  rw [fiberNormSqComponent_embedRS (I := I) (M := M) g x s
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T)
      (unitZeroSec (I := I) (M := M) x)) e K₀ J]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma riemannSec_tensorRSCov_unitEval
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (τ : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, (fun y : M => TensorRSSpace 0 s I y)⟯) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        riemannSec (tensorCov (I := I) g 0 s)
          (fun b => X b) (fun b => W b) (fun b => τ b) x)
        (unitZeroSec (I := I) (M := M) x) =
      riemannSec (Tensor0SNabla.tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
        (fun b => X b) (fun b => W b)
        (fun b => (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace s I b from τ b)
          (unitZeroSec (I := I) (M := M) b)) x := by
  classical
  apply Tensor0SBundle.Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro u
  have hkey := riemannSec_tensorCov_apply_eval (I := I) (M := M) g 0 s X W τ
    (unitZeroSec (I := I) (M := M)) x u
  have hzero : riemannSec (Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g))
      (fun b => X b) (fun b => W b)
      (fun b => unitZeroSec (I := I) (M := M) b) x = 0 :=
    riemannSec_tensor0SCov_zero_eq_zero (I := I) g X W
      (fun b => unitZeroSec (I := I) (M := M) b) unitZeroSec.contMDiff x
  rw [hzero, map_zero] at hkey
  have hzeromodel : Tensor0SSpace.toModel (0 : Tensor0SSpace s I x) u = 0 := by simp
  rw [hzeromodel, sub_zero] at hkey
  exact hkey

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma riemannSecRS_contMDiff
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    {X Y : Π b : M, TangentSpace I b} {τ : Π b : M, TensorRSSpace 0 s I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hτ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y (τ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y
        (riemannSec (tensorCov (I := I) g 0 s) X Y τ y)) := by
  have hbr : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (VectorField.mlieBracket I X Y)) :=
    mlieBracket_contMDiff (I := I) hX hY
  have h1 : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y
        (covApply (tensorCov (I := I) g 0 s) X
          (covApply (tensorCov (I := I) g 0 s) Y τ) y)) :=
    covApplyRS_contMDiff (I := I) g 0 s (covApplyRS_contMDiff (I := I) g 0 s hτ hY) hX
  have h2 : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y
        (covApply (tensorCov (I := I) g 0 s) Y
          (covApply (tensorCov (I := I) g 0 s) X τ) y)) :=
    covApplyRS_contMDiff (I := I) g 0 s (covApplyRS_contMDiff (I := I) g 0 s hτ hX) hY
  have h3 : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y
        (covApply (tensorCov (I := I) g 0 s) (VectorField.mlieBracket I X Y) τ y)) :=
    covApplyRS_contMDiff (I := I) g 0 s hτ hbr
  have hresult := (h1.sub_section h2).sub_section h3
  refine hresult.congr ?_
  intro b
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma nablaTensorCurvSec_tensorRSCov_unitEval
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (τ : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, (fun y : M => TensorRSSpace 0 s I y)⟯) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
          (fun b => X b) (fun b => Y b) (fun b => Z b) (fun b => τ b) x)
        (unitZeroSec (I := I) (M := M) x) =
      nablaTensor0SCurv (I := I) g s X Y Z
        (fun b => (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace s I b from τ b)
          (unitZeroSec (I := I) (M := M) b)) x := by
  classical
  set A : Π b : M, Tensor0SSpace s I b :=
    fun b => (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace s I b from τ b)
      (unitZeroSec (I := I) (M := M) b) with hA
  have hCovXY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (covApply (LeviCivita (I := I) g)
      (fun b => X b) (fun b => Y b))) :=
    covApply_contMDiff (cov := LeviCivita (I := I) g) X.contMDiff Y.contMDiff
  have hCovXZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (covApply (LeviCivita (I := I) g)
      (fun b => X b) (fun b => Z b))) :=
    covApply_contMDiff (cov := LeviCivita (I := I) g) X.contMDiff Z.contMDiff
  set covXY : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (covApply (LeviCivita (I := I) g) (fun b => X b) (fun b => Y b)) hCovXY
    with hCovXY_def
  set covXZ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (covApply (LeviCivita (I := I) g) (fun b => X b) (fun b => Z b)) hCovXZ
    with hCovXZ_def
  have hcovτ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y
        (covApply (tensorCov (I := I) g 0 s) (fun b => X b) (fun b => τ b) y)) :=
    covApplyRS_contMDiff (I := I) g 0 s τ.contMDiff X.contMDiff
  set covτ : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, (fun y : M => TensorRSSpace 0 s I y)⟯ :=
    ContMDiffSection.mk (covApply (tensorCov (I := I) g 0 s) (fun b => X b) (fun b => τ b)) hcovτ
    with hcovτ_def
  have hRsec : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y
        (riemannSec (tensorCov (I := I) g 0 s)
          (fun b' => Y b') (fun b' => Z b') (fun b' => τ b') y)) :=
    riemannSecRS_contMDiff (I := I) g s Y.contMDiff Z.contMDiff τ.contMDiff
  set Rsec : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, (fun y : M => TensorRSSpace 0 s I y)⟯ :=
    ContMDiffSection.mk (fun b => riemannSec (tensorCov (I := I) g 0 s)
      (fun b' => Y b') (fun b' => Z b') (fun b' => τ b') b) hRsec with hRsec_def
  rw [nablaTensorCurvSec_def, nablaTensor0SCurv_def]
  rw [sub_apply, sub_apply, sub_apply]
  refine congrArg₂ HSub.hSub (congrArg₂ HSub.hSub (congrArg₂ HSub.hSub ?_ ?_) ?_) ?_
  · have h1 := covDeriv_unit_eval_eq (I := I) (M := M) g s Rsec x (X x)
    have hRsec_app : ∀ b, Rsec b = riemannSec (tensorCov (I := I) g 0 s)
        (fun b' => Y b') (fun b' => Z b') (fun b' => τ b') b := fun b => rfl
    simp only [hRsec_app] at h1
    rw [h1]
    have hsec_eq : (fun b => (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace s I b from
          riemannSec (tensorCov (I := I) g 0 s)
            (fun b' => Y b') (fun b' => Z b') (fun b' => τ b') b)
          (unitZeroSec (I := I) (M := M) b)) =
        (fun b => riemannSec
          (Tensor0SNabla.tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
          (fun b' => Y b') (fun b' => Z b')
          (fun b' => (show Tensor0SSpace 0 I b' →L[ℝ] Tensor0SSpace s I b' from τ b')
            (unitZeroSec (I := I) (M := M) b')) b) := by
      funext b
      exact riemannSec_tensorRSCov_unitEval (I := I) (M := M) g s Y Z τ b
    rw [hsec_eq]
  · have h2 := riemannSec_tensorRSCov_unitEval (I := I) (M := M) g s covXY Z τ x
    have hCovXY_app : ∀ b, covXY b = covApply (LeviCivita (I := I) g)
        (fun b' => X b') (fun b' => Y b') b := fun b => rfl
    simp only [hCovXY_app] at h2
    exact h2
  · have h3 := riemannSec_tensorRSCov_unitEval (I := I) (M := M) g s Y covXZ τ x
    have hCovXZ_app : ∀ b, covXZ b = covApply (LeviCivita (I := I) g)
        (fun b' => X b') (fun b' => Z b') b := fun b => rfl
    simp only [hCovXZ_app] at h3
    exact h3
  · have h4 := riemannSec_tensorRSCov_unitEval (I := I) (M := M) g s Y Z covτ x
    have hcovτ_app : ∀ b, covτ b = covApply (tensorCov (I := I) g 0 s)
        (fun b' => X b') (fun b' => τ b') b := fun b => rfl
    simp only [hcovτ_app] at h4
    rw [h4]
    congr 1
    rw [covApply_unit_eval_eq (I := I) (M := M) g s τ (fun b => X b)]

private theorem exists_frameSummed_nablaTensorCurvSec_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) :
    ∃ Cd : ℕ → ℝ, (∀ s, 0 ≤ Cd s) ∧
      ∀ (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M) (a : Fin (Module.finrank ℝ E)),
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (∑ i : Fin (Module.finrank ℝ E),
              nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
                (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
                (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x) ≤
          Cd s * riemannianFiberNormSq (I := I) (M := M) g 0 s x (S.toSection x) := by
  classical
  obtain ⟨Kw, hKw_nn, hKw⟩ :=
    exists_uniform_nablaCurvSec_LeviCivita_gNorm_bound (I := I) (M := M) g
  refine ⟨fun s => (s : ℝ) ^ 2 * Kw, fun s => by positivity, fun s S x a => ?_⟩
  set B : Fin (Module.finrank ℝ E) →
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun i =>
    ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
      (smoothOrthoFrame_smooth (I := I) g x i) with hB
  set Ba : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
      (smoothOrthoFrame_smooth (I := I) g x a) with hBa
  set A : Π b : M, Tensor0SSpace s I b := fun b =>
    (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace s I b from S.toSection b)
      (unitZeroSec (I := I) (M := M) b) with hA
  set W : TangentSpace I x →L[ℝ] TangentSpace I x :=
    nablaBaseSlotCurvFrameSumCLM (I := I) g B Ba x with hW
  set V : TensorRSSpace 0 s I x := ∑ i : Fin (Module.finrank ℝ E),
    nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
      (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
      (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x with hV
  have hVunit : (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from V)
      (unitZeroSec (I := I) (M := M) x) =
      (- ∑ k : Fin s,
        tensorSlotSubstCLM (I := I) s x (tangentSlotCLM (I := I) s k W) (A x)) := by
    rw [hV]
    rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          ∑ i : Fin (Module.finrank ℝ E),
            nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
              (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x) =
        ∑ i : Fin (Module.finrank ℝ E),
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
              (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x) from rfl]
    rw [sum_apply]
    have hper : ∀ i : Fin (Module.finrank ℝ E),
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x)
          (unitZeroSec (I := I) (M := M) x) =
        nablaTensor0SCurv (I := I) g s (B i) (B i) Ba A x := fun i =>
      nablaTensorCurvSec_tensorRSCov_unitEval (I := I) (M := M) g s (B i) (B i) Ba S.toSection x
    rw [Finset.sum_congr rfl (fun i _ => hper i)]
    apply Tensor0SBundle.Tensor0SSpace.toModel_injective
    apply ContinuousMultilinearMap.ext
    intro u
    let uT : Fin s → TangentSpace I x :=
      fun k => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u k)
    change Tensor0SSpace.eval (∑ i : Fin (Module.finrank ℝ E),
        nablaTensor0SCurv (I := I) g s (B i) (B i) Ba A x) uT =
      Tensor0SSpace.eval
        (- ∑ k : Fin s, tensorSlotSubstCLM (I := I) s x
          (tangentSlotCLM (I := I) s k W) (A x)) uT
    rw [Tensor0SSpace.eval_sum]
    rw [frame_sum_nablaTensor0SCurv_diag_baseSlot_eval (I := I) g s Ba A
      (contMDiff_unitEvalSection (I := I) (M := M) g s S) x uT]
    have hWuk : ∀ w : TangentSpace I x,
        (∑ i : Fin (Module.finrank ℝ E),
          nablaBaseSlotCurv (I := I) g
            (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame_smooth (I := I) g x i))
            (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame_smooth (I := I) g x i)) Ba x w) = W w := by
      intro w
      rw [hW, nablaBaseSlotCurvFrameSumCLM_apply]
    simp_rw [hWuk]
    rw [Tensor0SSpace.eval_neg]
    refine congrArg Neg.neg ?_
    rw [Tensor0SSpace.eval_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [toModel_tensorSlotSubstCLM_apply (I := I) s x k W (A x) uT]
  rw [riemannianFiberNormSq_eq_embedRS_unitEval (I := I) (M := M) g x s V]
  rw [hVunit]
  have hSrhs : riemannianFiberNormSq (I := I) (M := M) g 0 s x (S.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (embedRS (I := I) (M := M) x s (A x)) := by
    rw [riemannianFiberNormSq_eq_embedRS_unitEval (I := I) (M := M) g x s (S.toSection x)]
  rw [hSrhs]
  exact riemannianFiberNormSq_slotSub_le (I := I) (M := M) g x s (A x) W Kw hKw_nn
    (fun u => hKw x a u)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] in
private lemma metric_inner_self_nonneg' (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0]; simp
  · exact (g.pos x v hv0).le

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private lemma riemannianFiberNormSq_tensorCovDerivAt_frame_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K₀ : Fin 0 → Fin n)
    (hreprS : ∀ U : TensorRSSpace 0 s I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x U =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 s U n e K J)
    (hreprSucc : ∀ U : TensorRSSpace 0 (s + 1) I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x U =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin (s + 1) → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 (s + 1) U n e K J)
    (j : Fin n) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        ((tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x (e j)) ≤
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
        ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
  classical
  have hslice : slot0Curry (I := I) (M := M) g x s e K₀
        ((covGrad (I := I) (M := M) g 0 s S).toSection x) j =
      (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x (e j) := by
    rw [slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec (I := I) (M := M) g x s e K₀
      ((covGrad (I := I) (M := M) g 0 s S).toSection x) j]
    rw [curry_covGrad_unit_eval (I := I) (M := M) g s S x (e j)]
    rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g 0 s S x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (e j)))
          (unitZeroSec (I := I) (M := M) x) =
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x (e j))
          (unitZeroSec (I := I) (M := M) x) from rfl]
    exact tensor0SAsRS_unit_recover (I := I) (M := M) s x
      ((tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x (e j))
  rw [← hslice]
  exact riemannianFiberNormSq_slot0Curry_le_of_frame (I := I) (M := M) g s x e K₀
    hreprS hreprSucc ((covGrad (I := I) (M := M) g 0 s S).toSection x) j

omit [CompactSpace M] in
private lemma riemannianFiberNormSq_tensorCovDerivAt_direction_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    (w : TangentSpace I x) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        ((tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x w) ≤
      (Module.finrank ℝ E : ℝ) * g.inner x w w *
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
  classical
  obtain ⟨n, e, _bse, hn, _hbse, horth, hpars, hexpand, hreprS⟩ :=
    exists_tangent_orthonormalBasisS_with_norm_sum (I := I) (M := M) g s x
  obtain ⟨n', e', _bse', hn', _hbse', _horth', _hpars', _hexpand', hreprSucc'⟩ :=
    exists_tangent_orthonormalBasisS_with_norm_sum (I := I) (M := M) g (s + 1) x
  have hreprSucc : ∀ U : TensorRSSpace 0 (s + 1) I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x U =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin (s + 1) → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 (s + 1) U n e K J := fun U =>
    riemannianFiberNormSq_eq_sum_fiberNormSqSummand_of_orthoFrame (I := I) (M := M) g (s + 1) x U e hn horth
  set K₀ : Fin 0 → Fin n := fun k => k.elim0 with hK₀
  set grad : ℝ := riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
    ((covGrad (I := I) (M := M) g 0 s S).toSection x) with hgrad
  have hgrad_nn : 0 ≤ grad := riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + 1) x _
  set Tj : Fin n → TensorRSSpace 0 s I x := fun j =>
    (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x (e j) with hTj
  have hTw : (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x w =
      ∑ j : Fin n, g.inner x (e j) w • Tj j := by
    conv_lhs => rw [hexpand w]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ContinuousLinearMap.map_smul, hTj]
  rw [riemannianFiberNormSq_eq_sum_componentS_sq (I := I) (M := M) g x s e hreprS _ K₀]
  rw [hTw]
  have hcomp : ∀ J : Fin s → Fin n,
      fiberNormSqComponent (I := I) (M := M) g x 0 s
          (∑ j : Fin n, g.inner x (e j) w • Tj j) n e K₀ J =
        ∑ j : Fin n, g.inner x (e j) w *
          fiberNormSqComponent (I := I) (M := M) g x 0 s (Tj j) n e K₀ J := by
    intro J
    rw [fiberNormSqComponent_sum (I := I) (M := M) g x 0 s Finset.univ
      (fun j => g.inner x (e j) w • Tj j) n e K₀ J]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [fiberNormSqComponent_smul (I := I) (M := M) g x 0 s (g.inner x (e j) w) (Tj j) n e K₀ J]
  have hCS : ∀ J : Fin s → Fin n,
      (fiberNormSqComponent (I := I) (M := M) g x 0 s
          (∑ j : Fin n, g.inner x (e j) w • Tj j) n e K₀ J) ^ 2 ≤
        g.inner x w w *
          ∑ j : Fin n, (fiberNormSqComponent (I := I) (M := M) g x 0 s (Tj j) n e K₀ J) ^ 2 := by
    intro J
    rw [hcomp J]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin n))
      (fun j => g.inner x (e j) w)
      (fun j => fiberNormSqComponent (I := I) (M := M) g x 0 s (Tj j) n e K₀ J)
    calc (∑ j : Fin n, g.inner x (e j) w *
            fiberNormSqComponent (I := I) (M := M) g x 0 s (Tj j) n e K₀ J) ^ 2
        ≤ (∑ j : Fin n, g.inner x (e j) w ^ 2) *
            ∑ j : Fin n, fiberNormSqComponent (I := I) (M := M) g x 0 s (Tj j) n e K₀ J ^ 2 := hcs
      _ = g.inner x w w *
            ∑ j : Fin n, (fiberNormSqComponent (I := I) (M := M) g x 0 s (Tj j) n e K₀ J) ^ 2 := by
            rw [hpars w]
  calc (∑ J : Fin s → Fin n,
          (fiberNormSqComponent (I := I) (M := M) g x 0 s
            (∑ j : Fin n, g.inner x (e j) w • Tj j) n e K₀ J) ^ 2)
      ≤ ∑ J : Fin s → Fin n, g.inner x w w *
          ∑ j : Fin n, (fiberNormSqComponent (I := I) (M := M) g x 0 s (Tj j) n e K₀ J) ^ 2 :=
        Finset.sum_le_sum (fun J _ => hCS J)
    _ = g.inner x w w *
          ∑ j : Fin n, riemannianFiberNormSq (I := I) (M := M) g 0 s x (Tj j) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [riemannianFiberNormSq_eq_sum_componentS_sq (I := I) (M := M) g x s e hreprS (Tj j) K₀]
    _ ≤ g.inner x w w * ∑ _j : Fin n, grad := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ?_))
          (metric_inner_self_nonneg' (I := I) (M := M) g x w)
        rw [hTj]
        exact riemannianFiberNormSq_tensorCovDerivAt_frame_le (I := I) (M := M) g s S x e K₀ hreprS
          hreprSucc j
    _ = (Module.finrank ℝ E : ℝ) * g.inner x w w * grad := by
        have hnE : (n : ℝ) = (Module.finrank ℝ E : ℝ) := by
          rw [hn]; rfl
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hnE]
        ring

private theorem exists_frameSummed_curvDirCovDeriv_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) :
    ∃ Cc : ℕ → ℝ, (∀ s, 0 ≤ Cc s) ∧
      ∀ (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M) (a : Fin (Module.finrank ℝ E)),
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (∑ i : Fin (Module.finrank ℝ E),
              (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x
                (riemannOp (LeviCivita (I := I) g) x (smoothOrthoFrame (I := I) g x i x)
                  (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x i x))) ≤
          Cc s * riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
  classical
  obtain ⟨Kbase, hKbase_nn, hKbase⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) g
  set n : ℕ := Module.finrank ℝ E with hn
  refine ⟨fun _ => (n : ℝ) * ((n : ℝ) * (n : ℝ) * Kbase),
    fun _ => by positivity, fun s S x a => ?_⟩
  set grad : ℝ := riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
    ((covGrad (I := I) (M := M) g 0 s S).toSection x) with hgrad
  have hgrad_nn : 0 ≤ grad := riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + 1) x _
  set w : Fin n → TangentSpace I x := fun i =>
    riemannOp (LeviCivita (I := I) g) x (smoothOrthoFrame (I := I) g x i x)
      (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x i x) with hw
  set F : Fin n → TensorRSSpace 0 s I x := fun i =>
    (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x (w i) with hF
  have hgB : ∀ i : Fin n, g.inner x (smoothOrthoFrame (I := I) g x i x)
      (smoothOrthoFrame (I := I) g x i x) = 1 := by
    intro i
    have := smoothOrthoFrame_orthonormal_at_center (I := I) g x i i; rwa [ite_eq_left rfl] at this
  have hga : g.inner x (smoothOrthoFrame (I := I) g x a x)
      (smoothOrthoFrame (I := I) g x a x) = 1 := by
    have := smoothOrthoFrame_orthonormal_at_center (I := I) g x a a; rwa [ite_eq_left rfl] at this
  have hw_bd : ∀ i : Fin n, g.inner x (w i) (w i) ≤ Kbase := by
    intro i
    have h := hKbase x (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x a x)
      (smoothOrthoFrame (I := I) g x i x)
    rw [hgB i, hga, mul_one, mul_one, mul_one] at h
    rw [hw]
    exact h
  have hper : ∀ i : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (F i) ≤ (n : ℝ) * Kbase * grad := by
    intro i
    rw [hF]
    refine le_trans (riemannianFiberNormSq_tensorCovDerivAt_direction_le (I := I) (M := M) g s S x
      (w i)) ?_
    rw [← hn]
    have hwi_nn : 0 ≤ g.inner x (w i) (w i) := metric_inner_self_nonneg' (I := I) (M := M) g x (w i)
    have hstep : (n : ℝ) * g.inner x (w i) (w i) * grad ≤ (n : ℝ) * Kbase * grad := by
      have hle : (n : ℝ) * g.inner x (w i) (w i) ≤ (n : ℝ) * Kbase :=
        mul_le_mul_of_nonneg_left (hw_bd i) (Nat.cast_nonneg n)
      exact mul_le_mul_of_nonneg_right hle hgrad_nn
    exact hstep
  calc riemannianFiberNormSq (I := I) (M := M) g 0 s x (∑ i : Fin n, F i)
      ≤ (n : ℝ) * ∑ i : Fin n, riemannianFiberNormSq (I := I) (M := M) g 0 s x (F i) := by
        have := riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g 0 s x
          (Finset.univ : Finset (Fin n)) F
        rwa [Finset.card_univ, Fintype.card_fin] at this
    _ ≤ (n : ℝ) * ∑ _i : Fin n, ((n : ℝ) * Kbase * grad) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hper i)) (Nat.cast_nonneg n)
    _ = (n : ℝ) * ((n : ℝ) * (n : ℝ) * Kbase) * grad := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [CompactSpace M] [I.Boundaryless] in
private lemma frameSummed_riemannSec_eq_genuineCurvTraceFixedFramePureR
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    (a : Fin (Module.finrank ℝ E)) :
    (∑ i : Fin (Module.finrank ℝ E),
        riemannSec (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
          (smoothOrthoFrame (I := I) g x a)
          (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
            (fun y : M => S.toSection y)) x) =
      genuineCurvTraceFixedFrameCurvatureOnly (I := I) g s
        (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g x a x))
        (smoothOrthoFrame (I := I) g x) (fun y : M => S.toSection y) x := by
  classical
  rw [genuineCurvTraceFixedFramePureR_def (I := I) g s
    (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g x a x))
    (smoothOrthoFrame (I := I) g x) (fun y : M => S.toSection y) x]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hcov_sm : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) y
        (covApply (tensorCov (I := I) g 0 s)
          (smoothOrthoFrame (I := I) g x i) (fun y : M => S.toSection y) y)) :=
    covApplyRS_contMDiff (I := I) g 0 s S.toSection.contMDiff
      (smoothOrthoFrame_smooth (I := I) g x i)
  rw [riemannSec_eq_riemannOp_tensorCov (I := I) g 0 s (smoothOrthoFrame_smooth (I := I) g x i)
    (smoothOrthoFrame_smooth (I := I) g x a) hcov_sm]
  rw [riemannSec_eq_riemannOp_tensorCov (I := I) g 0 s (smoothOrthoFrame_smooth (I := I) g x i)
    (smoothExtensionTangent_contMDiff (I := I) x (smoothOrthoFrame (I := I) g x a x)) hcov_sm]
  rw [smoothExtensionTangent_eq (I := I) x (smoothOrthoFrame (I := I) g x a x)]

private lemma pointwiseTensorCurv_fiberNormSq_squared_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    (Kpure Cd Cc : ℕ → ℝ)
    (hKpure : ∀ (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M) (v : TangentSpace I x),
        g.inner x v v = 1 →
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (genuineCurvTraceFixedFrameCurvatureOnly (I := I) g s
              (smoothExtensionTangent (I := I) x v) (smoothOrthoFrame (I := I) g x)
              (fun y : M => S.toSection y) x) ≤
          Kpure s *
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
              ((covGrad (I := I) (M := M) g 0 s S).toSection x))
    (hCd : ∀ (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M) (a : Fin (Module.finrank ℝ E)),
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (∑ i : Fin (Module.finrank ℝ E),
              nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
                (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
                (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x) ≤
          Cd s * riemannianFiberNormSq (I := I) (M := M) g 0 s x (S.toSection x))
    (hCc : ∀ (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M) (a : Fin (Module.finrank ℝ E)),
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (∑ i : Fin (Module.finrank ℝ E),
              (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x
                (riemannOp (LeviCivita (I := I) g) x (smoothOrthoFrame (I := I) g x i x)
                  (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x i x))) ≤
          Cc s * riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x)) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
        ((pointwiseTensorCurv (I := I) (M := M) g s S).toSection x) ≤
      (Module.finrank ℝ E : ℝ) * (16 * Kpure s + 2 * Cc s) *
          riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x) +
        (Module.finrank ℝ E : ℝ) * (4 * Cd s) *
          riemannianFiberNormSq (I := I) (M := M) g 0 s x (S.toSection x) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn
  set grad : ℝ := riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
    ((covGrad (I := I) (M := M) g 0 s S).toSection x) with hgrad
  set base : ℝ := riemannianFiberNormSq (I := I) (M := M) g 0 s x (S.toSection x) with hbase
  have hgrad_nn : 0 ≤ grad := riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + 1) x _
  have hbase_nn : 0 ≤ base := riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 s x _
  have hentry := riemannianFiberNormSq_succ_eq_sum_slot0Curry_smoothOrthoFrame (I := I) (M := M) g s
    x
    ((pointwiseTensorCurv (I := I) (M := M) g s S).toSection x)
  rw [hentry]
  set sliceVal : Fin n → TensorRSSpace 0 s I x := fun a =>
    ∑ i : Fin n,
        nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
          (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x +
      (2 : ℝ) • ∑ i : Fin n,
          riemannSec (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame (I := I) g x a)
            (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
              (fun y : M => S.toSection y)) x -
        ∑ i : Fin n,
          (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x
            (riemannOp (LeviCivita (I := I) g) x (smoothOrthoFrame (I := I) g x i x)
              (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x i x)) with
                hsliceVal
  have hslice_eq : ∀ a : Fin n,
      slot0Curry (I := I) (M := M) g x s (fun a => smoothOrthoFrame (I := I) g x a x)
          (fun k : Fin 0 => k.elim0)
          ((pointwiseTensorCurv (I := I) (M := M) g s S).toSection x) a =
        sliceVal a := by
    intro a
    rw [slot0Curry_eq_tensor0SToTensorRS_curry_unitZeroSec (I := I) (M := M) g x s
      (fun a => smoothOrthoFrame (I := I) g x a x) (fun k : Fin 0 => k.elim0) _ a]
    rw [hsliceVal]
    exact slot0_read_curv_eq_frameFree (I := I) (M := M) g s S
      (smoothOrthoFrame_smooth (I := I) g x a) x
  rw [Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => by rw [hslice_eq a])]
  have hper : ∀ a : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (sliceVal a) ≤
        (16 * Kpure s + 2 * Cc s) * grad + (4 * Cd s) * base := by
    intro a
    set A_a : TensorRSSpace 0 s I x := ∑ i : Fin n,
        nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
          (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x with hA_a
    set R_a : TensorRSSpace 0 s I x := ∑ i : Fin n,
        riemannSec (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
          (smoothOrthoFrame (I := I) g x a)
          (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
            (fun y : M => S.toSection y)) x with hR_a
    set C5_a : TensorRSSpace 0 s I x := ∑ i : Fin n,
        (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x
          (riemannOp (LeviCivita (I := I) g) x (smoothOrthoFrame (I := I) g x i x)
            (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x i x)) with hC5_a
    have hsliceVal_a : sliceVal a = A_a + (2 : ℝ) • R_a - C5_a := by
      rw [hsliceVal, hA_a, hR_a, hC5_a]
    have hbd_A : riemannianFiberNormSq (I := I) (M := M) g 0 s x A_a ≤ Cd s * base := by
      rw [hA_a, hbase]; exact hCd s S x a
    have hbd_C5 : riemannianFiberNormSq (I := I) (M := M) g 0 s x C5_a ≤ Cc s * grad := by
      rw [hC5_a, hgrad]; exact hCc s S x a
    have hbd_R : riemannianFiberNormSq (I := I) (M := M) g 0 s x R_a ≤ Kpure s * grad := by
      rw [hR_a, frameSummed_riemannSec_eq_genuineCurvTraceFixedFramePureR (I := I) (M := M) g s S x
        a, hgrad]
      exact hKpure s S x (smoothOrthoFrame (I := I) g x a x)
        (by
          have := smoothOrthoFrame_orthonormal_at_center (I := I) g x a a
          simpa using this)
    have hbd_2R : riemannianFiberNormSq (I := I) (M := M) g 0 s x ((2 : ℝ) • R_a) ≤
        4 * (Kpure s * grad) := by
      rw [two_smul]
      calc riemannianFiberNormSq (I := I) (M := M) g 0 s x (R_a + R_a)
          ≤ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 s x R_a +
              2 * riemannianFiberNormSq (I := I) (M := M) g 0 s x R_a :=
            riemannianFiberNormSq_add_le (I := I) (M := M) g 0 s x R_a R_a
        _ ≤ 2 * (Kpure s * grad) + 2 * (Kpure s * grad) := by
            have := hbd_R; linarith
        _ = 4 * (Kpure s * grad) := by ring
    rw [hsliceVal_a]
    calc riemannianFiberNormSq (I := I) (M := M) g 0 s x (A_a + (2 : ℝ) • R_a - C5_a)
        ≤ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 s x (A_a + (2 : ℝ) • R_a) +
            2 * riemannianFiberNormSq (I := I) (M := M) g 0 s x C5_a :=
          riemannianFiberNormSq_sub_le (I := I) (M := M) g 0 s x (A_a + (2 : ℝ) • R_a) C5_a
      _ ≤ 2 * (2 * riemannianFiberNormSq (I := I) (M := M) g 0 s x A_a +
              2 * riemannianFiberNormSq (I := I) (M := M) g 0 s x ((2 : ℝ) • R_a)) +
            2 * riemannianFiberNormSq (I := I) (M := M) g 0 s x C5_a := by
          have := riemannianFiberNormSq_add_le (I := I) (M := M) g 0 s x A_a ((2 : ℝ) • R_a)
          linarith
      _ ≤ 2 * (2 * (Cd s * base) + 2 * (4 * (Kpure s * grad))) + 2 * (Cc s * grad) := by
          have h1 := hbd_A; have h2 := hbd_2R; have h3 := hbd_C5; linarith
      _ = (16 * Kpure s + 2 * Cc s) * grad + (4 * Cd s) * base := by ring
  calc (∑ a : Fin n, riemannianFiberNormSq (I := I) (M := M) g 0 s x (sliceVal a))
      ≤ ∑ _a : Fin n, ((16 * Kpure s + 2 * Cc s) * grad + (4 * Cd s) * base) :=
        Finset.sum_le_sum (fun a _ => hper a)
    _ = (n : ℝ) * ((16 * Kpure s + 2 * Cc s) * grad + (4 * Cd s) * base) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (Module.finrank ℝ E : ℝ) * (16 * Kpure s + 2 * Cc s) * grad +
          (Module.finrank ℝ E : ℝ) * (4 * Cd s) * base := by rw [hn]; ring

theorem pointwiseTensorCurv_fiberNormSq_le_first_order
    (g : SmoothRiemannianMetric I M) :
    ∃ K_R K_dR : ℕ → ℝ, (∀ s, 0 ≤ K_R s) ∧ (∀ s, 0 ≤ K_dR s) ∧
      ∀ (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M),
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((pointwiseTensorCurv (I := I) (M := M) g s S).toSection x)) ≤
          K_R s * Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
              ((covGrad (I := I) (M := M) g 0 s S).toSection x)) +
            K_dR s * Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 s x
              (S.toSection x)) := by
  classical
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    intro a b ha hb
    have h_sum_nn : 0 ≤ a + b := add_nonneg ha hb
    have h_sum_sq_nn : 0 ≤ Real.sqrt a + Real.sqrt b :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h_lhs_sq : Real.sqrt (a + b) ^ 2 = a + b := Real.sq_sqrt h_sum_nn
    have h_rhs_sq : (Real.sqrt a + Real.sqrt b) ^ 2 =
        a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
      rw [add_pow_two, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
    have h_cross_nn : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) := by positivity
    have h_sq_le : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
      rw [h_lhs_sq, h_rhs_sq]; linarith
    exact (abs_le_of_sq_le_sq' h_sq_le h_sum_sq_nn).2
  obtain ⟨Kpure, hKpure_nn, hKpure_bd⟩ :=
    exists_uniform_genuineCurvTracePureR_fiberNormSq_bound (I := I) (M := M) g
  obtain ⟨Cd, hCd_nn, hCd_bd⟩ :=
    exists_frameSummed_nablaTensorCurvSec_fiberNormSq_le (I := I) (M := M) g
  obtain ⟨Cc, hCc_nn, hCc_bd⟩ :=
    exists_frameSummed_curvDirCovDeriv_fiberNormSq_le (I := I) (M := M) g
  set nR : ℝ := (Module.finrank ℝ E : ℝ) with hnR
  have hnR_nn : 0 ≤ nR := Nat.cast_nonneg _
  refine ⟨fun s => Real.sqrt (nR * (16 * Kpure s + 2 * Cc s)),
    fun s => Real.sqrt (nR * (4 * Cd s)),
    fun s => Real.sqrt_nonneg _, fun s => Real.sqrt_nonneg _, ?_⟩
  intro s S x
  set Curv : TensorRSSpace 0 (s + 1) I x :=
    (pointwiseTensorCurv (I := I) (M := M) g s S).toSection x with hCurv
  set grad : ℝ := riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
    ((covGrad (I := I) (M := M) g 0 s S).toSection x) with hgrad
  set base : ℝ := riemannianFiberNormSq (I := I) (M := M) g 0 s x (S.toSection x) with hbase
  have hgrad_nn : 0 ≤ grad := riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + 1) x _
  have hbase_nn : 0 ≤ base := riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 s x _
  have hsq : riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x Curv ≤
      nR * (16 * Kpure s + 2 * Cc s) * grad + nR * (4 * Cd s) * base := by
    exact pointwiseTensorCurv_fiberNormSq_squared_bound (I := I) (M := M) g s S x
      Kpure Cd Cc hKpure_bd hCd_bd hCc_bd
  have hPcoef_nn : 0 ≤ nR * (16 * Kpure s + 2 * Cc s) := by
    have := hKpure_nn s; have := hCc_nn s
    have : 0 ≤ 16 * Kpure s + 2 * Cc s := by nlinarith [hKpure_nn s, hCc_nn s]
    exact mul_nonneg hnR_nn this
  have hQcoef_nn : 0 ≤ nR * (4 * Cd s) := mul_nonneg hnR_nn (by nlinarith [hCd_nn s])
  calc Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x Curv)
      ≤ Real.sqrt (nR * (16 * Kpure s + 2 * Cc s) * grad + nR * (4 * Cd s) * base) :=
        Real.sqrt_le_sqrt hsq
    _ ≤ Real.sqrt (nR * (16 * Kpure s + 2 * Cc s) * grad) +
          Real.sqrt (nR * (4 * Cd s) * base) :=
        hsqrt_add _ _ (mul_nonneg hPcoef_nn hgrad_nn) (mul_nonneg hQcoef_nn hbase_nn)
    _ = Real.sqrt (nR * (16 * Kpure s + 2 * Cc s)) * Real.sqrt grad +
          Real.sqrt (nR * (4 * Cd s)) * Real.sqrt base := by
        rw [Real.sqrt_mul hPcoef_nn grad, Real.sqrt_mul hQcoef_nn base]

theorem exists_pointwiseTensorCurv_fiberNormSq_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ K_R K_dR : ℝ, 0 ≤ K_R ∧ 0 ≤ K_dR ∧ ∀ (S : SmoothCcTensor g 0 s) (x : M),
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((pointwiseTensorCurv (I := I) (M := M) g s S).toSection x)) ≤
        K_R * Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x)) +
          K_dR * Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (S.toSection x)) := by
  obtain ⟨K_R, K_dR, hK_R_nn, hK_dR_nn, hbound⟩ :=
    pointwiseTensorCurv_fiberNormSq_le_first_order (I := I) (M := M) g
  exact ⟨K_R s, K_dR s, hK_R_nn s, hK_dR_nn s, fun S x => hbound s S x⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private theorem tensorCurv_le_of
    (g : SmoothRiemannianMetric I M) (s : ℕ) {C0 : ℝ}
    (hR0 : ∀ (x : M) (v w u : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v w u)
          (riemannOp (LeviCivita (I := I) g) x v w u) ≤
        C0 ^ 2 * g.inner x v v * g.inner x w w * g.inner x u u)
    (x : M) (v w : TangentSpace I x) (T : TensorRSSpace 0 s I x) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (riemannOp (tensorCov (I := I) g 0 s) x v w T) ≤
      ((s : ℝ) ^ 2 * C0 ^ 2) * g.inner x v v * g.inner x w w *
        riemannianFiberNormSq (I := I) (M := M) g 0 s x T := by
  classical
  set T₀ : Tensor0SSpace s I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T)
      (unitZeroSec (I := I) (M := M) x) with hT₀
  have hTlift : unitScalarRSLift (I := I) (M := M) x T₀ = T := by
    apply tensorRSSpace_ext (𝕜 := ℝ) 0 s x
    intro D
    rw [unitScalarRSLift_apply]
    conv_rhs => rw [zeroTensor_eq_smul_unit (I := I) (M := M) x D]
    rw [ContinuousLinearMap.map_smul]
  set W : TangentSpace I x →L[ℝ] TangentSpace I x :=
    riemannOp (LeviCivita (I := I) g) x v w with hW
  have hslot :
      riemannOp
          (Tensor0SNabla.tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
          x v w T₀ =
        - ∑ k : Fin s,
          tensorSlotSubstCLM (I := I) s x (tangentSlotCLM (I := I) s k W) T₀ := by
    let : TopologicalSpace (TotalSpace (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y)) := tensor0SBundleTopology s
    let : FiberBundle (Tensor0SModel s ℝ E) (fun y : M => Tensor0SSpace s I y) :=
      tensor0SBundleFiber s
    let : VectorBundle ℝ (Tensor0SModel s ℝ E) (fun y : M => Tensor0SSpace s I y) :=
      tensor0SBundle_vector s
    let : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) I := tensor0SBundle_smooth ∞ s
    set X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ContMDiffSection.mk (smoothExtensionTangent (I := I) x v)
        (smoothExtensionTangent_contMDiff (I := I) x v) with hX
    set Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ContMDiffSection.mk (smoothExtensionTangent (I := I) x w)
        (smoothExtensionTangent_contMDiff (I := I) x w) with hY
    have hXx : X x = v := smoothExtensionTangent_eq (I := I) x v
    have hYx : Y x = w := smoothExtensionTangent_eq (I := I) x w
    let A : Π b : M, Tensor0SSpace s I b :=
      smoothExtensionFiber (I := I) (F := Tensor0SModel s ℝ E)
        (V := fun b : M => Tensor0SSpace s I b) x T₀
    have hAx : A x = T₀ :=
      smoothExtensionFiber_eq (I := I) (F := Tensor0SModel s ℝ E)
        (V := fun b : M => Tensor0SSpace s I b) x T₀
    have hA_smooth : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
        (fun b => TotalSpace.mk' (Tensor0SModel s ℝ E)
          (E := fun z : M => Tensor0SSpace s I z) b (A b)) :=
      smoothExtensionFiber_contMDiff (I := I) (F := Tensor0SModel s ℝ E)
        (V := fun b : M => Tensor0SSpace s I b) x T₀
    have hop :
        riemannOp
            (Tensor0SNabla.tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
            x v w T₀ =
          riemannSec
            (Tensor0SNabla.tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
            (fun y => X y) (fun y => Y y) A x := by
      rw [← hXx, ← hYx, ← hAx]
      exact riemannOp_apply_smooth
        (cov := Tensor0SNabla.tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
        X.contMDiff Y.contMDiff hA_smooth
    rw [hop]
    apply Tensor0SSpace.toModel_injective
    apply ContinuousMultilinearMap.ext
    intro u
    let uT : Fin s → TangentSpace I x :=
      fun k => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u k)
    change Tensor0SSpace.eval
        (riemannSec
          (Tensor0SNabla.tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
          (fun y => X y) (fun y => Y y) A x) uT =
      Tensor0SSpace.eval
        (- ∑ k : Fin s,
          tensorSlotSubstCLM (I := I) s x (tangentSlotCLM (I := I) s k W) T₀) uT
    rw [riemannSec_tensor0SCov_apply_eval (I := I) g s X Y A hA_smooth x uT]
    rw [hAx]
    have hbase : ∀ z : TangentSpace I x, baseSlotCurv (I := I) g X Y x z = W z := by
      intro z
      rw [baseSlotCurv]
      rw [riemannSec_eq_riemannOp_smooth (cov := LeviCivita (I := I) g)
        X.contMDiff Y.contMDiff (smoothExtensionTangent_contMDiff (I := I) x z)]
      rw [smoothExtensionTangent_eq (I := I) x z, hXx, hYx, hW]
    simp_rw [hbase]
    rw [Tensor0SSpace.eval_neg, Tensor0SSpace.eval_sum]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [toModel_tensorSlotSubstCLM_apply (I := I) s x k W T₀ uT]
  have hleft :
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (riemannOp (tensorCov (I := I) g 0 s) x v w T) =
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (embedRS (I := I) (M := M) x s
            (- ∑ k : Fin s,
              tensorSlotSubstCLM (I := I) s x (tangentSlotCLM (I := I) s k W) T₀)) := by
    rw [← hTlift]
    rw [riemannianFiberNormSq_eq_embedRS_unitEval (I := I) (M := M) g x s]
    rw [riemannOp_tensorCov_unitScalarRSLift_unitEval (I := I) (M := M) g s x v w T₀]
    rw [hslot]
  have hright :
      riemannianFiberNormSq (I := I) (M := M) g 0 s x T =
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (embedRS (I := I) (M := M) x s T₀) := by
    rw [riemannianFiberNormSq_eq_embedRS_unitEval (I := I) (M := M) g x s T]
  set Kw : ℝ := C0 ^ 2 * g.inner x v v * g.inner x w w with hKw
  have hKw_nn : 0 ≤ Kw := by
    rw [hKw]
    exact mul_nonneg
      (mul_nonneg (sq_nonneg C0) (metric_inner_self_nonneg' (I := I) (M := M) g x v))
      (metric_inner_self_nonneg' (I := I) (M := M) g x w)
  have hW_bound : ∀ u : TangentSpace I x,
      g.inner x (W u) (W u) ≤ Kw * g.inner x u u := by
    intro u
    rw [hW, hKw]
    simpa [mul_assoc] using hR0 x v w u
  rw [hleft, hright]
  have hbd := riemannianFiberNormSq_slotSub_le (I := I) (M := M) g x s T₀ W Kw
    hKw_nn hW_bound
  calc
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (embedRS (I := I) (M := M) x s
          (- ∑ k : Fin s,
            tensorSlotSubstCLM (I := I) s x (tangentSlotCLM (I := I) s k W) T₀))
        ≤ ((s : ℝ) ^ 2 * Kw) *
            riemannianFiberNormSq (I := I) (M := M) g 0 s x
              (embedRS (I := I) (M := M) x s T₀) := hbd
    _ = ((s : ℝ) ^ 2 * C0 ^ 2) * g.inner x v v * g.inner x w w *
          riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (embedRS (I := I) (M := M) x s T₀) := by
      rw [hKw]
      ring

omit [CompactSpace M] in
private theorem frameNablaR_le_of
    (g : SmoothRiemannianMetric I M) (s : ℕ) {Kw : ℝ} (hKw_nn : 0 ≤ Kw)
    (hKw : ∀ (x : M) (a : Fin (Module.finrank ℝ E)) (u : TangentSpace I x),
      g.inner x
          (nablaBaseSlotCurvFrameSumCLM (I := I) g
            (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame_smooth (I := I) g x i))
            (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
              (smoothOrthoFrame_smooth (I := I) g x a)) x u)
          (nablaBaseSlotCurvFrameSumCLM (I := I) g
            (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame_smooth (I := I) g x i))
            (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
              (smoothOrthoFrame_smooth (I := I) g x a)) x u) ≤
        Kw * g.inner x u u)
    (S : SmoothCcTensor g 0 s) (x : M) (a : Fin (Module.finrank ℝ E)) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (∑ i : Fin (Module.finrank ℝ E),
          nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x) ≤
      ((s : ℝ) ^ 2 * Kw) *
        riemannianFiberNormSq (I := I) (M := M) g 0 s x (S.toSection x) := by
  classical
  set B : Fin (Module.finrank ℝ E) →
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun i =>
    ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
      (smoothOrthoFrame_smooth (I := I) g x i) with hB
  set Ba : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
      (smoothOrthoFrame_smooth (I := I) g x a) with hBa
  set A : Π b : M, Tensor0SSpace s I b := fun b =>
    (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace s I b from S.toSection b)
      (unitZeroSec (I := I) (M := M) b) with hA
  set W : TangentSpace I x →L[ℝ] TangentSpace I x :=
    nablaBaseSlotCurvFrameSumCLM (I := I) g B Ba x with hW
  set V : TensorRSSpace 0 s I x := ∑ i : Fin (Module.finrank ℝ E),
    nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
      (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
      (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x with hV
  have hVunit : (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from V)
      (unitZeroSec (I := I) (M := M) x) =
      (- ∑ k : Fin s,
        tensorSlotSubstCLM (I := I) s x (tangentSlotCLM (I := I) s k W) (A x)) := by
    rw [hV]
    rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          ∑ i : Fin (Module.finrank ℝ E),
            nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
              (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x) =
        ∑ i : Fin (Module.finrank ℝ E),
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
              (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x) from rfl]
    rw [sum_apply]
    have hper : ∀ i : Fin (Module.finrank ℝ E),
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame (I := I) g x a) (fun y : M => S.toSection y) x)
          (unitZeroSec (I := I) (M := M) x) =
        nablaTensor0SCurv (I := I) g s (B i) (B i) Ba A x := fun i =>
      nablaTensorCurvSec_tensorRSCov_unitEval (I := I) (M := M) g s (B i) (B i) Ba S.toSection x
    rw [Finset.sum_congr rfl (fun i _ => hper i)]
    apply Tensor0SBundle.Tensor0SSpace.toModel_injective
    apply ContinuousMultilinearMap.ext
    intro u
    let uT : Fin s → TangentSpace I x :=
      fun k => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u k)
    change Tensor0SSpace.eval (∑ i : Fin (Module.finrank ℝ E),
        nablaTensor0SCurv (I := I) g s (B i) (B i) Ba A x) uT =
      Tensor0SSpace.eval
        (- ∑ k : Fin s, tensorSlotSubstCLM (I := I) s x
          (tangentSlotCLM (I := I) s k W) (A x)) uT
    rw [Tensor0SSpace.eval_sum]
    rw [frame_sum_nablaTensor0SCurv_diag_baseSlot_eval (I := I) g s Ba A
      (contMDiff_unitEvalSection (I := I) (M := M) g s S) x uT]
    have hWuk : ∀ w : TangentSpace I x,
        (∑ i : Fin (Module.finrank ℝ E),
          nablaBaseSlotCurv (I := I) g
            (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame_smooth (I := I) g x i))
            (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame_smooth (I := I) g x i)) Ba x w) = W w := by
      intro w
      rw [hW, nablaBaseSlotCurvFrameSumCLM_apply]
    simp_rw [hWuk]
    rw [Tensor0SSpace.eval_neg]
    refine congrArg Neg.neg ?_
    rw [Tensor0SSpace.eval_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [toModel_tensorSlotSubstCLM_apply (I := I) s x k W (A x) uT]
  rw [riemannianFiberNormSq_eq_embedRS_unitEval (I := I) (M := M) g x s V]
  rw [hVunit]
  have hSrhs : riemannianFiberNormSq (I := I) (M := M) g 0 s x (S.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (embedRS (I := I) (M := M) x s (A x)) := by
    rw [riemannianFiberNormSq_eq_embedRS_unitEval (I := I) (M := M) g x s (S.toSection x)]
  rw [hSrhs]
  exact riemannianFiberNormSq_slotSub_le (I := I) (M := M) g x s (A x) W Kw hKw_nn
    (fun u => hKw x a u)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
private theorem frameSum_sq_le
    (g : SmoothRiemannianMetric I M) (x : M) {n : ℕ} (C : ℝ) (hC : 0 ≤ C)
    (u : TangentSpace I x) (F : Fin n → TangentSpace I x)
    (hF : ∀ i : Fin n,
      Real.sqrt (g.inner x (F i) (F i)) ≤ C * Real.sqrt (g.inner x u u)) :
    g.inner x (∑ i : Fin n, F i) (∑ i : Fin n, F i) ≤
      ((n : ℝ) ^ 2 * C ^ 2) * g.inner x u u := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun z : TangentSpace I x => cd.inner z z) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ
      {z : TangentSpace I x | RCLike.re (cd.inner z z) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  have hinner_eq : ∀ p q : TangentSpace I x, (inner ℝ p q : ℝ) = g.inner x p q :=
    fun _ _ => rfl
  have hnorm_sq : ∀ z : TangentSpace I x, ‖z‖ ^ 2 = g.inner x z z := by
    intro z
    rw [← hinner_eq z z]
    exact (real_inner_self_eq_norm_sq z).symm
  have hnorm_eq : ∀ z : TangentSpace I x, ‖z‖ = Real.sqrt (g.inner x z z) := by
    intro z
    rw [← hinner_eq z z, norm_eq_sqrt_real_inner]
  have hF_norm : ∀ i : Fin n, ‖F i‖ ≤ C * ‖u‖ := by
    intro i
    rw [hnorm_eq (F i), hnorm_eq u]
    exact hF i
  have hsum : ‖∑ i : Fin n, F i‖ ≤ (n : ℝ) * C * ‖u‖ := by
    calc
      ‖∑ i : Fin n, F i‖ ≤ ∑ i : Fin n, ‖F i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, C * ‖u‖ := Finset.sum_le_sum (fun i _ => hF_norm i)
      _ = (n : ℝ) * C * ‖u‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hrhs : 0 ≤ (n : ℝ) * C * ‖u‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hC) (norm_nonneg u)
  have hsq : ‖∑ i : Fin n, F i‖ ^ 2 ≤ ((n : ℝ) * C * ‖u‖) ^ 2 :=
    sq_le_sq' (le_trans (neg_nonpos.mpr hrhs) (norm_nonneg _)) hsum
  rw [← hnorm_sq (∑ i : Fin n, F i), ← hnorm_sq u]
  calc
    ‖∑ i : Fin n, F i‖ ^ 2 ≤ ((n : ℝ) * C * ‖u‖) ^ 2 := hsq
    _ = ((n : ℝ) ^ 2 * C ^ 2) * ‖u‖ ^ 2 := by ring

omit [CompactSpace M] [I.Boundaryless] in
private theorem frameNablaCap_of
    (g : SmoothRiemannianMetric I M) {C1 : ℝ} (hC1 : 0 ≤ C1)
    (hR1 : ∀ (x : M) (D X Y Z : TangentSpace I x),
      Real.sqrt (g.inner x (nablaRiemannOp (I := I) g x D X Y Z)
          (nablaRiemannOp (I := I) g x D X Y Z)) ≤
        C1 * Real.sqrt (g.inner x D D) * Real.sqrt (g.inner x X X) *
          Real.sqrt (g.inner x Y Y) * Real.sqrt (g.inner x Z Z)) :
    ∀ (x : M) (a : Fin (Module.finrank ℝ E)) (u : TangentSpace I x),
      g.inner x
          (nablaBaseSlotCurvFrameSumCLM (I := I) g
            (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame_smooth (I := I) g x i))
            (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
              (smoothOrthoFrame_smooth (I := I) g x a)) x u)
          (nablaBaseSlotCurvFrameSumCLM (I := I) g
            (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame_smooth (I := I) g x i))
            (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
              (smoothOrthoFrame_smooth (I := I) g x a)) x u) ≤
        ((Module.finrank ℝ E : ℝ) ^ 2 * C1 ^ 2) * g.inner x u u := by
  classical
  intro x a u
  set B : Fin (Module.finrank ℝ E) →
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun i =>
    ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
      (smoothOrthoFrame_smooth (I := I) g x i) with hB
  set Ba : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
      (smoothOrthoFrame_smooth (I := I) g x a) with hBa
  let F : Fin (Module.finrank ℝ E) → TangentSpace I x := fun i =>
    nablaBaseSlotCurv (I := I) g (B i) (B i) Ba x u
  have hFpoint : ∀ i : Fin (Module.finrank ℝ E),
      F i = nablaRiemannOp (I := I) g x (B i x) (B i x) (Ba x) u := by
    intro i
    change nablaBaseSlotCurv (I := I) g (B i) (B i) Ba x u = _
    rw [nablaBaseSlotCurv_eq_nablaCurvSec]
    let Q : ContMDiffSection I E ∞ (fun y : M => TangentSpace I y) :=
      ContMDiffSection.mk (smoothExtensionTangent (I := I) x u)
        (smoothExtensionTangent_contMDiff (I := I) x u)
    have hsec := nablaRiemannOp_sec (I := I) g (B i) (B i) Ba Q x
    rw [show LeviCivita (I := I) g =
      leviCivitaConnectionOfMetric (I := I) g from rfl]
    have hBi : (fun y => B i y) = ⇑(B i) := rfl
    have hBa' : (fun y => Ba y) = ⇑Ba := rfl
    have hQ : (fun y => smoothExtensionTangent (I := I) x u y) = ⇑Q := rfl
    rw [hBi, hBa', hQ]
    have hQx : Q x = u := by
      change smoothExtensionTangent (I := I) x u x = u
      exact smoothExtensionTangent_eq (I := I) x u
    rw [← hQx]
    exact hsec.symm
  have hBinner : ∀ i : Fin (Module.finrank ℝ E),
      g.inner x (B i x) (B i x) = 1 := by
    intro i
    simpa [hB] using smoothOrthoFrame_orthonormal_at_center (I := I) g x i i
  have hBainner : g.inner x (Ba x) (Ba x) = 1 := by
    simpa [hBa] using smoothOrthoFrame_orthonormal_at_center (I := I) g x a a
  have hF_len : ∀ i : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner x (F i) (F i)) ≤ C1 * Real.sqrt (g.inner x u u) := by
    intro i
    rw [hFpoint i]
    have h := hR1 x (B i x) (B i x) (Ba x) u
    rw [hBinner i, hBainner, Real.sqrt_one] at h
    simpa [mul_assoc] using h
  have hsum_eq :
      nablaBaseSlotCurvFrameSumCLM (I := I) g
          (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
            (smoothOrthoFrame_smooth (I := I) g x i))
          (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
            (smoothOrthoFrame_smooth (I := I) g x a)) x u =
        ∑ i : Fin (Module.finrank ℝ E), F i := by
    rw [nablaBaseSlotCurvFrameSumCLM_apply]
  rw [hsum_eq]
  exact frameSum_sq_le (I := I) (M := M) g x C1 hC1 u F hF_len
omit [CompactSpace M] in
private lemma covDeriv_dir_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    (w : TangentSpace I x) {Kbase : ℝ} (hw : g.inner x w w ≤ Kbase) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        ((tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x w) ≤
      (Module.finrank ℝ E : ℝ) * Kbase *
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
  calc
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        ((tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x w) ≤
        (Module.finrank ℝ E : ℝ) * g.inner x w w *
          riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x) :=
      riemannianFiberNormSq_tensorCovDerivAt_direction_le (I := I) (M := M) g s S x w
    _ ≤ (Module.finrank ℝ E : ℝ) * Kbase *
          riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (Module.finrank ℝ E))) ?_
      exact riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + 1) x _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
private lemma riemannianFiberNormSq_finSum_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) {n : ℕ}
    (F : Fin n → TensorRSSpace 0 s I x) {K : ℝ}
    (hF : ∀ i : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (F i) ≤ K) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x (∑ i : Fin n, F i) ≤
      (n : ℝ) ^ 2 * K := by
  classical
  calc
    riemannianFiberNormSq (I := I) (M := M) g 0 s x (∑ i : Fin n, F i) ≤
        (n : ℝ) * ∑ i : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 s x (F i) := by
      have hsum := riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g 0 s x
        (Finset.univ : Finset (Fin n)) F
      simpa only [Finset.card_univ, Fintype.card_fin] using hsum
    _ ≤ (n : ℝ) * ∑ _i : Fin n, K := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _ => hF i)) (Nat.cast_nonneg n)
    _ = (n : ℝ) ^ 2 * K := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

omit [CompactSpace M] in
private lemma covDeriv_sum_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    {n : ℕ} (w : Fin n → TangentSpace I x) {Kbase : ℝ}
    (hw : ∀ i : Fin n, g.inner x (w i) (w i) ≤ Kbase) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (∑ i : Fin n,
          (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x (w i)) ≤
      (n : ℝ) ^ 2 *
        ((Module.finrank ℝ E : ℝ) * Kbase *
          riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s S).toSection x)) := by
  exact riemannianFiberNormSq_finSum_le (I := I) (M := M) g s x
    (fun i => (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x (w i))
    (fun i => covDeriv_dir_le (I := I) (M := M) g s S x (w i) (hw i))

omit [CompactSpace M] [I.Boundaryless] in
private lemma frameCurvVec_le
    (g : SmoothRiemannianMetric I M) {Kbase : ℝ}
    (hKbase : ∀ (x : M) (v w u : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v w u)
          (riemannOp (LeviCivita (I := I) g) x v w u) ≤
        Kbase * g.inner x v v * g.inner x w w * g.inner x u u)
    (x : M) (a i : Fin (Module.finrank ℝ E)) :
    g.inner x
        (riemannOp (LeviCivita (I := I) g) x (smoothOrthoFrame (I := I) g x i x)
          (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x i x))
        (riemannOp (LeviCivita (I := I) g) x (smoothOrthoFrame (I := I) g x i x)
          (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x i x)) ≤
      Kbase := by
  have hi := smoothOrthoFrame_orthonormal_at_center (I := I) g x i i
  have ha := smoothOrthoFrame_orthonormal_at_center (I := I) g x a a
  rw [ite_eq_left rfl] at hi ha
  have h := hKbase x (smoothOrthoFrame (I := I) g x i x)
    (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x i x)
  simpa only [hi, ha, mul_one] using h

omit [CompactSpace M] in
private theorem frameCurvDir_le_of
    (g : SmoothRiemannianMetric I M) (s : ℕ) {Kbase : ℝ}
    (hKbase : ∀ (x : M) (v w u : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v w u)
          (riemannOp (LeviCivita (I := I) g) x v w u) ≤
        Kbase * g.inner x v v * g.inner x w w * g.inner x u u)
    (S : SmoothCcTensor g 0 s) (x : M) (a : Fin (Module.finrank ℝ E)) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (∑ i : Fin (Module.finrank ℝ E),
          (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x
            (riemannOp (LeviCivita (I := I) g) x (smoothOrthoFrame (I := I) g x i x)
              (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x i x))) ≤
      (Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E : ℝ) * Kbase) *
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
  classical
  let w : Fin (Module.finrank ℝ E) → TangentSpace I x := fun i =>
    riemannOp (LeviCivita (I := I) g) x (smoothOrthoFrame (I := I) g x i x)
      (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x i x)
  have hw_bd : ∀ i : Fin (Module.finrank ℝ E),
      g.inner x (w i) (w i) ≤ Kbase := by
    intro i
    simpa only [w] using frameCurvVec_le (I := I) (M := M) g hKbase x a i
  have hsum := covDeriv_sum_le (I := I) (M := M) g s S x w hw_bd
  calc
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (∑ i : Fin (Module.finrank ℝ E),
          (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x (w i)) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 *
          ((Module.finrank ℝ E : ℝ) * Kbase *
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
              ((covGrad (I := I) (M := M) g 0 s S).toSection x)) := hsum
    _ = (Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E : ℝ) * Kbase) *
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s S).toSection x) := by
      ring

noncomputable def ptCurvRankC (d s : ℕ) (C0 C1 : ℝ) : ℝ :=
  let dR : ℝ := d
  let Kpure : ℝ := dR * (dR * ((s : ℝ) ^ 2 * C0 ^ 2))
  let Kw : ℝ := dR ^ 2 * C1 ^ 2
  let Cd : ℝ := (s : ℝ) ^ 2 * Kw
  let Cc : ℝ := dR * (dR * dR * C0 ^ 2)
  max (Real.sqrt (dR * (16 * Kpure + 2 * Cc)))
    (Real.sqrt (dR * (4 * Cd)))

theorem ptCurvRankC_nonneg (d s : ℕ) (C0 C1 : ℝ) : 0 ≤ ptCurvRankC d s C0 C1 := by
  dsimp [ptCurvRankC]
  exact le_trans (Real.sqrt_nonneg _) (le_max_left _ _)

noncomputable def ptCurvZeroC (d : ℕ) (C0 C1 : ℝ) : ℝ :=
  ptCurvRankC d 2 C0 C1

theorem ptCurvZeroC_nonneg (d : ℕ) (C0 C1 : ℝ) : 0 ≤ ptCurvZeroC d C0 C1 := by
  exact ptCurvRankC_nonneg d 2 C0 C1

theorem ptCurv_zero_rank_of
    (g : SmoothRiemannianMetric I M) (s : ℕ) {C0 C1 : ℝ}
    (hR0 : ∀ (x : M) (v w u : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v w u)
          (riemannOp (LeviCivita (I := I) g) x v w u) ≤
        C0 ^ 2 * g.inner x v v * g.inner x w w * g.inner x u u)
    (hC1 : 0 ≤ C1)
    (hR1 : ∀ (x : M) (D X Y Z : TangentSpace I x),
      Real.sqrt (g.inner x (nablaRiemannOp (I := I) g x D X Y Z)
          (nablaRiemannOp (I := I) g x D X Y Z)) ≤
        C1 * Real.sqrt (g.inner x D D) * Real.sqrt (g.inner x X X) *
          Real.sqrt (g.inner x Y Y) * Real.sqrt (g.inner x Z Z))
    (S : SmoothCcTensor g 0 s) :
    ‖pointwiseTensorCurv (I := I) (M := M) g s S‖ ≤
      ptCurvRankC (Module.finrank ℝ E) s C0 C1 *
        (‖S‖ + ‖covGrad (I := I) (M := M) g 0 s S‖) := by
  classical
  let d : ℝ := Module.finrank ℝ E
  let Kpure : ℕ → ℝ := fun s => d * (d * ((s : ℝ) ^ 2 * C0 ^ 2))
  let Kw : ℝ := d ^ 2 * C1 ^ 2
  let Cd : ℕ → ℝ := fun s => (s : ℝ) ^ 2 * Kw
  let Cc : ℕ → ℝ := fun _ => d * (d * d * C0 ^ 2)
  let P : ℝ := d * (16 * Kpure s + 2 * Cc s)
  let Q : ℝ := d * (4 * Cd s)
  let C : ℝ := max (Real.sqrt P) (Real.sqrt Q)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hKw : 0 ≤ Kw := by
    dsimp [Kw]
    exact mul_nonneg (sq_nonneg d) (sq_nonneg C1)
  have hKpure : ∀ s, 0 ≤ Kpure s := by
    intro s
    dsimp [Kpure]
    positivity
  have hCd : ∀ s, 0 ≤ Cd s := by
    intro s
    dsimp [Cd]
    positivity
  have hCc : ∀ s, 0 ≤ Cc s := by
    intro s
    dsimp [Cc]
    positivity
  have hKpure_bd : ∀ (s : ℕ) (T : SmoothCcTensor g 0 s) (x : M)
      (v : TangentSpace I x), g.inner x v v = 1 →
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (genuineCurvTraceFixedFrameCurvatureOnly (I := I) g s
            (smoothExtensionTangent (I := I) x v) (smoothOrthoFrame (I := I) g x)
            (fun y : M => T.toSection y) x) ≤
        Kpure s * riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s T).toSection x) := by
    intro s T x v hv
    have htensor : ∀ (y : M) (p q : TangentSpace I y) (A : TensorRSSpace 0 s I y),
        riemannianFiberNormSq (I := I) (M := M) g 0 s y
            (riemannOp (tensorCov (I := I) g 0 s) y p q A) ≤
          ((s : ℝ) ^ 2 * C0 ^ 2) * g.inner y p p * g.inner y q q *
            riemannianFiberNormSq (I := I) (M := M) g 0 s y A := by
      intro y p q A
      exact tensorCurv_le_of (I := I) (M := M) g s hR0 y p q A
    have h := genuineTrace_le_of (I := I) (M := M) g s
      (C := (s : ℝ) ^ 2 * C0 ^ 2) (by positivity) htensor T x v hv
    simpa [Kpure, d] using h
  have hframe : ∀ (x : M) (a : Fin (Module.finrank ℝ E)) (u : TangentSpace I x),
      g.inner x
          (nablaBaseSlotCurvFrameSumCLM (I := I) g
            (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame_smooth (I := I) g x i))
            (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
              (smoothOrthoFrame_smooth (I := I) g x a)) x u)
          (nablaBaseSlotCurvFrameSumCLM (I := I) g
            (fun i => ContMDiffSection.mk (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame_smooth (I := I) g x i))
            (ContMDiffSection.mk (smoothOrthoFrame (I := I) g x a)
              (smoothOrthoFrame_smooth (I := I) g x a)) x u) ≤
        Kw * g.inner x u u := by
    intro x a u
    simpa [Kw, d] using frameNablaCap_of (I := I) (M := M) g hC1 hR1 x a u
  have hCd_bd : ∀ (s : ℕ) (T : SmoothCcTensor g 0 s) (x : M)
      (a : Fin (Module.finrank ℝ E)),
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (∑ i : Fin (Module.finrank ℝ E),
            nablaTensorCurvSec (I := I) g (tensorCov (I := I) g 0 s)
              (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
              (smoothOrthoFrame (I := I) g x a) (fun y : M => T.toSection y) x) ≤
        Cd s * riemannianFiberNormSq (I := I) (M := M) g 0 s x (T.toSection x) := by
    intro s T x a
    simpa [Cd] using frameNablaR_le_of (I := I) (M := M) g s hKw hframe T x a
  have hCc_bd : ∀ (s : ℕ) (T : SmoothCcTensor g 0 s) (x : M)
      (a : Fin (Module.finrank ℝ E)),
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (∑ i : Fin (Module.finrank ℝ E),
            (tensorCov (I := I) g 0 s).toFun (fun y : M => T.toSection y) x
              (riemannOp (LeviCivita (I := I) g) x (smoothOrthoFrame (I := I) g x i x)
                (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x i x))) ≤
        Cc s * riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((covGrad (I := I) (M := M) g 0 s T).toSection x) := by
    intro s T x a
    simpa [Cc, d] using
      frameCurvDir_le_of (I := I) (M := M) g s hR0 T x a
  have hP : 0 ≤ P := by
    dsimp [P]
    exact mul_nonneg hd (add_nonneg (mul_nonneg (by positivity) (hKpure s))
      (mul_nonneg (by positivity) (hCc s)))
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact mul_nonneg hd (mul_nonneg (by positivity) (hCd s))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact le_trans (Real.sqrt_nonneg P) (le_max_left _ _)
  have hPle : P ≤ C ^ 2 := by
    have hs : Real.sqrt P ≤ C := le_max_left _ _
    rw [← Real.sq_sqrt hP]
    nlinarith [Real.sqrt_nonneg P]
  have hQle : Q ≤ C ^ 2 := by
    have hs : Real.sqrt Q ≤ C := le_max_right _ _
    rw [← Real.sq_sqrt hQ]
    nlinarith [Real.sqrt_nonneg Q]
  have hpack := tensorL2Norm_le_of_pointwise_fiberNormSq_bound_two
    (I := I) (M := M) g S (covGrad (I := I) (M := M) g 0 s S)
      (pointwiseTensorCurv (I := I) (M := M) g s S) C hC (fun x => ?_)
  · simpa [ptCurvRankC, C, P, Q, Kpure, Cd, Cc, Kw, d] using hpack
  · set grad : ℝ := riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
        ((covGrad (I := I) (M := M) g 0 s S).toSection x)
    set base : ℝ := riemannianFiberNormSq (I := I) (M := M) g 0 s x (S.toSection x)
    have hgrad : 0 ≤ grad :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + 1) x _
    have hbase : 0 ≤ base :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 s x _
    have hsq := pointwiseTensorCurv_fiberNormSq_squared_bound
      (I := I) (M := M) g s S x Kpure Cd Cc hKpure_bd hCd_bd hCc_bd
    have hsq' :
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((pointwiseTensorCurv (I := I) (M := M) g s S).toSection x) ≤
          P * grad + Q * base := by
      simpa [P, Q, d, grad, base] using hsq
    calc
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          ((pointwiseTensorCurv (I := I) (M := M) g s S).toSection x)
          ≤ P * grad + Q * base := hsq'
      _ ≤ C ^ 2 * grad + C ^ 2 * base :=
        add_le_add (mul_le_mul_of_nonneg_right hPle hgrad)
          (mul_le_mul_of_nonneg_right hQle hbase)
      _ = C ^ 2 * (base + grad) := by ring

theorem ptCurv_zero_of
    (g : SmoothRiemannianMetric I M) {C0 C1 : ℝ}
    (hR0 : ∀ (x : M) (v w u : TangentSpace I x),
      g.inner x (riemannOp (LeviCivita (I := I) g) x v w u)
          (riemannOp (LeviCivita (I := I) g) x v w u) ≤
        C0 ^ 2 * g.inner x v v * g.inner x w w * g.inner x u u)
    (hC1 : 0 ≤ C1)
    (hR1 : ∀ (x : M) (D X Y Z : TangentSpace I x),
      Real.sqrt (g.inner x (nablaRiemannOp (I := I) g x D X Y Z)
          (nablaRiemannOp (I := I) g x D X Y Z)) ≤
        C1 * Real.sqrt (g.inner x D D) * Real.sqrt (g.inner x X X) *
          Real.sqrt (g.inner x Y Y) * Real.sqrt (g.inner x Z Z))
    (S : SmoothCcTensor g 0 2) :
    ‖pointwiseTensorCurv (I := I) (M := M) g 2 S‖ ≤
      ptCurvZeroC (Module.finrank ℝ E) C0 C1 *
        (‖S‖ + ‖covGrad (I := I) (M := M) g 0 2 S‖) := by
  simpa only [ptCurvZeroC] using
    ptCurv_zero_rank_of (I := I) (M := M) g 2 hR0 hC1 hR1 S

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Pointwise/FirstOrder/Bounds.lean ======
