-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Soul/SmoothLocalInverse.lean, DifferentialGeometry/Geometry/Comparison/Soul/NormalExponential.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.InverseFunctionTheorem.Basic
import Submission.DG.Geometry.Comparison.Soul.NormalBundle
import Submission.DG.Geometry.Comparison.Soul.NormalSplitting
import Submission.DG.Geometry.Comparison.Soul.NormalExpDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SmoothLocalInverse.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Topology

section Model

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]

private theorem eventually_isInvertible_fderiv {G : E → F} {V : Set E} {x : E}
    (hV : IsOpen V) (hx : x ∈ V) (hG : ContDiffOn ℝ ∞ G V)
    (hinv : (fderiv ℝ G x).IsInvertible) :
    ∀ᶠ y in 𝓝 x, (fderiv ℝ G y).IsInvertible := by
  obtain ⟨e, he⟩ := hinv
  have hinv_nhds : {L : E →L[ℝ] F | L.IsInvertible} ∈ 𝓝 (fderiv ℝ G x) := by
    rw [← he]
    exact e.nhds
  exact ((hG.contDiffAt (hV.mem_nhds hx)).continuousAt_fderiv (by simp)).preimage_mem_nhds
    hinv_nhds

end Model

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def smoothExtChart (x : M) : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ where
  toPartialEquiv := extChartAt I x
  open_source := isOpen_extChartAt_source x
  open_target := isOpen_extChartAt_target x
  contMDiffOn_toFun := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := x))
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm x

variable [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {f : M → N} {x : M}

theorem isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible {U : Set M}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ContMDiffOn I J ∞ f U)
    (hinv : (fderiv ℝ (writtenInExtChartAt I J x f) (extChartAt I x x)).IsInvertible) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  let c := smoothExtChart (I := I) x
  let d := smoothExtChart (I := J) (f x)
  let V : Set E := c.target ∩ (c.symm : E → M) ⁻¹' (U ∩ f ⁻¹' d.source)
  let K : E → F := fun z => d (f (c.symm z))
  have hV : IsOpen V :=
    c.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage c.open_target
      (hf.continuousOn.isOpen_inter_preimage hU d.open_source)
  have hxc : x ∈ c.source := mem_extChartAt_source x
  have hcxV : c x ∈ V := by
    refine ⟨c.toPartialEquiv.map_source hxc, ?_⟩
    change c.toPartialEquiv.symm (c.toPartialEquiv x) ∈ U ∩ f ⁻¹' d.source
    rw [c.toPartialEquiv.left_inv hxc]
    exact ⟨hx, mem_extChartAt_source (f x)⟩
  have hK : ContDiffOn ℝ ∞ K V := by
    exact (d.contMDiffOn_toFun.comp
      (hf.comp (s := V) (c.contMDiffOn_invFun.mono inter_subset_left)
        (fun _ hz => hz.2.1)) (fun _ hz => hz.2.2)).contDiffOn
  have hinvK : (fderiv ℝ K (c x)).IsInvertible := hinv
  have hevent := eventually_isInvertible_fderiv hV hcxV hK hinvK
  have hgood : {z : E | (fderiv ℝ K z).IsInvertible} ∩ V ∈ 𝓝 (c x) :=
    inter_mem hevent (hV.mem_nhds hcxV)
  obtain ⟨W, hWsub, hW, hcxW⟩ := mem_nhds_iff.mp hgood
  apply DifferentialGeometry.Coordinates.isLocalDiffeomorphAt_of_coordinates
    c d hW hxc hcxW
  · intro z hz
    exact (hWsub hz).2.2.2
  · exact hK.mono (fun _ hz => (hWsub hz).2)
  · intro z hz
    exact (hWsub hz).1

theorem isLocalDiffeomorphAt_of_contMDiff_of_hasMFDerivAt
    (hf : ContMDiff I J ∞ f)
    (e : TangentSpace I x ≃L[ℝ] TangentSpace J (f x))
    (hdf : HasMFDerivAt I J f x
      (e : TangentSpace I x →L[ℝ] TangentSpace J (f x))) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  let eModel : E ≃L[ℝ] F := e
  have hchart := hdf.2
  change HasFDerivWithinAt (writtenInExtChartAt I J x f) (eModel : E →L[ℝ] F)
    (range I) (extChartAt I x x) at hchart
  rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at hchart
  exact isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible
    isOpen_univ (mem_univ x) hf.contMDiffOn ⟨eModel, hchart.fderiv.symm⟩

end Manifold

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SmoothLocalInverse.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/NormalExponential.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold BigOperators
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
  {S : Set M}

local notation "FB" => (Fin (maxSliceDim I S) → ℝ)
local notation "FN" => (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
local notation "IB" => 𝓘(ℝ, FB)
local notation "IN" => ModelWithCorners.prod
  (modelWithCornersSelf ℝ (Fin (maxSliceDim I S) → ℝ))
  (modelWithCornersSelf ℝ (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ))

def normalExp (S : Set M) :
    TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
      (normalBundleFiber (I := I) g S) → M :=
  fun z => expMapIntrinsic (I := I) g hEnorm z.proj.1 z.snd.1

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
@[simp] theorem normalExp_zero (p : S) :
    normalExp (I := I) g hEnorm S ⟨p, 0⟩ = p.1 :=
  expMapIntrinsic_zero (I := I) g hEnorm p.1

theorem normalExp_contMDiff (hconv : IsTotallyConvex (I := I) g S)
    (hB : relBoundary I S = ∅) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    ContMDiff IN I ∞ (normalExp (I := I) g hEnorm S) := by
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  exact (intrinsicExp_smooth (I := I) g hEnorm).comp
    (normalBundleInclusion_contMDiff g hEnorm hconv hB)

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
private theorem tangentChartExp_fixed_base (p : M) (v : E) :
    tangentChartExp (I := I) g hEnorm p (extChartAt I p p, v) =
      extChartAt I p (expMapIntrinsic (I := I) g hEnorm p v) := by
  let z : TangentBundle I M := ⟨p, (0 : E)⟩
  let w : TangentBundle I M := ⟨p, v⟩
  have hw : w ∈ (extChartAt I.tangent z).source := by
    rw [extChartAt_source]
    exact (mem_chartAt_modelProd_zero_source_iff (I := I) p w).mpr (mem_chart_source H p)
  have hc : extChartAt I.tangent z w = (extChartAt I p p, v) := by
    rw [TangentBundle.extChartAt_tangent_zero_apply_chartFiber (I := I) p
      (p := w) (mem_chart_source H p)]
    exact Prod.ext rfl (chartFiberCoord_mk_self (I := I) p v)
  have hi : (extChartAt I.tangent z).symm (extChartAt I p p, v) = w := by
    rw [← hc]
    exact (extChartAt I.tangent z).left_inv hw
  rw [tangentChartExp_apply]
  change extChartAt I p
    (expMapIntrinsic (I := I) g hEnorm
      ((extChartAt I.tangent z).symm (extChartAt I p p, v)).proj
      ((extChartAt I.tangent z).symm (extChartAt I p p, v)).snd) = _
  rw [hi]

theorem normalExp_isLocalDiffeomorphAt_zero
    (hconv : IsTotallyConvex (I := I) g S) (hB : relBoundary I S = ∅) (p : S) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    IsLocalDiffeomorphAt IN I ∞ (normalExp (I := I) g hEnorm S) ⟨p, 0⟩ := by
  classical
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  let z₀ : TotalSpace FN (normalBundleFiber (I := I) g S) := ⟨p, 0⟩
  let f := normalExp (I := I) g hEnorm S
  let cB := extChartAt IB p
  let cN := extChartAt IN z₀
  let e := trivializationAt FN (normalBundleFiber (I := I) g S) p
  let u₀ : FB := cB p
  let G : FB × FN → E := fun z => extChartAt I p.1 (f (cN.symm z))
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt FN (normalBundleFiber g S) p
  have hzero : f z₀ = p.1 := normalExp_zero g hEnorm p
  have hq₀ : cB.symm u₀ = p := cB.left_inv (mem_extChartAt_source p)
  have hc₀ : cN z₀ = (u₀, 0) := by
    change extChartAt IN z₀ z₀ = _
    rw [FiberBundle.extChartAt]
    change (cB (e z₀).1, (e z₀).2) = _
    have he : e z₀ = (p, 0) := e.zeroSection ℝ hp
    rw [he]
  have hG : writtenInExtChartAt IN I z₀ f = G := by
    simp only [writtenInExtChartAt, hzero]
    rfl
  have hf : ContMDiff IN I ∞ f := normalExp_contMDiff g hEnorm hconv hB
  let D : (FB × FN) →L[ℝ] E := mfderiv IN I f z₀
  have hD : HasFDerivAt G D (u₀, 0) := by
    have hd := (hf.mdifferentiable (by simp) z₀).hasMFDerivAt.2
    change HasFDerivWithinAt (writtenInExtChartAt IN I z₀ f) D
      (range IN) (cN z₀) at hd
    rwa [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ, hG, hc₀] at hd
  let L : FB →L[ℝ] E := mfderiv IB I (Subtype.val : S → M) p
  let σ : FB → E := writtenInExtChartAt IB I p (Subtype.val : S → M)
  have hL : HasFDerivAt σ L u₀ := by
    have hd := ((embeddedSlice_inclusion_contMDiff hS p).mdifferentiableAt
      (by simp)).hasMFDerivAt.2
    change HasFDerivWithinAt σ L (range IB) u₀ at hd
    rwa [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at hd
  let n : FN ≃L[ℝ] normalBundleFiber (I := I) g S p :=
    (e.continuousLinearEquivAt ℝ p hp).symm
  let N : FN →L[ℝ] E := (normalSpace (I := I) g S p.1).subtypeL.comp n.toContinuousLinearMap
  obtain ⟨F, W, hF, hpW, heW, hframe⟩ :=
    exists_normalBundle_trivializationAt_frame g hEnorm hconv hB p
  have hformula {u : FB} (hu : (cB.symm u).1 ∈ W) (v : FN) :
      G (u, v) = extChartAt I p.1
        (expMapIntrinsic (I := I) g hEnorm (cB.symm u).1
          (∑ j, v j • gradFun (I := I) g (F j) (cB.symm u).1)) := by
    have hq : cB.symm u ∈ e.baseSet := by
      change cB.symm u ∈ (trivializationAt FN (normalBundleFiber g S) p).baseSet
      rwa [heW]
    have hsymm : cN.symm (u, v) = ⟨cB.symm u, e.symm (cB.symm u) v⟩ := by
      change (extChartAt IN z₀).symm (u, v) = _
      rw [FiberBundle.extChartAt]
      exact (e.mk_symm hq v).symm
    change extChartAt I p.1 (f (cN.symm (u, v))) = _
    rw [hsymm]
    change extChartAt I p.1 (expMapIntrinsic (I := I) g hEnorm (cB.symm u).1
      (e.symm (cB.symm u) v).1) = _
    rw [hframe (cB.symm u) hu v]
  have hW : ∀ᶠ u in 𝓝 u₀, (cB.symm u).1 ∈ W := by
    have hψ : ContinuousAt (fun u : FB => (cB.symm u).1) u₀ :=
      continuous_subtype_val.continuousAt.comp (continuousAt_extChartAt_symm p)
    exact hψ (by simpa only [hq₀] using hF.isOpen.mem_nhds hpW)
  have hbase : (fun u : FB => G (u, 0)) =ᶠ[𝓝 u₀] σ := by
    filter_upwards [hW] with u hu
    rw [hformula hu]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, expMapIntrinsic_zero]
    rfl
  have hfiber : (fun v : FN => G (u₀, v)) =ᶠ[𝓝 (0 : FN)]
      (fun v : FN => tangentChartExp (I := I) g hEnorm p.1 (extChartAt I p.1 p.1, N v)) := by
    filter_upwards with v
    have hu : (cB.symm u₀).1 ∈ W := by rwa [hq₀]
    rw [hformula hu v, hq₀]
    rw [← hframe p hpW v]
    exact (tangentChartExp_fixed_base g hEnorm p.1 (N v)).symm
  have hleft : D.comp ((ContinuousLinearMap.id ℝ FB).prod (0 : FB →L[ℝ] FN)) = L := by
    have hι : HasFDerivAt (fun u : FB => (u, (0 : FN)))
        ((ContinuousLinearMap.id ℝ FB).prod (0 : FB →L[ℝ] FN)) u₀ :=
      (hasFDerivAt_id u₀).prodMk (hasFDerivAt_const (0 : FN) u₀)
    exact ((hD.comp u₀ hι).congr_of_eventuallyEq hbase.symm).unique hL
  have hright : D.comp ((0 : FN →L[ℝ] FB).prod (ContinuousLinearMap.id ℝ FN)) = N := by
    have hι : HasFDerivAt (fun v : FN => (u₀, v))
        ((0 : FN →L[ℝ] FB).prod (ContinuousLinearMap.id ℝ FN)) (0 : FN) :=
      (hasFDerivAt_const u₀ (0 : FN)).prodMk (hasFDerivAt_id (0 : FN))
    have hlaunch : HasFDerivAt (fun v : FN => (extChartAt I p.1 p.1, N v))
        ((0 : FN →L[ℝ] E).prod N) (0 : FN) :=
      (hasFDerivAt_const (extChartAt I p.1 p.1) (0 : FN)).prodMk N.hasFDerivAt
    have he : HasFDerivAt (tangentChartExp (I := I) g hEnorm p.1)
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
        (extChartAt I p.1 p.1, N 0) := by
      simpa only [map_zero] using tangentChartExp_hasFDerivAt_zero (I := I) g hEnorm p.1
    have hN : HasFDerivAt
        (fun v : FN => tangentChartExp (I := I) g hEnorm p.1 (extChartAt I p.1 p.1, N v))
        N (0 : FN) := by
      apply (he.comp (0 : FN) hlaunch).congr_fderiv
      apply ContinuousLinearMap.ext
      intro v
      change (0 : E) + N v = N v
      exact zero_add _
    exact ((hD.comp (0 : FN) hι).congr_of_eventuallyEq hfiber.symm).unique hN
  let A : (FB × FN) ≃L[ℝ] E :=
    ((ContinuousLinearEquiv.refl ℝ FB).prodCongr n).trans (normalSplitting g hS p)
  have hA (v : FB) (w : FN) : A (v, w) = L v + N w := by
    change normalSplitting g hS p (v, n w) = _
    exact normalSplitting_apply g hS p v (n w)
  have hDA : D = A.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, w⟩
    have hl : D (v, 0) = L v := congrArg (fun Q : FB →L[ℝ] E => Q v) hleft
    have hr : D (0, w) = N w := congrArg (fun Q : FN →L[ℝ] E => Q w) hright
    calc
      D (v, w) = D ((v, 0) + (0, w)) := by simp only [Prod.mk_add_mk, add_zero, zero_add]
      _ = D (v, 0) + D (0, w) := D.map_add _ _
      _ = L v + N w := by rw [hl, hr]
      _ = A (v, w) := (hA v w).symm
  change IsLocalDiffeomorphAt IN I ∞ f z₀
  apply isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible
    isOpen_univ (mem_univ z₀) hf.contMDiffOn
  rw [hG, hc₀]
  exact ⟨A, (hD.fderiv.trans hDA).symm⟩

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/NormalExponential.lean ======
