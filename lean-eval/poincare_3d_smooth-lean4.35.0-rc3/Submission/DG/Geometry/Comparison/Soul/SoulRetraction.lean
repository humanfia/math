-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Bundle/Homotopy.lean, DifferentialGeometry/Geometry/Comparison/Soul/SoulRetraction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Topology.Homotopy.Basic
import Submission.DG.Geometry.Comparison.Soul.SoulDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Bundle/Homotopy.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter
open scoped Topology

namespace VectorBundle

section ScalarMultiplication

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

theorem continuous_totalSpace_smul :
    Continuous (fun q : 𝕜 × TotalSpace F V =>
      (⟨q.2.proj, q.1 • q.2.snd⟩ : TotalSpace F V)) := by
  apply continuous_iff_continuousAt.mpr
  intro q₀
  rw [FiberBundle.continuousAt_totalSpace]
  have hb : Continuous (fun q : 𝕜 × TotalSpace F V => q.2.proj) :=
    (FiberBundle.continuous_proj F V).comp continuous_snd
  refine ⟨hb.continuousAt, ?_⟩
  let e := trivializationAt F V q₀.2.proj
  have he : q₀.2.proj ∈ e.baseSet := mem_baseSet_trivializationAt F V q₀.2.proj
  have hc : ContinuousAt (fun q : 𝕜 × TotalSpace F V => (e q.2).2) q₀ :=
    ((e.toOpenPartialHomeomorph.continuousAt (e.mem_source.mpr he)).comp
      continuous_snd.continuousAt).snd
  apply (continuous_fst.continuousAt.smul hc).congr_of_eventuallyEq
  filter_upwards [hb.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with q hq
  exact (e.linear 𝕜 hq).map_smul q.1 q.2.snd

end ScalarMultiplication

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

def zeroSectionHomotopy :
    ContinuousMap.Homotopy
      (⟨fun z : TotalSpace F V => (⟨z.proj, 0⟩ : TotalSpace F V),
        (Bundle.Trivialization.continuous_zeroSection ℝ).comp
          (FiberBundle.continuous_proj F V)⟩ : C(TotalSpace F V, TotalSpace F V))
      (ContinuousMap.id (TotalSpace F V)) where
  toFun q := ⟨q.2.proj, (q.1 : ℝ) • q.2.snd⟩
  continuous_toFun :=
    (continuous_totalSpace_smul (𝕜 := ℝ) (F := F) (V := V)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  map_zero_left z := by
    change (⟨z.proj, (0 : ℝ) • z.snd⟩ : TotalSpace F V) = ⟨z.proj, 0⟩
    rw [zero_smul]
  map_one_left z := by
    change (⟨z.proj, (1 : ℝ) • z.snd⟩ : TotalSpace F V) = z
    rw [one_smul]

end VectorBundle
end
end
-- ====== end DifferentialGeometry/Bundle/Homotopy.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SoulRetraction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_soul_homotopic_retraction
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvex g S ∧
      relBoundary I S = ∅ ∧ ∃ r : C(M, M),
        range r = S ∧ ContinuousMap.Homotopic r (ContinuousMap.id M) ∧
        ∀ x ∈ S, r x = x := by
  classical
  obtain ⟨S, hconv, hB, hne, hcompact, _hconnected, _hcodim, _hgeodesic, hbundle⟩ :=
    exists_soul_normal_diffeomorph g hEnorm hsec (Classical.arbitrary M)
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  obtain ⟨_hembedding, e, hezero⟩ := hbundle
  let FN := Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ
  let NB := TotalSpace FN (normalBundleFiber g S)
  let r : C(M, M) :=
    ⟨fun x => (e.symm x).proj.1,
      continuous_subtype_val.comp
        ((FiberBundle.continuous_proj FN (normalBundleFiber g S)).comp e.symm.continuous)⟩
  have hfix (x : M) (hx : x ∈ S) : r x = x := by
    let q : S := ⟨x, hx⟩
    have hpreimage : e.symm x = (⟨q, 0⟩ : NB) := by
      calc
        e.symm x = e.symm (e (⟨q, 0⟩ : NB)) := congrArg e.symm (hezero q).symm
        _ = (⟨q, 0⟩ : NB) := e.symm_apply_apply _
    change (e.symm x).proj.1 = x
    rw [hpreimage]
  have hrange : range r = S := by
    apply Subset.antisymm
    · rintro x ⟨y, rfl⟩
      exact (e.symm y).proj.2
    · intro x hx
      exact ⟨x, hfix x hx⟩
  let HN := VectorBundle.zeroSectionHomotopy (F := FN) (V := normalBundleFiber g S)
  let HM : ContinuousMap.Homotopy r (ContinuousMap.id M) :=
    { toFun := fun q => e (HN (q.1, e.symm q.2))
      continuous_toFun := e.continuous.comp
        (HN.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
      map_zero_left := by
        intro x
        change e (HN (0, e.symm x)) = (e.symm x).proj.1
        rw [HN.apply_zero]
        exact hezero (e.symm x).proj
      map_one_left := by
        intro x
        change e (HN (1, e.symm x)) = x
        rw [HN.apply_one]
        exact e.apply_symm_apply x }
  exact ⟨S, hne, hcompact, hconv, hB, r, hrange, ⟨HM⟩, hfix⟩

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SoulRetraction.lean ======
