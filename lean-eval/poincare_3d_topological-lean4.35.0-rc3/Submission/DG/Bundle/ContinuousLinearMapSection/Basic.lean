-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Bundle/Hom/Trace.lean, DifferentialGeometry/Bundle/ContinuousLinearMapSection/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Submission.DG.Bundle.Equiv
import Submission.DG.Bundle.Frame

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Bundle/Hom/Trace.lean ======
section


noncomputable section
open Bundle Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]

theorem ContinuousWithinAt.trace_bundle
    {Z : Type*} [TopologicalSpace Z] {b : Z → M} {s : Set Z} {z₀ : Z}
    {A : ∀ z, V (b z) →L[𝕜] V (b z)}
    (hA : ContinuousWithinAt (fun z =>
      (TotalSpace.mk' (F →L[𝕜] F) (b z) (A z) :
        TotalSpace (F →L[𝕜] F) (fun x => V x →L[𝕜] V x))) s z₀) :
    ContinuousWithinAt (fun z => LinearMap.trace 𝕜 (V (b z)) (A z).toLinearMap) s z₀ := by
  have hcoord := hA
  rw [continuousWithinAt_hom_bundle] at hcoord
  let tr : (F →L[𝕜] F) →L[𝕜] 𝕜 :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.trace 𝕜 F).comp
        (LinearMap.toContinuousLinearMap :
          (F →ₗ[𝕜] F) ≃ₗ[𝕜] F →L[𝕜] F).symm.toLinearMap)
  have hcontinuous : ContinuousWithinAt
      (fun z => tr (ContinuousLinearMap.inCoordinates
        F V F V (b z₀) (b z) (b z₀) (b z) (A z))) s z₀ :=
    tr.continuous.continuousAt.comp_continuousWithinAt hcoord.2
  let e := trivializationAt F V (b z₀)
  have hb : ContinuousWithinAt b s z₀ := hcoord.1
  have hxbase : b z₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V (b z₀)
  have heq (z : Z) (hz : b z ∈ e.baseSet) :
      LinearMap.trace 𝕜 (V (b z)) (A z).toLinearMap =
      tr (ContinuousLinearMap.inCoordinates F V F V (b z₀) (b z) (b z₀) (b z) (A z)) := by
    change LinearMap.trace 𝕜 (V (b z)) (A z).toLinearMap =
      LinearMap.trace 𝕜 F
        (ContinuousLinearMap.inCoordinates F V F V (b z₀) (b z) (b z₀) (b z) (A z)).toLinearMap
    rw [ContinuousLinearMap.inCoordinates_eq hz hz]
    exact (LinearMap.trace_conj' (A z).toLinearMap
      (e.continuousLinearEquivAt 𝕜 (b z) hz).toLinearEquiv).symm
  apply hcontinuous.congr_of_eventuallyEq
  · filter_upwards [hb.eventually (e.open_baseSet.mem_nhds hxbase)] with z hz
    exact heq z hz
  · exact heq z₀ hxbase

theorem ContinuousOn.trace_bundle
    {Z : Type*} [TopologicalSpace Z] {b : Z → M} {s : Set Z}
    {A : ∀ z, V (b z) →L[𝕜] V (b z)}
    (hA : ContinuousOn (fun z =>
      (TotalSpace.mk' (F →L[𝕜] F) (b z) (A z) :
        TotalSpace (F →L[𝕜] F) (fun x => V x →L[𝕜] V x))) s) :
    ContinuousOn (fun z => LinearMap.trace 𝕜 (V (b z)) (A z).toLinearMap) s :=
  fun z hz => (hA z hz).trace_bundle


end

open Bundle Filter in
open scoped Manifold ContDiff Topology in
theorem ContMDiffAt.trace_bundle
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle 𝕜 F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
    {n : ℕ∞ω} {b : P → M} {A : ∀ p : P, V (b p) →L[𝕜] V (b p)} {p : P}
    (hA : ContMDiffAt IP (I.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun q => (⟨b q, A q⟩ : TotalSpace (F →L[𝕜] F)
        (fun y : M => V y →L[𝕜] V y))) p) :
    ContMDiffAt IP 𝓘(𝕜) n
      (fun q => LinearMap.trace 𝕜 (V (b q)) (A q).toLinearMap) p := by
  have hcoord := (contMDiffAt_hom_bundle
    (f := fun q => (⟨b q, A q⟩ : TotalSpace (F →L[𝕜] F)
      (fun y : M => V y →L[𝕜] V y)))).mp hA
  let tr : (F →L[𝕜] F) →L[𝕜] 𝕜 :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.trace 𝕜 F).comp
        (LinearMap.toContinuousLinearMap :
          (F →ₗ[𝕜] F) ≃ₗ[𝕜] F →L[𝕜] F).symm.toLinearMap)
  have hsmooth : ContMDiffAt IP 𝓘(𝕜) n
      (fun q => tr (ContinuousLinearMap.inCoordinates
        F V F V (b p) (b q) (b p) (b q) (A q))) p :=
    tr.contMDiff.contMDiffAt.comp p hcoord.2
  refine hsmooth.congr_of_eventuallyEq ?_
  have hxbase : b p ∈ (trivializationAt F V (b p)).baseSet :=
    mem_baseSet_trivializationAt F V (b p)
  filter_upwards [hcoord.1.continuousAt
    ((trivializationAt F V (b p)).open_baseSet.mem_nhds hxbase)] with q hq
  change LinearMap.trace 𝕜 (V (b q)) (A q).toLinearMap =
    LinearMap.trace 𝕜 F
      (ContinuousLinearMap.inCoordinates F V F V (b p) (b q) (b p) (b q) (A q)).toLinearMap
  rw [ContinuousLinearMap.inCoordinates_eq hq hq]
  let e := (trivializationAt F V (b p)).continuousLinearEquivAt 𝕜 (b q) hq
  exact (LinearMap.trace_conj' (A q).toLinearMap e.toLinearEquiv).symm
end
-- ====== end DifferentialGeometry/Bundle/Hom/Trace.lean ======

-- ====== begin DifferentialGeometry/Bundle/ContinuousLinearMapSection/Basic.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contMDiff_continuousLinearMap_section_of_apply
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
    [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
    [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    [T2Space M]
    (φ : ∀ x : M, TangentSpace I x →L[ℝ] V₂ x)
    (h : ∀ (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      ContMDiff I (I.prod 𝓘(ℝ, F₂)) ∞
        (fun x => TotalSpace.mk' F₂ (E := V₂) x (φ x (Y x)))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F₂)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] F₂)
        (E := fun x : M => TangentSpace I x →L[ℝ] V₂ x) x (φ x)) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_pointwise (IB := I) (X := M)
  intro v
  let e₁ := trivializationAt E (TangentSpace I : M → Type _) x₀
  let e₂ := trivializationAt F₂ V₂ x₀
  let b := Module.finBasis ℝ E
  have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have he₂ : x₀ ∈ e₂.baseSet := mem_baseSet_trivializationAt F₂ V₂ x₀
  have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
  obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
  have hφY : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, F₂)) ∞
      (fun x => TotalSpace.mk' F₂ (E := V₂) x (φ x (Y i x))) := fun i => h (Y i)
  have hφY_fiber : ∀ i, ContMDiffAt I 𝓘(ℝ, F₂) ∞
      (fun x => (e₂ ⟨x, φ x (Y i x)⟩).2) x₀ := fun i => by
    have hi := (contMDiffAt_section (F := F₂) (E := V₂) x₀).mp ((hφY i) x₀)
    simpa [e₂, trivializationAt] using hi
  have hsum : ContMDiffAt I 𝓘(ℝ, F₂) ∞
      (fun x => ∑ i, b.repr v i • (e₂ ⟨x, φ x (Y i x)⟩).2) x₀ := by
    apply ContMDiffAt.sum
    intro i _
    have hc : ContMDiffAt I 𝓘(ℝ) ∞ (fun _ : M => (b.repr v i : ℝ)) x₀ :=
      contMDiffAt_const
    exact hc.smul (hφY_fiber i)
  refine hsum.congr_of_eventuallyEq ?_
  have h_base₁ : ∀ᶠ x in 𝓝 x₀, x ∈ e₁.baseSet :=
    e₁.open_baseSet.mem_nhds he₁
  have h_base₂ : ∀ᶠ x in 𝓝 x₀, x ∈ e₂.baseSet :=
    e₂.open_baseSet.mem_nhds he₂
  filter_upwards [h_base₁, h_base₂, hY] with x hx₁ hx₂ hYx
  have hv_decomp : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
  have h_inCoord :
      (ContinuousLinearMap.inCoordinates E (TangentSpace I) F₂ V₂ x₀ x x₀ x (φ x)) v =
      e₂.continuousLinearMapAt ℝ x ((φ x) (e₁.symmL ℝ x v)) := rfl
  rw [h_inCoord]
  have h₁ : e₁.symmL ℝ x v = ∑ i, (b.repr v) i • e₁.symmL ℝ x (b i) := by
    conv_lhs => rw [hv_decomp]
    rw [map_sum]; congr 1; ext i; rw [map_smul]
  have h₂ : (φ x) (∑ i, (b.repr v) i • e₁.symmL ℝ x (b i)) =
      ∑ i, (b.repr v) i • (φ x) (e₁.symmL ℝ x (b i)) := by
    rw [map_sum]; congr 1; ext i; rw [map_smul]
  have h₃ : e₂.continuousLinearMapAt ℝ x
        (∑ i, (b.repr v) i • (φ x) (e₁.symmL ℝ x (b i))) =
      ∑ i, (b.repr v) i • e₂.continuousLinearMapAt ℝ x ((φ x) (e₁.symmL ℝ x (b i))) := by
    rw [map_sum]; congr 1; ext i; rw [map_smul]
  rw [h₁, h₂, h₃]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  have h_lf : e₁.symmL ℝ x (b i) = (Y i) x := by
    rw [hYx i]
    rw [Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
    exact e₁.symmL_apply hx₁ _
  rw [h_lf]
  change (Trivialization.continuousLinearMapAt ℝ e₂ x) ((φ x) ((Y i) x)) = _
  rw [show ⇑(e₂.continuousLinearMapAt ℝ x) = ⇑(e₂.linearMapAt ℝ x) from rfl,
    e₂.coe_linearMapAt_of_mem hx₂]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem contMDiffAt_linearMap_trace
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    {n : ℕ∞ω} (A : ∀ x : M, V x →L[ℝ] V x) {x : M}
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x : M => (⟨x, A x⟩ : TotalSpace (F →L[ℝ] F)
        (fun y : M => V y →L[ℝ] V y))) x) :
    ContMDiffAt I 𝓘(ℝ) n
      (fun y : M => LinearMap.trace ℝ (V y) (A y).toLinearMap) x := by
  exact hA.trace_bundle


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem contMDiff_linearMap_trace
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    {n : ℕ∞ω} (A : ∀ x : M, V x →L[ℝ] V x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x : M => (⟨x, A x⟩ : TotalSpace (F →L[ℝ] F)
        (fun y : M => V y →L[ℝ] V y)))) :
    ContMDiff I 𝓘(ℝ) n
      (fun x : M => LinearMap.trace ℝ (V x) (A x).toLinearMap) :=
  fun x => contMDiffAt_linearMap_trace A (hA x)

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Bundle/ContinuousLinearMapSection/Basic.lean ======
