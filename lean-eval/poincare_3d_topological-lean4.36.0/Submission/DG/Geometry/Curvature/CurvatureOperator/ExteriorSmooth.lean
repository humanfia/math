-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/InjectiveRegularity.lean, DifferentialGeometry/Bundle/Hom/InjectiveRegularity.lean, DifferentialGeometry/Geometry/Metric/ExteriorEndomorphismBundle.lean, DifferentialGeometry/Geometry/Metric/ExteriorEndomorphismRegularity.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/ExteriorSmooth.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Submission.DG.Bundle.Hom.Regularity
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Submission.DG.Geometry.Metric.ExteriorEndomorphism
import Submission.DG.Geometry.Metric.ExteriorPowerRiemannian
import Submission.DG.Geometry.Metric.ExteriorPowerDualityBundle
import Submission.DG.Tensor.Multilinear.Bundle.Basis
import Submission.DG.Geometry.Connection.Realization.SmoothSections
import Submission.DG.Tensor.Multilinear.Bundle.Fiber
import Submission.DG.Geometry.Curvature.CurvatureOperator.ExteriorRepresentation
import Submission.DG.Geometry.Metric.SelfAdjointSubbundle
import Submission.DG.Bundle.SmoothSubbundle.VectorBundle
import Submission.DG.Bundle.ContinuousLinearMapSection.Spacetime

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/InjectiveRegularity.lean ======
section


set_option autoImplicit false

open Filter Set
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {n : ℕ∞ω} {A : M → F →L[𝕜] G} {f : M → F} {x : M}

theorem ContMDiffWithinAt.of_clm_apply_of_injective
    {A : M → F →L[𝕜] G} {f : M → F} {u : Set M}
    (hA : ContMDiffWithinAt I 𝓘(𝕜, F →L[𝕜] G) n A u x)
    (hAf : ContMDiffWithinAt I 𝓘(𝕜, G) n (fun q => A q (f q)) u x)
    (hinj : Function.Injective (A x)) : ContMDiffWithinAt I 𝓘(𝕜, F) n f u x := by
  let _ : FiniteDimensional 𝕜 F := FiniteDimensional.of_injective (A x).toLinearMap hinj
  let _ : CompleteSpace F := FiniteDimensional.complete 𝕜 F
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (A x).toLinearMap
    (LinearMap.ker_eq_bot_of_injective hinj)
  let B := L.toContinuousLinearMap
  have hBA : B.comp (A x) = ContinuousLinearMap.id 𝕜 F :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v
  let D := fun q => B.comp (A q)
  have hD : ContMDiffWithinAt I 𝓘(𝕜, F →L[𝕜] F) n D u x :=
    contMDiffWithinAt_const.clm_comp hA
  have hDp : (D x).IsInvertible := by
    rw [show D x = ContinuousLinearMap.id 𝕜 F from hBA]
    exact ⟨.refl 𝕜 F, rfl⟩
  have hInv := hDp.contDiffAt_map_inverse.comp_contMDiffWithinAt hD
  have h := hInv.clm_apply (B.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hAf)
  apply h.congr_of_eventuallyEq
  · have hunit : ∀ᶠ q in 𝓝[u] x, IsUnit (D q) :=
      hD.continuousWithinAt (Units.isOpen.mem_nhds
        (by rw [show D x = ContinuousLinearMap.id 𝕜 F from hBA]; exact isUnit_one))
    filter_upwards [hunit] with q hq
    have hi : (D q).IsInvertible := ⟨ContinuousLinearEquiv.ofUnit hq.unit, hq.unit_spec⟩
    exact (hi.inverse_apply_self (f q)).symm
  · exact (hDp.inverse_apply_self (f x)).symm

theorem ContMDiffAt.of_clm_apply_of_injective
    (hA : ContMDiffAt I 𝓘(𝕜, F →L[𝕜] G) n A x)
    (hAf : ContMDiffAt I 𝓘(𝕜, G) n (fun y => A y (f y)) x)
    (hinj : Function.Injective (A x)) : ContMDiffAt I 𝓘(𝕜, F) n f x := by
  exact contMDiffWithinAt_univ.mp
    (hA.contMDiffWithinAt.of_clm_apply_of_injective hAf.contMDiffWithinAt hinj)

theorem ContMDiff.of_clm_apply_of_injective
    (hA : ContMDiff I 𝓘(𝕜, F →L[𝕜] G) n A)
    (hAf : ContMDiff I 𝓘(𝕜, G) n (fun y => A y (f y)))
    (hinj : ∀ y, Function.Injective (A y)) : ContMDiff I 𝓘(𝕜, F) n f :=
  fun y => (hA y).of_clm_apply_of_injective (hAf y) (hinj y)

theorem ContMDiffOn.of_clm_apply_of_injective
    {u : Set M}
    (hA : ContMDiffOn I 𝓘(𝕜, F →L[𝕜] G) n A u)
    (hAf : ContMDiffOn I 𝓘(𝕜, G) n (fun y => A y (f y)) u)
    (hinj : ∀ y ∈ u, Function.Injective (A y)) : ContMDiffOn I 𝓘(𝕜, F) n f u :=
  fun y hy => (hA y hy).of_clm_apply_of_injective (hAf y hy) (hinj y hy)
end
-- ====== end DifferentialGeometry/Topology/Manifold/InjectiveRegularity.lean ======

-- ====== begin DifferentialGeometry/Bundle/Hom/InjectiveRegularity.lean ======
section


set_option autoImplicit false

open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [FiberBundle G W] [VectorBundle 𝕜 G W]
  {n : ℕ∞ω} {A : ∀ x, V x →L[𝕜] W x} {s : ∀ x, V x} {x : M}

section Map

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {J : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {b : P → M} {A : ∀ p, V (b p) →L[𝕜] W (b p)}
  {s : ∀ p, V (b p)} {p : P}

theorem ContMDiffWithinAt.of_clm_bundle_apply_of_injective
    {u : Set P}
    (hA : ContMDiffWithinAt J (I.prod 𝓘(𝕜, F →L[𝕜] G)) n
      (fun q => TotalSpace.mk' (F →L[𝕜] G) (E := fun x => V x →L[𝕜] W x) (b q) (A q)) u p)
    (hAs : ContMDiffWithinAt J (I.prod 𝓘(𝕜, G)) n
      (fun q => TotalSpace.mk' G (E := W) (b q) (A q (s q))) u p)
    (hinj : Function.Injective (A p)) :
    ContMDiffWithinAt J (I.prod 𝓘(𝕜, F)) n (fun q => TotalSpace.mk' F (E := V) (b q) (s q)) u p := by
  let e := trivializationAt F V (b p)
  let f := trivializationAt G W (b p)
  let B := fun q => ContinuousLinearMap.inCoordinates F V G W (b p) (b q) (b p) (b q) (A q)
  let vcoord := fun q => (e ⟨b q, s q⟩).2
  have hAB := (contMDiffWithinAt_hom_bundle _).mp hA
  have hB : ContMDiffWithinAt J 𝓘(𝕜, F →L[𝕜] G) n B u p := hAB.2
  have hBu : ContMDiffWithinAt J 𝓘(𝕜, G) n (fun q => B q (vcoord q)) u p := by
    have h := (contMDiffWithinAt_totalSpace.mp hAs).2
    apply h.congr_of_eventuallyEq
    · filter_upwards [hAB.1.continuousWithinAt (e.open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F V (b p))),
        hAB.1.continuousWithinAt (f.open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt G W (b p)))] with q he hf
      dsimp only [B, vcoord, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 e he]
      rw [e.symmL_continuousLinearMapAt he]
      exact Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 f hf _
    · dsimp only [B, vcoord, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 e
        (mem_baseSet_trivializationAt F V (b p))]
      rw [e.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt F V (b p))]
      exact Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 f
        (mem_baseSet_trivializationAt G W (b p)) _
  have hBi : Function.Injective (B p) := by
    dsimp only [B]
    rw [ContinuousLinearMap.inCoordinates_eq
      (mem_baseSet_trivializationAt F V (b p)) (mem_baseSet_trivializationAt G W (b p))]
    exact (f.continuousLinearEquivAt 𝕜 (b p) (mem_baseSet_trivializationAt G W (b p))).injective.comp
      (hinj.comp (e.continuousLinearEquivAt 𝕜 (b p)
        (mem_baseSet_trivializationAt F V (b p))).symm.injective)
  rw [contMDiffWithinAt_totalSpace]
  exact ⟨hAB.1, hB.of_clm_apply_of_injective hBu hBi⟩

theorem ContMDiffOn.of_clm_bundle_apply_of_injective
    {u : Set P}
    (hA : ContMDiffOn J (I.prod 𝓘(𝕜, F →L[𝕜] G)) n
      (fun q => TotalSpace.mk' (F →L[𝕜] G)
        (E := fun x => V x →L[𝕜] W x) (b q) (A q)) u)
    (hAs : ContMDiffOn J (I.prod 𝓘(𝕜, G)) n
      (fun q => TotalSpace.mk' G (E := W) (b q) (A q (s q))) u)
    (hinj : ∀ q ∈ u, Function.Injective (A q)) :
    ContMDiffOn J (I.prod 𝓘(𝕜, F)) n (fun q => TotalSpace.mk' F (E := V) (b q) (s q)) u :=
  fun q hq => (hA q hq).of_clm_bundle_apply_of_injective (hAs q hq) (hinj q hq)

end Map

theorem ContMDiffAt.of_clm_bundle_apply_of_injective
    (hA : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) n
      (fun y => TotalSpace.mk' (F →L[𝕜] G) y (A y)) x)
    (hAs : ContMDiffAt I (I.prod 𝓘(𝕜, G)) n
      (fun y => TotalSpace.mk' G y (A y (s y))) x)
    (hinj : Function.Injective (A x)) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun y => TotalSpace.mk' F y (s y)) x := by
  exact contMDiffWithinAt_univ.mp
    (hA.contMDiffWithinAt.of_clm_bundle_apply_of_injective
      hAs.contMDiffWithinAt hinj)

theorem ContMDiff.of_clm_bundle_apply_of_injective
    (hA : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) n
      (fun y => TotalSpace.mk' (F →L[𝕜] G) y (A y)))
    (hAs : ContMDiff I (I.prod 𝓘(𝕜, G)) n
      (fun y => TotalSpace.mk' G y (A y (s y))))
    (hinj : ∀ y, Function.Injective (A y)) :
    ContMDiff I (I.prod 𝓘(𝕜, F)) n (fun y => TotalSpace.mk' F y (s y)) :=
  fun y => (hA y).of_clm_bundle_apply_of_injective (hAs y) (hinj y)
end
-- ====== end DifferentialGeometry/Bundle/Hom/InjectiveRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ExteriorEndomorphismBundle.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open scoped Bundle Manifold ContDiff Topology RealInnerProductSpace

namespace Bundle.ExteriorPower

variable {B : Type*} [TopologicalSpace B]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (V : B → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB B]

theorem contMDiffAt_ιMulti (k : ℕ) (n : ℕ∞ω) (Y : Fin k → ∀ x, V x) {x : B}
    (hY : ∀ i, ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y => (⟨y, Y i y⟩ : TotalSpace F V)) x) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    ContMDiffAt IB (IB.prod 𝓘(ℝ, ⋀[ℝ]^k F)) n
      (fun y => (⟨y, exteriorPower.ιMulti ℝ k (fun i => Y i y)⟩ :
        TotalSpace (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)))) x := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  rw [contMDiffAt_section]
  have hYc := fun i => (contMDiffAt_section _).mp (hY i)
  have hpi : ContMDiffAt IB 𝓘(ℝ, Fin k → F) n
      (fun y i => (trivializationAt F V x ⟨y, Y i y⟩).2) x :=
    contMDiffAt_pi_space.mpr hYc
  have h := ((exteriorPower.contDiff_ιMulti (E := F) k n).contMDiff.contMDiffAt).comp x hpi
  apply h.congr_of_eventuallyEq
  let e := trivializationAt F V x
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)] with y hy
  rw [trivializationAt_eq F V k x, trivialization_apply,
    exteriorPower.map_apply_ιMulti]
  change exteriorPower.ιMulti ℝ k
      (fun i => e.continuousLinearMapAt ℝ y (Y i y)) =
    exteriorPower.ιMulti ℝ k (fun i => (e ⟨y, Y i y⟩).2)
  apply congrArg (exteriorPower.ιMulti ℝ k)
  funext i
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy (Y i y)

variable {n : ℕ∞ω} [ContMDiffVectorBundle n F V IB]
  [IsContMDiffRiemannianBundle IB n F V]

theorem contMDiff_endomorphismTensor (k : ℕ) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    ∀ (R : ∀ x, (⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x)),
    ContMDiff IB (IB.prod 𝓘(ℝ, (⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F)) n
      (fun x => TotalSpace.mk' ((⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F) x (R x)) →
    ContMDiff IB
      (IB.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin (k + k) => F) ℝ)) n
      (fun x => TotalSpace.mk'
        (ContinuousMultilinearMap ℝ (fun _ : Fin (k + k) => F) ℝ)
        (E := Bundle.continuousMultilinearMap ℝ (k + k) F V) x
        (exteriorPower.endomorphismTensor k (R x))) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  let := contMDiffVectorBundle (IB := IB) (n := n) F V k
  let := isContMDiffRiemannianBundle (IB := IB) (n := n) F V k
  intro R hR
  let b := Module.finBasis ℝ F
  rw [DifferentialGeometry.Tensor.Multilinear.contMDiff_multilinearSection_iff_coord V n b]
  intro σ x
  let e := trivializationAt F V x
  let Y (i : Fin (k + k)) := e.localFrame b (σ i)
  have hY (i) : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (T% (Y i)) x :=
    contMDiffAt_localFrame_of_mem (I := IB) n e b (σ i) (mem_baseSet_trivializationAt F V x)
  have hleft := contMDiffAt_ιMulti F V k n (fun i => Y (Fin.castAdd k i))
    (fun i => hY (Fin.castAdd k i))
  have hright := contMDiffAt_ιMulti F V k n (fun i => Y (Fin.natAdd k i))
    (fun i => hY (Fin.natAdd k i))
  have h := ((hR x).clm_bundle_apply hleft).inner_bundle hright
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)] with y hy
  rw [DifferentialGeometry.Tensor.Multilinear.continuousMultilinearMap_basis_repr]
  change exteriorPower.endomorphismTensor k (R y)
      (fun i => e.symmL ℝ y (b (σ i))) = _
  rw [exteriorPower.endomorphismTensor_apply]
  simp only [Y, Trivialization.localFrame_apply_of_mem_baseSet e b hy,
    Trivialization.basisAt, Module.Basis.map_apply,
    Trivialization.symmL_apply _ hy]
  rfl

end Bundle.ExteriorPower
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ExteriorEndomorphismBundle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ExteriorEndomorphismRegularity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open scoped Bundle Manifold ContDiff Topology RealInnerProductSpace

namespace Bundle.ExteriorPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

def endomorphismTensorHom (k : ℕ) (x : M) :
    letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
    ((⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x)) →L[ℝ]
      Bundle.continuousMultilinearMap ℝ (k + k) F V x := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  exact
    { exteriorPower.endomorphismTensorLinear (E := V x) k with
      cont := by
        rw [show (instTopologicalSpaceContinuousMultilinearMap ℝ (k + k) F V x) =
          ContinuousMultilinearMap.instTopologicalSpace from
          Bundle.continuousMultilinearMap.topology_eq (k + k) x]
        exact (exteriorPower.endomorphismTensorLinear (E := V x) k).toContinuousLinearMap.continuous }

theorem contMDiff_endomorphismTensor_hom (k : ℕ) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    let P : ∀ x, ((⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x)) →L[ℝ]
        Bundle.continuousMultilinearMap ℝ (k + k) F V x :=
      fun x => endomorphismTensorHom F V k x
    ContMDiff I
      (I.prod 𝓘(ℝ, ((⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin (k + k) => F) ℝ)) ∞
      (fun x => TotalSpace.mk'
        (((⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F) →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin (k + k) => F) ℝ) x (P x)) := by
  dsimp only
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  let := contMDiffVectorBundle (IB := I) (n := ∞) F V k
  apply DifferentialGeometry.Geometry.Connection.Realization.contMDiff_clm_section_of_pointwise
    (I := I) (M := M)
    (F₁ := (⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F)
    (V₁ := fun x => (⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x))
    (F₂ := ContinuousMultilinearMap ℝ (fun _ : Fin (k + k) => F) ℝ)
    (V₂ := Bundle.continuousMultilinearMap ℝ (k + k) F V)
  intro R
  exact contMDiff_endomorphismTensor (IB := I) (n := ∞) F V k R R.contMDiff

theorem contMDiff_of_endomorphismTensor (k : ℕ) (n : ℕ∞ω) (hn : n ≤ ∞) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    ∀ (R : ∀ x, (⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x)),
    ContMDiff I
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin (k + k) => F) ℝ)) n
      (fun x => TotalSpace.mk'
        (ContinuousMultilinearMap ℝ (fun _ : Fin (k + k) => F) ℝ)
        (E := Bundle.continuousMultilinearMap ℝ (k + k) F V) x
        (exteriorPower.endomorphismTensor k (R x))) →
    ContMDiff I (I.prod 𝓘(ℝ, (⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F)) n
      (fun x => TotalSpace.mk' ((⋀[ℝ]^k F) →L[ℝ] ⋀[ℝ]^k F) x (R x)) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  intro R hR
  exact ContMDiff.of_clm_bundle_apply_of_injective
    ((contMDiff_endomorphismTensor_hom (I := I) F V k).of_le hn)
    hR (fun _ => exteriorPower.endomorphismTensor_injective k)

end Bundle.ExteriorPower
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ExteriorEndomorphismRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/ExteriorSmooth.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped Bundle Manifold ContDiff RealInnerProductSpace

namespace Bundle.ExteriorPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

section Map

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {J : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

theorem contMDiffWithinAt_traceNormalizedCurvatureEndomorphism
    (n : ℕ∞ω) (hn : n ≤ ∞) {b : P → M} {p : P} {u : Set P}
    (T : ∀ q, Bundle.continuousMultilinearMap ℝ 4 F V (b q))
    (hT : ∀ q, IsAlgCurvForm (fun a b c d => T q ![a, b, c, d]))
    (hTsmooth : ContMDiffWithinAt J
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)) n
      (fun q => TotalSpace.mk'
        (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)
        (E := Bundle.continuousMultilinearMap ℝ 4 F V) (b q) (T q)) u p) :
    let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    let := Bundle.ExteriorPower.totalSpaceTopology F V 2
    let := Bundle.ExteriorPower.fiberBundle F V 2
    let := Bundle.ExteriorPower.vector_bundle F V 2
    ContMDiffWithinAt J (I.prod 𝓘(ℝ, (⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)) n
      (fun q => TotalSpace.mk' ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)
        (E := fun x => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)) (b q)
        (exteriorPower.traceNormalizedCurvatureEndomorphism (T q) (hT q))) u p := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let := Bundle.ExteriorPower.fiberBundle F V 2
  let := Bundle.ExteriorPower.vector_bundle F V 2
  have hAs : ContMDiffWithinAt J
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)) n
      (fun q => TotalSpace.mk'
        (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)
        (E := Bundle.continuousMultilinearMap ℝ 4 F V) (b q)
        (Bundle.ExteriorPower.endomorphismTensorHom F V 2 (b q)
          (exteriorPower.traceNormalizedCurvatureEndomorphism (T q) (hT q)))) u p := by
    have h := (contMDiffWithinAt_const (c := (-2 : ℝ))).smul_bundle hTsmooth
    convert h using 1
    funext q
    congr 1
    exact exteriorPower.endomorphismTensor_traceNormalizedCurvatureEndomorphism (T q) (hT q)
  let : NormedAddCommGroup ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F) := inferInstance
  let : NormedSpace ℝ ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F) := inferInstance
  let : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin (2 + 2) => F) ℝ) := inferInstance
  let : NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin (2 + 2) => F) ℝ) := inferInstance
  let : ∀ x, Module ℝ ((⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)) := fun x => inferInstance
  have hP := (Bundle.ExteriorPower.contMDiff_endomorphismTensor_hom (I := I) F V 2).of_le hn
  have hPc := (hP (b p)).comp_contMDiffWithinAt p
    (contMDiffWithinAt_totalSpace.mp hTsmooth).1
  exact ContMDiffWithinAt.of_clm_bundle_apply_of_injective
    (F := (⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)
    (G := ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)
    (V := fun x => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x))
    (W := Bundle.continuousMultilinearMap ℝ 4 F V)
    hPc hAs (exteriorPower.endomorphismTensor_injective 2)

end Map

theorem contMDiff_traceNormalizedCurvatureEndomorphism (n : ℕ∞ω) (hn : n ≤ ∞)
    (T : ∀ x, Bundle.continuousMultilinearMap ℝ 4 F V x)
    (hT : ∀ x, IsAlgCurvForm (fun a b c d => T x ![a, b, c, d]))
    (hTsmooth : ContMDiff I
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)) n
      (fun x => TotalSpace.mk'
        (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)
        (E := Bundle.continuousMultilinearMap ℝ 4 F V) x (T x))) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V 2
    letI := fiberBundle F V 2
    letI := vector_bundle F V 2
    ContMDiff I (I.prod 𝓘(ℝ, (⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)) n
      (fun x => TotalSpace.mk' ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F) x
        (exteriorPower.traceNormalizedCurvatureEndomorphism (T x) (hT x))) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V 2
  let := fiberBundle F V 2
  let := vector_bundle F V 2
  intro x
  exact contMDiffWithinAt_univ.mp
    (contMDiffWithinAt_traceNormalizedCurvatureEndomorphism F V n hn T hT
      (hTsmooth x).contMDiffWithinAt)

theorem contMDiffOnSpacetimeEndomorphism_traceNormalizedCurvatureEndomorphism
    (T : ℝ → ∀ x, Bundle.continuousMultilinearMap ℝ 4 F V x)
    (hT : ∀ t x, IsAlgCurvForm (fun a b c d => T t x ![a, b, c, d]))
    {U : Set (ℝ × M)}
    (hTsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)) ∞
      (fun p : ℝ × M => TotalSpace.mk'
        (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)
        (E := Bundle.continuousMultilinearMap ℝ 4 F V) p.2 (T p.1 p.2)) U) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := Bundle.ExteriorPower.vector_bundle F V 2
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    ContMDiffOnSpacetimeEndomorphism (I := I) (F := ⋀[ℝ]^2 F)
      (V := fun x => ⋀[ℝ]^2 (V x)) (n := ∞)
      (fun t x => exteriorPower.traceNormalizedCurvatureEndomorphism (T t x) (hT t x)) U := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let := Bundle.ExteriorPower.fiberBundle F V 2
  let := Bundle.ExteriorPower.vector_bundle F V 2
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  apply contMDiffOnSpacetimeEndomorphism_of_contMDiffOn_hom_bundle
  intro p hp
  exact contMDiffWithinAt_traceNormalizedCurvatureEndomorphism F V ∞ le_rfl
    (fun q : ℝ × M => T q.1 q.2) (fun q => hT q.1 q.2)
    (hTsmooth p hp)

def traceNormalizedCurvatureSelfAdjointSection
    (T : ∀ x, Bundle.continuousMultilinearMap ℝ 4 F V x)
    (hT : ∀ x, IsAlgCurvForm (fun a b c d => T x ![a, b, c, d]))
    (hTsmooth : ContMDiff I
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)) ∞
      (fun x => TotalSpace.mk'
        (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)
        (E := Bundle.continuousMultilinearMap ℝ 4 F V) x (T x))) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V 2
    letI := fiberBundle F V 2
    letI := vector_bundle F V 2
    letI := contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    letI := isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
    let S := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^2 F)
      (V := fun x => ⋀[ℝ]^2 (V x)) (n := ∞)
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    Cₛ^∞⟮I; Fin S.rank → ℝ, fun x => S.fiber x⟯ := by
  dsimp only
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V 2
  let := fiberBundle F V 2
  let := vector_bundle F V 2
  let := contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let := isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  let S := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^2 F)
    (V := fun x => ⋀[ℝ]^2 (V x)) (n := ∞)
  let := S.totalSpaceTopology
  let := S.fiberBundle
  let A : ∀ x, S.fiber x := fun x =>
    exteriorPower.traceNormalizedCurvatureSelfAdjoint (T x) (hT x)
  refine ⟨A, ?_⟩
  rw [← contMDiffOn_univ]
  apply (S.contMDiffOn_section_iff Set.univ isOpen_univ A).mpr
  exact (contMDiff_traceNormalizedCurvatureEndomorphism F V ∞ le_rfl T hT hTsmooth).contMDiffOn

theorem traceNormalizedCurvatureSelfAdjointSection_coe
    (T : ∀ x, Bundle.continuousMultilinearMap ℝ 4 F V x)
    (hT : ∀ x, IsAlgCurvForm (fun a b c d => T x ![a, b, c, d]))
    (hTsmooth : ContMDiff I
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)) ∞
      (fun x => TotalSpace.mk'
        (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)
        (E := Bundle.continuousMultilinearMap ℝ 4 F V) x (T x)))
    (x : M) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := totalSpaceTopology F V 2
    letI := fiberBundle F V 2
    letI := vector_bundle F V 2
    letI := contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    letI := isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
    ((traceNormalizedCurvatureSelfAdjointSection F V T hT hTsmooth x) :
        (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)) =
      exteriorPower.traceNormalizedCurvatureEndomorphism (T x) (hT x) := rfl

end Bundle.ExteriorPower
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/ExteriorSmooth.lean ======
