-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Bundle/LocalFramePullback.lean, DifferentialGeometry/Bundle/LocalFrameOpenRestriction.lean, DifferentialGeometry/Topology/Manifold/ContMDiff/OpenCover.lean, DifferentialGeometry/Geometry/Metric/Family/OpenCover.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Submission.DG.Topology.Manifold.OpenSubtype
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Open
import Submission.DG.Geometry.Metric.Family.JointSmoothness
import Submission.DG.Geometry.Metric.Family.Continuity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Bundle/LocalFramePullback.lean ======
section


open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

theorem IsLocalFrameOn.pushforward
    {ι : Type*} {frame : ι → (x : M) → TangentSpace I x} {u : Set M}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u) (Φ : M ≃ₘ⟮I, J⟯ N) :
    IsLocalFrameOn (V := (TangentSpace J : N → Type _)) J F (∞ : WithTop ℕ∞)
      (fun i (y : N) => mfderiv I J (Φ : M → N) (Φ.symm y) (frame i (Φ.symm y))) (Φ '' u) where
  linearIndependent {y} hy := by
    have hsymm : Φ.symm y ∈ u := by
      obtain ⟨x, hx, hxy⟩ := hy; rw [← hxy, Φ.symm_apply_apply]; exact hx
    have hb : (fun i => mfderiv I J (Φ : M → N) (Φ.symm y) (frame i (Φ.symm y)))
        = ⇑((hframe.toBasisAt hsymm).map
            (Φ.mfderivToContinuousLinearEquiv (by simp) (Φ.symm y)).toLinearEquiv) := by
      funext i
      rw [Module.Basis.map_apply, IsLocalFrameOn.toBasisAt_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv, ← ContinuousLinearEquiv.coe_coe,
        Φ.mfderivToContinuousLinearEquiv_coe]
    change LinearIndependent ℝ (fun i => mfderiv I J (Φ : M → N) (Φ.symm y) (frame i (Φ.symm y)))
    rw [hb]
    exact Module.Basis.linearIndependent _
  generating {y} hy := by
    have hsymm : Φ.symm y ∈ u := by
      obtain ⟨x, hx, hxy⟩ := hy; rw [← hxy, Φ.symm_apply_apply]; exact hx
    have hb : (fun i => mfderiv I J (Φ : M → N) (Φ.symm y) (frame i (Φ.symm y)))
        = ⇑((hframe.toBasisAt hsymm).map
            (Φ.mfderivToContinuousLinearEquiv (by simp) (Φ.symm y)).toLinearEquiv) := by
      funext i
      rw [Module.Basis.map_apply, IsLocalFrameOn.toBasisAt_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv, ← ContinuousLinearEquiv.coe_coe,
        Φ.mfderivToContinuousLinearEquiv_coe]
    change ⊤ ≤ Submodule.span ℝ (Set.range
      (fun i => mfderiv I J (Φ : M → N) (Φ.symm y) (frame i (Φ.symm y))))
    rw [hb]
    exact (Module.Basis.span_eq _).ge
  contMDiffOn i := by
    have hmaps : Set.MapsTo (Φ.symm : N → M) (Φ '' u) u := by
      rintro y ⟨x, hx, rfl⟩; rw [Φ.symm_apply_apply]; exact hx
    have h1 : ContMDiffOn J (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (fun y : N => TotalSpace.mk' E (Φ.symm y) (frame i (Φ.symm y))) (Φ '' u) :=
      (hframe.contMDiffOn i).comp (Φ.symm.contMDiff.contMDiffOn) hmaps
    have h2 := (Φ.contMDiff.contMDiff_tangentMap (by simp)).comp_contMDiffOn h1
    refine h2.congr ?_
    intro y _hy
    change TotalSpace.mk' F y (mfderiv I J (Φ : M → N) (Φ.symm y) (frame i (Φ.symm y)))
       = tangentMap I J (Φ : M → N) (TotalSpace.mk' E (Φ.symm y) (frame i (Φ.symm y)))
    exact (congrArg
      (fun b : N => TotalSpace.mk' F (E := fun z : N => TangentSpace J z) b
        (mfderiv I J (Φ : M → N) (Φ.symm y) (frame i (Φ.symm y))))
      (Φ.apply_symm_apply y)).symm
end
-- ====== end DifferentialGeometry/Bundle/LocalFramePullback.lean ======

-- ====== begin DifferentialGeometry/Bundle/LocalFrameOpenRestriction.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem IsLocalFrameOn.restrict_open
    {ι : Type*} {frame : ι → (x : M) → TangentSpace I x} {u : Set M}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u)
    (U : TopologicalSpace.Opens M) :
    IsLocalFrameOn (V := (TangentSpace I : U → Type _)) I E (∞ : WithTop ℕ∞)
      (fun i (x : U) => frame i (x : M)) (Subtype.val ⁻¹' u) where
  linearIndependent hx := hframe.linearIndependent hx
  generating hx := hframe.generating hx
  contMDiffOn i := by
    have h := (hframe.contMDiffOn i).mpullback_vectorField_preimage
      (contMDiff_subtype_val (I := I) (U := U) (n := ∞))
      (by intro x _; rw [DifferentialGeometry.mfderiv_subtype_val]
          exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩) (by simp)
    have heq (x : U) : VectorField.mpullback I I (Subtype.val : U → M) (frame i) x =
        frame i (x : M) := by
      simp only [VectorField.mpullback, DifferentialGeometry.mfderiv_subtype_val]
      change (ContinuousLinearMap.id ℝ E).inverse _ = _
      rw [ContinuousLinearMap.inverse_id]
      rfl
    simpa only [heq] using h
end
end
-- ====== end DifferentialGeometry/Bundle/LocalFrameOpenRestriction.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ContMDiff/OpenCover.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
variable {E F G H H' H'' P M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {L : ModelWithCorners ℝ G H''}
  [TopologicalSpace P] [ChartedSpace H P]
  [TopologicalSpace M] [ChartedSpace H' M]
  [TopologicalSpace N] [ChartedSpace H'' N]

theorem contMDiffOn_of_open_cover_prod
    {ι : Type*} (U : ι → Opens M) (hcover : ∀ x : M, ∃ i, x ∈ U i)
    {A : Set P} {B : Set M} {f : P × M → N}
    (hf : ∀ i, ContMDiffOn (I.prod J) L ∞
      (fun p : P × U i => f (p.1, (p.2 : M))) (A ×ˢ (Subtype.val ⁻¹' B))) :
    ContMDiffOn (I.prod J) L ∞ f (A ×ˢ B) := by
  rintro ⟨t, x⟩ hp
  obtain ⟨i, hxi⟩ := hcover x
  let y : U i := ⟨x, hxi⟩
  let hloc := isLocalDiffeomorph_subtype_val (I := J) (U i) y
  let V : Set (P × M) := {p | p.2 ∈ hloc.localInverse.source}
  have hV : V ∈ 𝓝 (t, x) := continuous_snd.continuousAt.preimage_mem_nhds
    (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
  let ψ : P × M → P × U i := fun p => (p.1, hloc.localInverse p.2)
  have hmap : ContMDiffAt (I.prod J) (I.prod J) ∞ ψ (t, x) :=
    contMDiffAt_fst.prodMk (hloc.contMDiffAt_localInverse.comp (t, x) contMDiffAt_snd)
  have hleft : hloc.localInverse x = y :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hg := hf i (ψ (t, x)) (show ψ (t, x) ∈ A ×ˢ (Subtype.val ⁻¹' B) by
    exact ⟨hp.1, by change (hloc.localInverse x : M) ∈ B; rw [hleft]; exact hp.2⟩)
  have hcomp := hg.comp (t, x) hmap.contMDiffWithinAt
    (show MapsTo ψ ((A ×ˢ B) ∩ V) (A ×ˢ (Subtype.val ⁻¹' B)) by
      intro p hp
      refine ⟨hp.1.1, ?_⟩
      change (hloc.localInverse p.2 : M) ∈ B
      rw [hloc.localInverse_right_inv hp.2]
      exact hp.1.2)
  have hsm := hcomp.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds hV))
  apply hsm.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hV] with p hp
    change f p = f (p.1, (hloc.localInverse p.2 : M))
    rw [hloc.localInverse_right_inv hp]
  · change f (t, x) = f (t, (hloc.localInverse x : M))
    rw [hleft]

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ContMDiff/OpenCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/OpenCover.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle TopologicalSpace Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tensor0SFamilyContinuousOnSet.of_open_cover
    {s : ℕ} {K : Set ℝ} {ι : Type*} (U : ι → Opens M)
    (A : (t : ℝ) → (x : M) → Tensor0SSpace s I x)
    (hcover : ∀ x : M, ∃ i, x ∈ U i)
    (hA : ∀ i, tensor0SFamilyContinuousOnSet (I := I) s K
      (fun t (x : U i) => A t (x : M))) :
    tensor0SFamilyContinuousOnSet (I := I) s K A := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  choose idx hidx using hcover
  let N (x : M) : Set M := (U (idx x) : Set M) ∩
    (trivializationAt E (TangentSpace I) x).baseSet
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp A N
    (fun x => inter_mem ((U (idx x)).isOpen.mem_nhds (hidx x))
      ((Trivialization.open_baseSet _).mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)))
  intro x j
  rw [continuousOn_iff_continuous_domRestrict]
  let P := {q : {t : ℝ // t ∈ K} × M // q.2 ∈ N x}
  let b : P → U (idx x) := fun p => ⟨p.1.2, p.2.1⟩
  have hb : Continuous b := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hslot (k : Fin s) : Continuous
      (fun p : P => TotalSpace.mk' E (E := fun y : U (idx x) => TangentSpace I y) (b p)
        (chartBasisVecFiber (I := I) x (j k) (p.1.2) : TangentSpace I (b p))) := by
    have hsm := (chartBasisVec_contMDiffOn (I := I) x (j k)).mpullback_vectorField_preimage
      (contMDiff_subtype_val (I := I) (U := U (idx x)) (n := ∞))
      (by intro y _; rw [mfderiv_subtype_val]; exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩)
      (by simp)
    have hc := hsm.continuousOn.comp_continuous hb (fun p => p.2.2)
    have heq (y : U (idx x)) : VectorField.mpullback I I
        (Subtype.val : U (idx x) → M) (chartBasisVecFiber (I := I) x (j k)) y =
        chartBasisVecFiber (I := I) x (j k) (y : M) := by
      simp only [VectorField.mpullback, mfderiv_subtype_val]
      change (ContinuousLinearMap.id ℝ E).inverse _ = _
      rw [ContinuousLinearMap.inverse_id]
      rfl
    simp only [heq] at hc
    exact hc
  exact (hA (idx x)).eval_continuous
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    (fun p : P => p.1.1.2) hb hslot

end DifferentialGeometry.Geometry.Curvature

end

noncomputable section
open Set Bundle TopologicalSpace
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem MetricFamilySmoothOn.of_open_cover
    {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M}
    {ι : Type*} (U : ι → Opens M) (hcover : ∀ x : M, ∃ i, x ∈ U i)
    (hg : ∀ i, MetricFamilySmoothOn D (fun t => (g t).restrictOpen (U i))) :
    MetricFamilySmoothOn D g := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x v w
    obtain ⟨i, hxi⟩ := hcover x
    exact (hg i).coeff ⟨x, hxi⟩ v w
  · intro x v w
    obtain ⟨i, hxi⟩ := hcover x
    exact (hg i).coeff_cont ⟨x, hxi⟩ v w
  · apply tensor0SFamilyContinuousOnSet.of_open_cover U _ hcover
    intro i
    exact (hg i).metricTensor_cont
  · intro Idx _ frame u hframe i j
    apply contMDiffOn_of_open_cover_prod U hcover
    intro k
    exact (hg k).frameCompSmooth _ (hframe.restrict_open (U k)) i j

theorem chartGramMatrix_joint_contMDiffOn_of_restrict_open_cover
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    {ι : Type*} (U : ι → Opens M) (hcover : ∀ x : M, ∃ i, x ∈ U i)
    (hg : ∀ k (x : U k) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × U k => chartGramMatrix ((g p.1).restrictOpen (U k)) x p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x).baseSet)) :
    ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x).baseSet) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x i j
  apply contMDiffOn_of_open_cover_prod U hcover
  intro k
  have hm := metricCLMSection_jointContMDiffOn_of_chartGram_on
    (fun t => (g t).restrictOpen (U k)) J (hg k)
  have hvec (a : Fin (Module.finrank ℝ E)) : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : U k => (⟨y, chartBasisVecFiber (I := I) x a (y : M)⟩ :
        TotalSpace E (fun z : U k => TangentSpace I z)))
      (Subtype.val ⁻¹' (trivializationAt E (TangentSpace I) x).baseSet) := by
    have hs := (chartBasisVec_contMDiffOn (I := I) x a).mpullback_vectorField_preimage
      (contMDiff_subtype_val (I := I) (U := U k) (n := ∞))
      (by intro y _; rw [mfderiv_subtype_val]; exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩)
      (by simp)
    have heq (y : U k) : VectorField.mpullback I I (Subtype.val : U k → M)
        (chartBasisVecFiber (I := I) x a) y = chartBasisVecFiber (I := I) x a (y : M) := by
      simp only [VectorField.mpullback, mfderiv_subtype_val]
      change (ContinuousLinearMap.id ℝ E).inverse _ = _
      rw [ContinuousLinearMap.inverse_id]
      rfl
    simpa only [heq] using hs
  have hsnd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Prod.snd : ℝ × U k → U k)
      (J ×ˢ (Subtype.val ⁻¹' (trivializationAt E (TangentSpace I) x).baseSet)) :=
    contMDiffOn_snd
  have hv := (hvec i).comp hsnd (fun p hp => hp.2)
  have hw := (hvec j).comp hsnd (fun p hp => hp.2)
  have happ := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I (M := U k)) (E₂ := TangentSpace I (M := U k))
    (E₃ := Bundle.Trivial (U k) ℝ) (b := fun p : ℝ × U k => p.2)
    (hm.mono (prod_mono Subset.rfl (subset_univ _))) hv hw
  intro p hp
  have h := happ p hp
  rw [Bundle.contMDiffWithinAt_totalSpace] at h
  exact h.2

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/OpenCover.lean ======
