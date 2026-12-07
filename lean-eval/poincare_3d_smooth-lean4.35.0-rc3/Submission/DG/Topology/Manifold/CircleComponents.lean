-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/VectorField/OpenSubtypePullback.lean, DifferentialGeometry/Topology/VectorField/OpenRestriction.lean, DifferentialGeometry/Topology/Flow/Circle.lean, DifferentialGeometry/Topology/Manifold/CircleComponents.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.OpenSubtypeDiffeomorph
import Submission.DG.Topology.VectorField.PartialDiffeomorphLinearization
import Submission.DG.Topology.VectorField.Transport
import Submission.DG.Analysis.ODE.Flow.CompactSupport
import Submission.DG.Topology.Flow.PeriodicOrbit
import Submission.DG.Topology.Manifold.AddCircle.Descent
import Mathlib.Topology.Connected.LocallyConnected
import Submission.DG.Topology.Manifold.LocalDiffeomorphImmersion
import Submission.DG.Topology.Manifold.SmoothEmbeddingComposition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/VectorField/OpenSubtypePullback.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mpullback_openSubtype_symm (U : TopologicalSpace.Opens M) (hU : Nonempty U)
    (V : ∀ x : U, TangentSpace I x) {x : M} (hx : x ∈ U) :
    _root_.VectorField.mpullback I I (openSubtypePartialDiffeomorph I U hU).symm V x =
      V ⟨x, hx⟩ := by
  let f := openSubtypePartialDiffeomorph I U hU
  have hxf : x ∈ f.symm.source := by simpa [f] using hx
  change (mfderiv I I f.symm x).inverse (V (f.symm x)) = V ⟨x, hx⟩
  rw [DifferentialGeometry.VectorField.inverse_mfderiv_partialDiffeomorph f.symm (by simp) hxf]
  have hi : mfderiv I I f.symm.symm (f.symm x) = ContinuousLinearMap.id ℝ E :=
    DifferentialGeometry.mfderiv_subtype_val U (f.symm x)
  rw [hi]
  change V (f.symm x) = V ⟨x, hx⟩
  rw [openSubtypePartialDiffeomorph_symm_apply I U hU hx]

theorem mpullback_openSubtype (U : TopologicalSpace.Opens M) (hU : Nonempty U)
    (V : ∀ x : M, TangentSpace I x) (x : U) :
    _root_.VectorField.mpullback I I (openSubtypePartialDiffeomorph I U hU) V x =
      V x.val := by
  change (mfderiv I I (Subtype.val : U → M) x).inverse (V x.val) = V x.val
  rw [DifferentialGeometry.mfderiv_subtype_val]
  change (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap.inverse (V x.val) = V x.val
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

end DifferentialGeometry.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/VectorField/OpenSubtypePullback.lean ======

-- ====== begin DifferentialGeometry/Topology/VectorField/OpenRestriction.lean ======
section


set_option autoImplicit false
open Set Bundle
open scoped Manifold ContDiff Topology
noncomputable section
namespace DifferentialGeometry.VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private theorem contMDiff_restrict
    (U : TopologicalSpace.Opens M) {V : ∀ x : M, TangentSpace I x}
    (hV : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) U) :
    ContMDiff I I.tangent ∞ (fun x : U => (⟨x, V x.val⟩ : TangentBundle I U)) := by
  intro x
  let f := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I U ⟨x⟩
  have h := contMDiffAt_mpullback_partialDiffeomorph f (by simp)
    (x := x) (by simp [f]) (hV.contMDiffAt (U.isOpen.mem_nhds x.property))
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y => congrArg
    (fun v : TangentSpace I y => (⟨y, v⟩ : TangentBundle I U))
    (DifferentialGeometry.Manifold.mpullback_openSubtype I U ⟨x⟩ V y).symm

theorem contMDiff_tangentSection_opens_iff
    (U : TopologicalSpace.Opens M) (W : ∀ x : U, TangentSpace I x) :
    ContMDiff I I.tangent ∞ (fun x : U => (⟨x, W x⟩ : TangentBundle I U)) ↔
      ContMDiff I I.tangent ∞ (fun x : U => (⟨x.val, W x⟩ : TangentBundle I M)) := by
  constructor
  · intro hW
    have hh := (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp)
    have hgraph := hh.comp hW
    apply hgraph.congr
    intro x
    change (⟨x.val, W x⟩ : TangentBundle I M) =
      ⟨x.val, mfderiv I I (Subtype.val : U → M) x (W x)⟩
    rw [DifferentialGeometry.mfderiv_subtype_val]
    rfl
  · intro hW
    classical
    let V : ∀ x : M, TangentSpace I x := fun x => if hx : x ∈ U then W ⟨x, hx⟩ else 0
    have hVeq (x : U) : V x.val = W x := by
      exact dite_eq_left x.property
    have hV : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) U := by
      have hh := hW.congr (fun x => congrArg
        (fun v : TangentSpace I x.val => (⟨x.val, v⟩ : TangentBundle I M)) (hVeq x))
      intro x hx
      exact ((contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).mp (hh ⟨x, hx⟩)).contMDiffWithinAt
    exact (contMDiff_restrict U hV).congr (fun x => congrArg
      (fun v : TangentSpace I x => (⟨x, v⟩ : TangentBundle I U)) (hVeq x).symm)

theorem contMDiff_tangentSection_restrict_opens_iff
    (U : TopologicalSpace.Opens M) (V : ∀ x : M, TangentSpace I x) :
    ContMDiff I I.tangent ∞ (fun x : U => (⟨x, V x.val⟩ : TangentBundle I U)) ↔
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) U := by
  constructor
  · intro hV x hx
    have hh := (contMDiff_tangentSection_opens_iff U _).mp hV
    exact ((contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).mp (hh ⟨x, hx⟩)).contMDiffWithinAt
  · exact contMDiff_restrict U

theorem contMDiff_tangentSection_restrict_opens
    (U : TopologicalSpace.Opens M) {V : ∀ x : M, TangentSpace I x}
    (hV : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) U) :
    ContMDiff I I.tangent ∞ (fun x : U => (⟨x, V x.val⟩ : TangentBundle I U)) :=
  (contMDiff_tangentSection_restrict_opens_iff U V).mpr hV

end DifferentialGeometry.VectorField
end
end
-- ====== end DifferentialGeometry/Topology/VectorField/OpenRestriction.lean ======

-- ====== begin DifferentialGeometry/Topology/Flow/Circle.lean ======
section


open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

private theorem exists_ne_of_isLocalDiffeomorph_orbit
    (φ : _root_.Flow ℝ M) (x : M)
    (hφ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => φ t x)) :
    ∃ t : ℝ, φ t x ≠ x := by
  by_contra h
  push Not at h
  have heq : (fun t : ℝ => φ t x) = fun _ => x := funext h
  let A : ℝ ≃L[ℝ] E := (hφ 0).mfderivToContinuousLinearEquiv (by simp)
  have hzero : (A : ℝ →L[ℝ] E) = 0 := by
    change mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => φ t x) 0 = 0
    rw [heq, mfderiv_const]
    rfl
  have h10 : A 1 = A 0 := by
    change (A : ℝ →L[ℝ] E) 1 = (A : ℝ →L[ℝ] E) 0
    rw [hzero]
    rfl
  exact one_ne_zero (A.injective h10)

theorem exists_addCircle_diffeomorph_of_isLocalDiffeomorph_orbits
    [T2Space M] [PreconnectedSpace M] [CompactSpace M]
    (φ : _root_.Flow ℝ M)
    (hφ : ∀ x, IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => φ t x)) (x : M) :
    ∃ (T : ℝ) (_ : 0 < T) (e : AddCircle (1 : ℝ) ≃ₘ⟮𝓘(ℝ, ℝ), I⟯ M),
      ∀ t : ℝ, e (t : AddCircle (1 : ℝ)) = φ (T * t) x := by
  have hopen := fun y => (hφ y).isOpenMap
  obtain ⟨T, hT, hperT, hinjT, _⟩ := exists_minimal_pos_period φ
    (exists_ne_of_isLocalDiffeomorph_orbit φ x (hφ x))
    (exists_pos_period_of_isOpenMap φ hopen x)
  let D : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ T hT.ne').toContinuousLinearEquiv
  let γ : ℝ → M := fun t => φ (T * t) x
  have hγ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ γ :=
    fun t => (D.toDiffeomorph.isLocalDiffeomorph t).comp (K := I) (P := M) (hφ x (D t))
  have hper : Function.Periodic γ 1 := by
    intro t
    simpa only [γ, mul_add, mul_one] using hperT (T * t)
  have hinj : InjOn γ (Ico 0 1) := by
    intro s hs t ht he
    have hmul (r : ℝ) (hr : r ∈ Ico 0 1) : T * r ∈ Ico 0 T :=
      ⟨mul_nonneg hT.le hr.1, by nlinarith [hr.2]⟩
    exact mul_left_cancel₀ hT.ne' (hinjT (hmul s hs) (hmul t ht) he)
  have hsurj : Function.Surjective γ := by
    intro y
    have hy : y ∈ φ.orbit x := by rw [orbit_eq_univ_of_isOpenMap φ hopen x]; trivial
    obtain ⟨t, ht⟩ := φ.mem_orbit_iff.mp hy
    refine ⟨t / T, ?_⟩
    change φ (T * (t / T)) x = y
    rw [mul_div_cancel₀ t hT.ne', ht]
  let q : AddCircle (1 : ℝ) → M := hper.lift
  have hqinj : Function.Injective q := by
    intro a b hab
    apply (AddCircle.equivIco 1 0).injective
    apply Subtype.ext
    apply hinj
    · simpa using (AddCircle.equivIco 1 0 a).property
    · simpa using (AddCircle.equivIco 1 0 b).property
    · change q ((AddCircle.equivIco 1 0 a : ℝ) : AddCircle (1 : ℝ)) =
        q ((AddCircle.equivIco 1 0 b : ℝ) : AddCircle (1 : ℝ))
      simpa only [AddCircle.coe_equivIco] using hab
  have hqsurj : Function.Surjective q := by
    intro y
    obtain ⟨t, ht⟩ := hsurj y
    exact ⟨(t : AddCircle (1 : ℝ)), ht⟩
  let e : AddCircle (1 : ℝ) ≃ M := Equiv.ofBijective q ⟨hqinj, hqsurj⟩
  have hq : ContMDiff 𝓘(ℝ, ℝ) I ∞ q :=
    AddCircle.isLocalDiffeomorph_coe.contMDiff_of_comp_of_surjective
      QuotientAddGroup.mk_surjective hγ.contMDiff
  have heinv : ContMDiff I 𝓘(ℝ, ℝ) ∞ e.symm := by
    apply hγ.contMDiff_of_comp_of_surjective hsurj
    have hecomp : (e.symm ∘ γ) = fun t : ℝ => (t : AddCircle (1 : ℝ)) := by
      funext t
      exact e.symm_apply_apply (t : AddCircle (1 : ℝ))
    rw [hecomp]
    exact AddCircle.contMDiff_coe
  exact ⟨T, hT, { toEquiv := e, contMDiff_toFun := hq, contMDiff_invFun := heinv },
    fun _ => rfl⟩

theorem exists_addCircle_diffeomorph_of_nonvanishing_vectorField
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [PreconnectedSpace M] [CompactSpace M] [Nonempty M]
    (hdim : Module.finrank ℝ E = 1)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hne : ∀ x, v x ≠ 0) :
    Nonempty (AddCircle (1 : ℝ) ≃ₘ⟮𝓘(ℝ, ℝ), I⟯ M) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let hc := DifferentialGeometry.Analysis.ODE.exists_globalIntegralCurve_of_compactSupport
    v hv (isClosed_tsupport v).isCompact
  have hsmooth := DifferentialGeometry.Analysis.ODE.contMDiff_curveAt v hv hc
  let φ : _root_.Flow ℝ M :=
    { toFun := fun t x => DifferentialGeometry.Analysis.ODE.curveAt v hc x t
      cont' := hsmooth.continuous
      map_zero' := DifferentialGeometry.Analysis.ODE.curveAt_zero v hc
      map_add' := fun s t x => by
        simpa only [add_comm] using DifferentialGeometry.Analysis.ODE.curveAt_add
          v (hv.of_le (by norm_num)) hc x t s }
  have hφ : ∀ x, IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => φ t x) := by
    intro x
    apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      (fun t : ℝ => φ t x) (hsmooth.comp (contMDiff_id.prodMk contMDiff_const))
    · intro t
      change Function.Injective (mfderiv 𝓘(ℝ, ℝ) I
        (fun s => DifferentialGeometry.Analysis.ODE.curveAt v hc x s) t)
      rw [(DifferentialGeometry.Analysis.ODE.curveAt_integralCurve v hc x t).mfderiv]
      change Function.Injective (fun a : ℝ => a • v (φ t x))
      exact smul_left_injective ℝ (hne (φ t x))
    · simpa using hdim.symm
  obtain ⟨_, _, e, _⟩ := exists_addCircle_diffeomorph_of_isLocalDiffeomorph_orbits
    φ hφ (Classical.arbitrary M)
  exact ⟨e⟩

end DifferentialGeometry.Topology.Flow
end
-- ====== end DifferentialGeometry/Topology/Flow/Circle.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/CircleComponents.lean ======
section


open Set Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

theorem exists_circle_embedding_connectedComponent
    (hdim : Module.finrank ℝ E = 1)
    (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (hne : ∀ x, V x ≠ 0) (x : M) :
    ∃ γ : AddCircle (1 : ℝ) → M,
      IsSmoothEmbedding 𝓘(ℝ, ℝ) I ∞ γ ∧ range γ = connectedComponent x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let U : TopologicalSpace.Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let : CompactSpace U := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hW := DifferentialGeometry.VectorField.contMDiff_tangentSection_restrict_opens
    U hV.contMDiffOn
  obtain ⟨D⟩ := DifferentialGeometry.Topology.Flow.exists_addCircle_diffeomorph_of_nonvanishing_vectorField
    hdim (fun y : U => V y.val) hW (fun y => hne y.val)
  have hD := isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
    D.isLocalDiffeomorph D.injective
  refine ⟨Subtype.val ∘ D, (IsSmoothEmbedding.of_opens U).comp hD (by simp), ?_⟩
  have hsurj : range (D : AddCircle (1 : ℝ) → U) = univ := D.surjective.range_eq
  rw [range_comp, hsurj, image_univ, Subtype.range_coe_subtype]
  rfl

theorem exists_circle_embeddings_components
    (hdim : Module.finrank ℝ E = 1)
    (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (hne : ∀ x, V x ≠ 0) :
    Finite (ConnectedComponents M) ∧
      ∃ γ : ConnectedComponents M → AddCircle (1 : ℝ) → M,
        (∀ C, IsSmoothEmbedding 𝓘(ℝ, ℝ) I ∞ (γ C)) ∧
        ∀ C, range (γ C) = {x | ConnectedComponents.mk x = C} := by
  let : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  refine ⟨inferInstance, ?_⟩
  have h (C : ConnectedComponents M) : ∃ γ : AddCircle (1 : ℝ) → M,
      IsSmoothEmbedding 𝓘(ℝ, ℝ) I ∞ γ ∧ range γ = {x | ConnectedComponents.mk x = C} := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨γ, hγ, hrange⟩ := exists_circle_embedding_connectedComponent hdim V hV hne x
    refine ⟨γ, hγ, hrange.trans ?_⟩
    ext y
    exact ConnectedComponents.coe_eq_coe'.symm
  choose γ hγ hrange using h
  exact ⟨γ, hγ, hrange⟩

end DifferentialGeometry.Topology.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/CircleComponents.lean ======
