-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CutCapCompletion.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BallDiffeomorph.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SphericalCappingCompletion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildParent
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.EventBridge
import Submission.DG.Topology.Manifold.SmoothEmbeddingDiffeomorph
import Submission.DG.Topology.Manifold.ClosedBall

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CutCapCompletion.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

local instance : ChartedSpace (EuclideanHalfSpace 3) (DifferentialGeometry.Topology.ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance : IsManifold (𝓡∂ 3) ∞ (DifferentialGeometry.Topology.ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

private theorem sphereToClosedCell_norm
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖(DifferentialGeometry.Topology.sphereToClosedCell z).1‖ = 1 := by
  have h : dist z.1 (0 : EuclideanSpace ℝ (Fin 3)) = 1 := z.2
  rw [dist_eq_norm, sub_zero] at h
  exact h

private theorem closedCell_mem_closure_ballInterior (z : DifferentialGeometry.Topology.ClosedCell 3) :
    z ∈ closure {w : DifferentialGeometry.Topology.ClosedCell 3 | ‖w.1‖ < 1} := by
  rw [_root_.Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have he : (Subtype.val : DifferentialGeometry.Topology.ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) ''
      {w : DifferentialGeometry.Topology.ClosedCell 3 | ‖w.1‖ < 1} = Metric.ball 0 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, sub_zero]
      exact hy
    · intro hx
      have h : ‖x‖ < 1 := by
        rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hx
        exact hx
      exact ⟨⟨x, h.le⟩, h, rfl⟩
  rw [he, closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, mem_preimage,
    Metric.mem_closedBall, dist_eq_norm, sub_zero]
  exact z.property

theorem SmoothCutCapCompletion.retained_complement_of_sphericalCapping
    {P Q D N : OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)
    (K : DifferentialGeometry.Topology.SphericalCapping P.toClosedOrientedManifold
      N.toClosedOrientedManifold (SphericalTubeSystem.ofSmoothCutCapTransition X)) :
    (interior {q : Q.Carrier | ∃ x : (SphericalTubeSystem.ofSmoothCutCapTransition X).core,
      X.presentation (K.coreInclusion x) = Sum.inl q})ᶜ =
      {q : Q.Carrier | ∃ b, ∃ z : DifferentialGeometry.Topology.ClosedCell 3,
        X.presentation (K.cap b z) = Sum.inl q} := by
  classical
  let T := SphericalTubeSystem.ofSmoothCutCapTransition X
  let e := X.presentation
  let S : Set Q.Carrier := {q | ∃ x : T.core, e (K.coreInclusion x) = Sum.inl q}
  let Tc : Set Q.Carrier := {q | ∃ b : T.Boundary,
    ∃ z : DifferentialGeometry.Topology.ClosedCell 3, e (K.cap b z) = Sum.inl q}
  have hUnion : IsCompact (⋃ b : T.Boundary, range (K.cap b)) :=
    isCompact_iUnion fun b => isCompact_range (K.cap b).continuous
  have hAclosed : IsClosed (e.toHomeomorph ⁻¹'
      (range (Sum.inl : Q.Carrier → Q.Carrier ⊕ D.Carrier))) :=
    (isClopen_range_inl (X := Q.Carrier) (Y := D.Carrier)).isClosed.preimage
      e.toHomeomorph.continuous
  have hTc : Tc = (fun q : Q.Carrier => Sum.inl q) ⁻¹'
      (e.toHomeomorph '' ((⋃ b : T.Boundary, range (K.cap b)) ∩
        (e.toHomeomorph ⁻¹' (range (Sum.inl : Q.Carrier → Q.Carrier ⊕ D.Carrier))))) := by
    ext q
    constructor
    · rintro ⟨b, z, hz⟩
      exact ⟨K.cap b z, ⟨mem_iUnion.mpr ⟨b, mem_range_self z⟩, ⟨q, hz.symm⟩⟩, hz⟩
    · rintro ⟨n, ⟨hnU, hnA⟩, hnq⟩
      obtain ⟨b, hb⟩ := mem_iUnion.mp hnU
      obtain ⟨z, rfl⟩ := hb
      exact ⟨b, z, hnq⟩
  have hTc_closed : IsClosed Tc := by
    rw [hTc]
    exact ((hUnion.inter_right hAclosed).image e.toHomeomorph.continuous).isClosed.preimage
      continuous_inl
  have hcover : S ∪ Tc = univ := by
    refine eq_univ_iff_forall.mpr fun q => ?_
    have hmem : e.toHomeomorph.symm (Sum.inl q) ∈
        range K.coreInclusion ∪ ⋃ b : T.Boundary, range (K.cap b) := by
      rw [K.exhaustive]
      trivial
    rcases hmem with h | h
    · left
      obtain ⟨x, hx⟩ := mem_range.mp h
      exact ⟨x, by rw [hx]; exact e.apply_symm_apply (Sum.inl q)⟩
    · right
      obtain ⟨b, hb⟩ := mem_iUnion.mp h
      obtain ⟨z, hz⟩ := mem_range.mp hb
      exact ⟨b, z, by rw [hz]; exact e.apply_symm_apply (Sum.inl q)⟩
  have hsub : Tcᶜ ⊆ interior S := by
    refine interior_maximal (fun q hq => ?_) hTc_closed.isOpen_compl
    have hmem : q ∈ S ∪ Tc := by rw [hcover]; trivial
    rcases hmem with h | h
    · exact h
    · exact absurd h hq
  have hmain : Tc ⊆ (interior S)ᶜ := by
    intro q hqT hqint
    obtain ⟨b, z, hz⟩ := hqT
    have hn : e.toHomeomorph.symm (Sum.inl q) = K.cap b z := by
      rw [← hz]
      exact Homeomorph.symm_apply_apply e.toHomeomorph _
    have hOpenMap1 : IsOpenMap (e.toHomeomorph.symm ∘ (Sum.inl : Q.Carrier → Q.Carrier ⊕ D.Carrier)) :=
      (Homeomorph.isOpenMap e.toHomeomorph.symm).comp isOpenMap_inl
    have hVopen : IsOpen (e.toHomeomorph.symm '' (Sum.inl '' interior S)) := by
      rw [← Set.image_comp]
      exact hOpenMap1 (interior S) isOpen_interior
    have hVsub : e.toHomeomorph.symm '' (Sum.inl '' interior S) ⊆ range K.coreInclusion := by
      rintro n ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨x, hx⟩ := interior_subset hv
      refine ⟨x, ?_⟩
      rw [← hx]
      exact (Homeomorph.symm_apply_apply e.toHomeomorph _).symm
    have hnV : e.toHomeomorph.symm (Sum.inl q) ∈
        e.toHomeomorph.symm '' (Sum.inl '' interior S) :=
      ⟨Sum.inl q, ⟨q, hqint, rfl⟩, rfl⟩
    have hnint : e.toHomeomorph.symm (Sum.inl q) ∈ interior (range K.coreInclusion) :=
      interior_maximal hVsub hVopen hnV
    have hninter : e.toHomeomorph.symm (Sum.inl q) ∈
        range K.coreInclusion ∩ range (K.cap b) :=
      ⟨interior_subset hnint, ⟨z, hn.symm⟩⟩
    rw [K.core_cap_intersection b] at hninter
    obtain ⟨y, hy⟩ := mem_range.mp hninter
    have hcapz : K.cap b z = K.coreInclusion ((T.coreBoundarySphere b) y) := by
      rw [← hn]
      exact hy.symm
    obtain ⟨w, hw⟩ : ∃ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        DifferentialGeometry.Topology.sphereToClosedCell w = z := by
      refine ⟨(K.attaching b).symm y, ?_⟩
      have hb := K.boundary_eq b ((K.attaching b).symm y)
      have hat : K.attaching b ((K.attaching b).symm y) = y :=
        Diffeomorph.apply_symm_apply (K.attaching b) y
      rw [hat] at hb
      exact (K.cap_embedding b).isEmbedding.injective (hb.trans hcapz.symm)
    have hzc : z ∈ closure {w : DifferentialGeometry.Topology.ClosedCell 3 | ‖w.1‖ < 1} := by
      rw [← hw]
      exact closedCell_mem_closure_ballInterior _
    have himg : K.cap b z ∈
        closure (K.cap b '' {w : DifferentialGeometry.Topology.ClosedCell 3 | ‖w.1‖ < 1}) :=
      (image_closure_subset_closure_image (K.cap b).continuous) (mem_image_of_mem _ hzc)
    have hsubc : K.cap b '' {w : DifferentialGeometry.Topology.ClosedCell 3 | ‖w.1‖ < 1} ⊆
        (range K.coreInclusion)ᶜ := by
      rintro _ ⟨w, hwlt, rfl⟩
      have hwlt' : ‖w.1‖ < 1 := hwlt
      rintro ⟨x, hx⟩
      have hmem : K.cap b w ∈ range K.coreInclusion ∩ range (K.cap b) :=
        ⟨⟨x, hx⟩, mem_range_self w⟩
      rw [K.core_cap_intersection b] at hmem
      obtain ⟨y', hy'⟩ := mem_range.mp hmem
      have hy'' : K.coreInclusion ((T.coreBoundarySphere b) y') = K.cap b w := by
        simpa only [ContinuousMap.comp_apply] using hy'
      obtain ⟨w', hw'⟩ : ∃ w' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          DifferentialGeometry.Topology.sphereToClosedCell w' = w := by
        refine ⟨(K.attaching b).symm y', ?_⟩
        have hb := K.boundary_eq b ((K.attaching b).symm y')
        have hat : K.attaching b ((K.attaching b).symm y') = y' :=
          Diffeomorph.apply_symm_apply (K.attaching b) y'
        rw [hat] at hb
        exact (K.cap_embedding b).isEmbedding.injective (hb.trans hy'')
      have hnorm : ‖w.1‖ = 1 := by
        rw [← hw']
        exact sphereToClosedCell_norm w'
      exact absurd hnorm (by linarith)
    have hcl := closure_mono hsubc himg
    rw [closure_compl] at hcl
    have hnint' : K.cap b z ∈ interior (range K.coreInclusion) := by
      rw [← hn]
      exact hnint
    exact hcl hnint'
  refine Set.Subset.antisymm ?_ hmain
  intro q hq
  by_contra hqT
  exact hq (hsub hqT)

theorem SmoothCutCapCompletion.every_component_meets_core_of_sphericalCappingCompletion
    {P Q D N : OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)
    (h : SphericalCappingCompletion X) :
    ∀ c : ConnectedComponents Q.Carrier,
      ∃ x : (SphericalTubeSystem.ofSmoothCutCapTransition X).core, ∃ q : Q.Carrier,
        X.presentation (h.capping.coreInclusion x) = Sum.inl q ∧ ConnectedComponents.mk q = c := by
  intro c
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (X.childCoreComponent c)
  obtain ⟨y, hy, -⟩ := X.childCore_mapsTo_child c ⟨x, hx⟩
  refine ⟨x, y.1, ?_, y.2⟩
  rw [h.coreInclusion_eq x, X.presentation_eq]
  exact hy

theorem SmoothCutCapCompletion.retained_complement_of_sphericalCappingCompletion
    {P Q D N : OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)
    (h : SphericalCappingCompletion X) :
    (interior {q : Q.Carrier | ∃ x : (SphericalTubeSystem.ofSmoothCutCapTransition X).core,
      X.presentation (h.capping.coreInclusion x) = Sum.inl q})ᶜ =
      {q : Q.Carrier | ∃ b, ∃ z : DifferentialGeometry.Topology.ClosedCell 3,
        X.presentation (h.capping.cap b z) = Sum.inl q} :=
  SmoothCutCapCompletion.retained_complement_of_sphericalCapping X h.capping

def SmoothCutCapCompletion.ofSphericalCappingCompletion
    {P Q D N : OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)
    (h : SphericalCappingCompletion X) : SmoothCutCapCompletion X where
  toSphericalCappingCompletion := h
  every_component_meets_core :=
    SmoothCutCapCompletion.every_component_meets_core_of_sphericalCappingCompletion X h
  retained_complement :=
    SmoothCutCapCompletion.retained_complement_of_sphericalCappingCompletion X h
  presentation_positive := X.presentation_positive_toSurgery

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CutCapCompletion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BallDiffeomorph.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private local instance (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (DifferentialGeometry.Topology.ClosedCell (m + 1)) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) (⊤ : ℕ∞) (DifferentialGeometry.Topology.ClosedCell (m + 1)) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold m

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage}

noncomputable def closedCellBallDiffeomorph (X : SmoothCutCapTransition P Q D N) :
    letI : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := X.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ ThreeBall := X.ballSmooth
    DifferentialGeometry.Topology.ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ThreeBall := by
  letI : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := X.ballCharts
  letI : IsManifold (𝓡∂ 3) ∞ ThreeBall := X.ballSmooth
  let e0 : DifferentialGeometry.Topology.ClosedCell 3 ≃ ThreeBall :=
    Equiv.subtypeEquivRight (fun x => by simp [Metric.mem_closedBall, dist_eq_norm])
  have hcont : Continuous (e0 : DifferentialGeometry.Topology.ClosedCell 3 → ThreeBall) :=
    continuous_subtype_val.subtype_mk _
  have hcont' : Continuous (e0.symm : ThreeBall → DifferentialGeometry.Topology.ClosedCell 3) :=
    continuous_subtype_val.subtype_mk _
  have hto : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞
      (e0 : DifferentialGeometry.Topology.ClosedCell 3 → ThreeBall) := by
    intro x
    refine (ContMDiffAt.iff_comp_isImmersionAt
      (hφ := X.ball_induced.isImmersion.isImmersionAt (e0 x))).mpr ⟨hcont.continuousAt, ?_⟩
    have h : (Subtype.val ∘ (e0 : DifferentialGeometry.Topology.ClosedCell 3 → ThreeBall)) =
        (Subtype.val : DifferentialGeometry.Topology.ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) := by
      funext y
      have e : e0 y = ⟨y.1, mem_closedBall_zero_iff.mpr y.2⟩ := rfl
      exact congrArg Subtype.val e
    rw [h]
    exact (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion 2).contMDiff.contMDiffAt
  have hfrom : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞
      (e0.symm : ThreeBall → DifferentialGeometry.Topology.ClosedCell 3) := by
    intro y
    refine (ContMDiffAt.iff_comp_isImmersionAt
      (hφ := (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion
        2).isImmersion.isImmersionAt (e0.symm y))).mpr ⟨hcont'.continuousAt, ?_⟩
    have h : (Subtype.val ∘ (e0.symm : ThreeBall → DifferentialGeometry.Topology.ClosedCell 3)) =
        (Subtype.val : ThreeBall → EuclideanSpace ℝ (Fin 3)) := by
      funext z
      have e : e0.symm z = ⟨z.1, mem_closedBall_zero_iff.mp z.2⟩ := rfl
      exact congrArg Subtype.val e
    rw [h]
    exact X.ball_induced.contMDiff.contMDiffAt
  exact ⟨e0, hto, hfrom⟩

theorem cap_isSmoothEmbedding_closedCell (X : SmoothCutCapTransition P Q D N)
    (b : X.trace.tubes.Boundary) :
    letI : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := X.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ ThreeBall := X.ballSmooth
    IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
      (fun z : DifferentialGeometry.Topology.ClosedCell 3 =>
        X.trace.capping.cap b (X.closedCellBallDiffeomorph z)) := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := X.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ ThreeBall := X.ballSmooth
  exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_precomp
    (I := 𝓡∂ 3) (J := ThreeModel) (M := ThreeBall) (N := N.Carrier)
    (P := DifferentialGeometry.Topology.ClosedCell 3)
    (X.trace.capping.cap b) (X.cap_smooth b) (X.closedCellBallDiffeomorph)

theorem closedCellBallDiffeomorph_sphereToClosedCell (X : SmoothCutCapTransition P Q D N)
    (z : Sphere 2) :
    letI : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := X.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ ThreeBall := X.ballSmooth
    X.closedCellBallDiffeomorph (DifferentialGeometry.Topology.sphereToClosedCell z) =
      sphereToThreeBall z := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := X.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ ThreeBall := X.ballSmooth
  apply Subtype.ext
  rfl

end SmoothCutCapTransition

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/BallDiffeomorph.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SphericalCappingCompletion.lean ======
section


section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

local instance : ChartedSpace (EuclideanHalfSpace 3)
    (DifferentialGeometry.Topology.ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance : IsManifold (𝓡∂ 3) ∞ (DifferentialGeometry.Topology.ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

private theorem linearEquiv_symm_trans_comp_eq {U V W X : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup X] [Module ℝ X]
    (A : U →ₗ[ℝ] W) (B : U →ₗ[ℝ] X) (A' : V →ₗ[ℝ] W) (B' : V →ₗ[ℝ] X)
    (D : U →ₗ[ℝ] V) (hA : A = A'.comp D) (hB : B = B'.comp D)
    (hi : Function.Bijective A) (hi' : Function.Bijective A')
    (hj : Function.Bijective B) (hj' : Function.Bijective B') :
    (LinearEquiv.ofBijective A hi).symm.trans (LinearEquiv.ofBijective B hj) =
      (LinearEquiv.ofBijective A' hi').symm.trans (LinearEquiv.ofBijective B' hj') := by
  refine LinearEquiv.ext fun w => ?_
  have h1 : A' ((LinearEquiv.ofBijective A' hi').symm w) = w := by
    simpa only [LinearEquiv.ofBijective_apply] using
      LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective A' hi') w
  have h2 : A ((LinearEquiv.ofBijective A hi).symm w) = w := by
    simpa only [LinearEquiv.ofBijective_apply] using
      LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective A hi) w
  have hgen : ∀ y : U, A y = A' (D y) := fun y => by rw [hA]; rfl
  have key : (LinearEquiv.ofBijective A' hi').symm w =
      D ((LinearEquiv.ofBijective A hi).symm w) := by
    apply hi'.injective
    calc A' ((LinearEquiv.ofBijective A' hi').symm w)
        = w := h1
      _ = A ((LinearEquiv.ofBijective A hi).symm w) := h2.symm
      _ = A' (D ((LinearEquiv.ofBijective A hi).symm w)) := hgen _
  simp only [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
  rw [key, ← LinearMap.comp_apply, ← hB]

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}}

noncomputable def capClosedCell (X : SmoothCutCapTransition P Q D N)
    (b : X.trace.tubes.Boundary) :
    C(DifferentialGeometry.Topology.ClosedCell 3, N.Carrier) :=
  letI : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := X.ballCharts
  letI : IsManifold (𝓡∂ 3) ∞ ThreeBall := X.ballSmooth
  ⟨fun z => X.trace.capping.cap b (X.closedCellBallDiffeomorph z),
    (X.trace.capping.cap b).continuous.comp X.closedCellBallDiffeomorph.continuous⟩

theorem capClosedCell_apply (X : SmoothCutCapTransition P Q D N)
    (b : X.trace.tubes.Boundary) (z : DifferentialGeometry.Topology.ClosedCell 3) :
    X.capClosedCell b z = X.trace.capping.cap b (X.closedCellBallDiffeomorph z) := rfl

theorem range_capClosedCell (X : SmoothCutCapTransition P Q D N)
    (b : X.trace.tubes.Boundary) :
    Set.range (X.capClosedCell b) = Set.range (X.trace.capping.cap b) :=
  Function.Surjective.range_comp (f := (X.closedCellBallDiffeomorph :
      DifferentialGeometry.Topology.ClosedCell 3 → ThreeBall))
    X.closedCellBallDiffeomorph.surjective ⇑(X.trace.capping.cap b)

theorem iUnion_range_capClosedCell (X : SmoothCutCapTransition P Q D N) :
    (⋃ b, Set.range (X.capClosedCell b)) =
      ⋃ b, Set.range (X.trace.capping.cap b) :=
  iUnion_congr fun b => range_capClosedCell X b

theorem capClosedCell_isSmoothEmbedding (X : SmoothCutCapTransition P Q D N)
    (b : X.trace.tubes.Boundary) :
    IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ (X.capClosedCell b) :=
  X.cap_isSmoothEmbedding_closedCell b

theorem coreBoundarySphere_ofSmoothCutCapTransition (X : SmoothCutCapTransition P Q D N)
    (b : X.trace.tubes.Boundary) :
    (SphericalTubeSystem.ofSmoothCutCapTransition X).coreBoundarySphere b =
      X.trace.tubes.coreBoundarySphere b := rfl

theorem capClosedCell_boundary_eq (X : SmoothCutCapTransition P Q D N)
    (b : X.trace.tubes.Boundary)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    X.capClosedCell b (DifferentialGeometry.Topology.sphereToClosedCell z) =
      X.trace.capping.coreInclusion
        ((SphericalTubeSystem.ofSmoothCutCapTransition X).coreBoundarySphere b
          (X.attaching b z)) := by
  rw [capClosedCell_apply, X.closedCellBallDiffeomorph_sphereToClosedCell,
    X.trace.capping.boundary_eq b z, coreBoundarySphere_ofSmoothCutCapTransition,
    ← X.attaching_eq b]
  rfl

theorem exhaustive_capClosedCell (X : SmoothCutCapTransition P Q D N) :
    Set.range (X.trace.capping.coreInclusion) ∪
        (⋃ b, Set.range (X.capClosedCell b)) = Set.univ := by
  rw [iUnion_range_capClosedCell]
  exact X.trace.capping.exhaustive

theorem core_cap_intersection_capClosedCell (X : SmoothCutCapTransition P Q D N)
    (b : X.trace.tubes.Boundary) :
    Set.range (X.trace.capping.coreInclusion) ∩ Set.range (X.capClosedCell b) =
      Set.range (X.trace.capping.coreInclusion.comp
        ((SphericalTubeSystem.ofSmoothCutCapTransition X).coreBoundarySphere b)) := by
  rw [range_capClosedCell, coreBoundarySphere_ofSmoothCutCapTransition]
  exact X.trace.capping.core_cap_intersection b

theorem cap_disjoint_capClosedCell (X : SmoothCutCapTransition P Q D N) :
    Pairwise fun b b' => Disjoint (Set.range (X.capClosedCell b))
      (Set.range (X.capClosedCell b')) :=
  fun b b' hne => (X.trace.capping.cap_disjoint hne).mono
    (range_capClosedCell X b).le (range_capClosedCell X b').le

theorem capClosedCell_positive (X : SmoothCutCapTransition P Q D N)
    (b : X.trace.tubes.Boundary)
    (x : DifferentialGeometry.Topology.ClosedCell 3)
    (hx : (𝓡∂ 3).IsInteriorPoint x) :
    ∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3)
        (Subtype.val : DifferentialGeometry.Topology.ClosedCell 3 →
          EuclideanSpace ℝ (Fin 3)) x),
      ∃ hj : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (X.capClosedCell b) x),
        Orientation.map (Fin 3)
          ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
            (Subtype.val : DifferentialGeometry.Topology.ClosedCell 3 →
              EuclideanSpace ℝ (Fin 3)) x).toLinearMap hi).symm.trans
            (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
              (X.capClosedCell b) x).toLinearMap hj))
          ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
            (if b.2 then (1 : ℝˣ) else -1) •
              N.orientation.orientation (X.capClosedCell b x) :=
  letI : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := X.ballCharts
  letI : IsManifold (𝓡∂ 3) ∞ ThreeBall := X.ballSmooth
  by
    have hmde : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (⇑X.closedCellBallDiffeomorph) x :=
      X.closedCellBallDiffeomorph.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hmdφ : MDifferentiableAt (𝓡∂ 3) (𝓡 3) (⇑(X.trace.capping.cap b))
        (X.closedCellBallDiffeomorph x) :=
      (X.cap_smooth b).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hmdψ : MDifferentiableAt (𝓡∂ 3) (𝓡 3)
        (Subtype.val : ThreeBall → EuclideanSpace ℝ (Fin 3))
        (X.closedCellBallDiffeomorph x) :=
      X.ball_induced.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hy : (𝓡∂ 3).IsInteriorPoint (X.closedCellBallDiffeomorph x) :=
      (IsLocalDiffeomorphAt.isInteriorPoint_iff (n := ∞) (by simp)
        (X.closedCellBallDiffeomorph.isLocalDiffeomorph x)).mp hx
    have hchainCap : mfderiv (𝓡∂ 3) (𝓡 3)
        (fun z => X.trace.capping.cap b (X.closedCellBallDiffeomorph z)) x =
        (mfderiv (𝓡∂ 3) (𝓡 3) (⇑(X.trace.capping.cap b))
          (X.closedCellBallDiffeomorph x)).comp
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) (⇑X.closedCellBallDiffeomorph) x) :=
      mfderiv_comp x hmdφ hmde
    have hchainVal := mfderiv_comp x hmdψ hmde
    have hval : (Subtype.val : ThreeBall → EuclideanSpace ℝ (Fin 3)) ∘
        ⇑X.closedCellBallDiffeomorph =
        (Subtype.val : DifferentialGeometry.Topology.ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) :=
      funext fun z => congrArg Subtype.val
        (show X.closedCellBallDiffeomorph z = ⟨z.1, mem_closedBall_zero_iff.mpr z.2⟩ from rfl)
    rw [hval] at hchainVal
    obtain ⟨y, hyx⟩ : ∃ y : ThreeBall, X.closedCellBallDiffeomorph x = y := ⟨_, rfl⟩
    rw [hyx] at hy hchainCap hchainVal
    obtain ⟨hi', hj', hsign⟩ := X.cap_positive b y hy
    have hD : Function.Bijective (⇑(mfderiv (𝓡∂ 3) (𝓡∂ 3)
        (⇑X.closedCellBallDiffeomorph) x)) := by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (X.closedCellBallDiffeomorph) (by simp)]
      exact (X.closedCellBallDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).bijective
    have hA : (mfderiv (𝓡∂ 3) (𝓡 3)
        (Subtype.val : DifferentialGeometry.Topology.ClosedCell 3 →
          EuclideanSpace ℝ (Fin 3)) x).toLinearMap =
        ((mfderiv (𝓡∂ 3) (𝓡 3)
          (Subtype.val : ThreeBall → EuclideanSpace ℝ (Fin 3))
          y).toLinearMap).comp
          ((mfderiv (𝓡∂ 3) (𝓡∂ 3) (⇑X.closedCellBallDiffeomorph) x).toLinearMap) := by
      rw [hchainVal]
      rfl
    have hcapfun : ⇑(X.capClosedCell b) =
        fun z => X.trace.capping.cap b (X.closedCellBallDiffeomorph z) := rfl
    have hB : (mfderiv (𝓡∂ 3) (𝓡 3) (⇑(X.capClosedCell b)) x).toLinearMap =
        ((mfderiv (𝓡∂ 3) (𝓡 3) (⇑(X.trace.capping.cap b))
          y).toLinearMap).comp
          ((mfderiv (𝓡∂ 3) (𝓡∂ 3) (⇑X.closedCellBallDiffeomorph) x).toLinearMap) := by
      rw [hcapfun, hchainCap]
      rfl
    have hi : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3)
        (Subtype.val : DifferentialGeometry.Topology.ClosedCell 3 →
          EuclideanSpace ℝ (Fin 3)) x) := by
      have h := hi'.comp hD
      rw [hchainVal]
      exact h
    have hj : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (X.capClosedCell b) x) := by
      have h := hj'.comp hD
      rw [hcapfun, hchainCap]
      exact h
    refine ⟨hi, hj, ?_⟩
    rw [linearEquiv_symm_trans_comp_eq
      ((mfderiv (𝓡∂ 3) (𝓡 3)
        (Subtype.val : DifferentialGeometry.Topology.ClosedCell 3 →
          EuclideanSpace ℝ (Fin 3)) x).toLinearMap)
      ((mfderiv (𝓡∂ 3) (𝓡 3) (⇑(X.capClosedCell b)) x).toLinearMap)
      ((mfderiv (𝓡∂ 3) (𝓡 3)
        (Subtype.val : ThreeBall → EuclideanSpace ℝ (Fin 3))
        y).toLinearMap)
      ((mfderiv (𝓡∂ 3) (𝓡 3) (⇑(X.trace.capping.cap b))
        y).toLinearMap)
      ((mfderiv (𝓡∂ 3) (𝓡∂ 3) (⇑X.closedCellBallDiffeomorph) x).toLinearMap)
      hA hB hi hi' hj hj']
    rw [(X.capClosedCell_apply b x).trans (congrArg (X.trace.capping.cap b) hyx)]
    exact hsign

def boundaryFrameReversing (X : SmoothCutCapTransition P Q D N) : Prop :=
  ∀ (b : (SphericalTubeSystem.ofSmoothCutCapTransition X).Boundary)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v w : TangentSpace (𝓡 2) z),
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        P.toClosedOrientedManifold.Carrier :=
      (SphericalTubeSystem.ofSmoothCutCapTransition X).boundarySphere b ∘ X.attaching b
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡 3) (f z)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    let d := mfderiv (𝓡 2) (𝓡 3) f z
    let e := mfderiv (𝓡 2) (𝓡 3)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3)) z
    (0 < ((P.toClosedOrientedManifold.orientation.orientation (f z)).someBasis (by
      change Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
      simp)).det
      (Fin.cons ((SphericalTubeSystem.ofSmoothCutCapTransition X).outwardVector b
          (X.attaching b z)) (Fin.cons (d v) (Fin.cons (d w) ![])))) ↔
      (if b.2 then (1 : ℝ) else -1) *
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          (Fin.cons z.1 (Fin.cons (e v) (Fin.cons (e w) ![]))) < 0

noncomputable def toSphericalCapping (X : SmoothCutCapTransition P Q D N)
    (hboundary : X.boundaryFrameReversing) :
    DifferentialGeometry.Topology.SphericalCapping P.toClosedOrientedManifold
      N.toClosedOrientedManifold (SphericalTubeSystem.ofSmoothCutCapTransition X) where
  coreCharts := X.coreCharts
  coreSmooth := X.coreSmooth
  core_induced := X.core_induced
  core_compact := isCompact_iff_compactSpace.mpr X.core_compact
  core_boundary := X.core_boundary
  coreInclusion := X.trace.capping.coreInclusion
  core_embedding := X.core_inclusion_smooth
  cap := fun b => X.capClosedCell b
  cap_embedding := fun b => X.capClosedCell_isSmoothEmbedding b
  attaching := X.attaching
  boundary_eq := fun b z => X.capClosedCell_boundary_eq b z
  exhaustive := X.exhaustive_capClosedCell
  core_cap_intersection := fun b => X.core_cap_intersection_capClosedCell b
  cap_disjoint := X.cap_disjoint_capClosedCell
  core_positive := X.core_positive
  cap_positive := fun b x hx => X.capClosedCell_positive b x hx
  boundary_orientation_reversing := hboundary

noncomputable def toSphericalCappingCompletion (X : SmoothCutCapTransition P Q D N)
    (hboundary : X.boundaryFrameReversing) : SphericalCappingCompletion X where
  capping := X.toSphericalCapping hboundary
  coreInclusion_eq := fun _ => rfl

noncomputable def toSmoothCutCapCompletion (X : SmoothCutCapTransition P Q D N)
    (hboundary : X.boundaryFrameReversing) : SmoothCutCapCompletion X :=
  SmoothCutCapCompletion.ofSphericalCappingCompletion X (X.toSphericalCappingCompletion hboundary)

end SmoothCutCapTransition

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end

section

set_option autoImplicit false
noncomputable section

open Set Function Manifold Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

variable {P Q D N : OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)

theorem SmoothCutCapTransition.outwardVector_eq (b : X.trace.tubes.Boundary)
    (z : Sphere 2) :
    (SphericalTubeSystem.ofSmoothCutCapTransition X).outwardVector b z =
      mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) (X.trace.tubes.tube b.1)
        (z, TubeSystem.boundaryLevel b.2)
        (0, (if b.2 then (-1 : ℝ) else 1) • EuclideanSpace.single 0 (1 : ℝ)) := by
  rcases b with ⟨i, side⟩
  cases side <;> simp only [DifferentialGeometry.Topology.SphericalTubeSystem.outwardVector,
    Bool.false_eq_true, ite_false, ite_true, one_smul, neg_smul]
  all_goals rfl

theorem SmoothCutCapTransition.boundaryFrameReversing_iff_tubeFrame :
    X.boundaryFrameReversing ↔
      ∀ (b : X.trace.tubes.Boundary) (z : Sphere 2) (v w : TangentSpace (𝓡 2) z),
        let β := X.trace.tubes.boundarySphere b ∘ X.attaching b
        0 < ((P.orientation.orientation (β z)).someBasis (by
          change Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
          simp)).det
          ![mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) (X.trace.tubes.tube b.1)
              (X.attaching b z, TubeSystem.boundaryLevel b.2)
              (0, (if b.2 then (-1 : ℝ) else 1) • EuclideanSpace.single 0 (1 : ℝ)),
            mfderiv (𝓡 2) (𝓡 3) β z v, mfderiv (𝓡 2) (𝓡 3) β z w] ↔
          (if b.2 then (1 : ℝ) else -1) * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
            ![z.val, mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere 2 → EuclideanSpace ℝ (Fin 3)) z v,
              mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere 2 → EuclideanSpace ℝ (Fin 3)) z w] < 0 := by
  have heq (b : X.trace.tubes.Boundary) :
      (SphericalTubeSystem.ofSmoothCutCapTransition X).boundarySphere b =
        X.trace.tubes.boundarySphere b := rfl
  constructor
  · intro h b z v w
    have hh := h b z v w
    dsimp only at hh ⊢
    erw [X.outwardVector_eq, heq] at hh
    exact hh
  · intro h b z v w
    have hh := h b z v w
    dsimp only at hh ⊢
    erw [X.outwardVector_eq, heq]
    exact hh

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SphericalCappingCompletion.lean ======
