-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCoreComponentRetraction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PuncturedCoreComponent.lean, DifferentialGeometry/Topology/VanKampen/SimplyConnectedStarCover.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCarrierStarCover.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCarrierCoreCapCoverFrontier.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCarrierSeamCollarReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCarrierCollaredStarCover.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCoreRetraction
import Submission.DG.Topology.VanKampen.SimplyConnectedUnion
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildParent
import Submission.DG.Topology.Manifold.InteriorImage
import Submission.DG.Topology.Manifold.SmoothBicollar
import Submission.DG.Topology.VanKampen.SmoothTwoSidedCollarBridge
import Submission.DG.Topology.Embedding.Sphere
import Submission.DG.Topology.Embedding.Factor
import Submission.DG.Topology.Manifold.SmoothEmbeddingDiffeomorph
import Submission.DG.Topology.FundamentalGroup.HomotopyEquiv
import Submission.DG.Topology.FundamentalGroup.Sphere

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCoreComponentRetraction.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

namespace TubeSystem

section ShrinkTime

theorem shrinkTime_le_one_of_le_one (s : I) {t : ℝ} (ht : t ≤ 1) :
    shrinkTime s t ≤ 1 := by
  rcases lt_or_ge 0 t with h | h
  · rw [shrinkTime_of_pos h]
    refine max_le ht ?_
    nlinarith [s.2.1, s.2.2, h, ht]
  · rw [shrinkTime_of_nonpos (not_lt.mpr h)]
    exact le_trans (min_le_left t ((1 - (s : ℝ)) * t - s)) ht

theorem neg_one_le_shrinkTime_of_neg_one_le (s : I) {t : ℝ} (ht : -1 ≤ t) :
    -1 ≤ shrinkTime s t := by
  rcases lt_or_ge 0 t with h | h
  · rw [shrinkTime_of_pos h]
    exact le_trans (by linarith) (le_max_left _ _)
  · rw [shrinkTime_of_nonpos (not_lt.mpr h)]
    refine le_min ht ?_
    have hs : (0 : ℝ) ≤ 1 - (s : ℝ) := by linarith [s.2.2]
    have h1 : (1 - (s : ℝ)) * (-1) ≤ (1 - (s : ℝ)) * t :=
      mul_le_mul_of_nonneg_left ht hs
    nlinarith

theorem shrinkTime_one_eq_neg_one_of_nonpos {u : ℝ} (h₁ : u ≤ 0) (h₂ : -1 ≤ u) :
    shrinkTime 1 u = -1 := by
  rw [shrinkTime_of_nonpos (not_lt.mpr h₁)]
  simp only [sub_self, zero_mul, zero_sub]
  exact min_eq_right h₂

theorem shrinkTime_one_eq_one_of_pos_of_le_one {u : ℝ} (h₁ : 0 < u) (h₂ : u ≤ 1) :
    shrinkTime 1 u = 1 := by
  rw [shrinkTime_of_pos h₁]
  simp only [sub_self, zero_mul, zero_add]
  exact max_eq_right h₂

theorem shrinkTime_one_comp_shrinkTime (s : I) (t : ℝ) :
    shrinkTime 1 (shrinkTime s t) = shrinkTime 1 t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rcases lt_or_ge (-1 : ℝ) t with h₁ | h₁
    · have hle : shrinkTime s t ≤ 0 := by
        rw [shrinkTime_of_nonpos (not_lt.mpr h.le)]
        exact le_trans (min_le_left t ((1 - (s : ℝ)) * t - s)) h.le
      have hge : -1 ≤ shrinkTime s t := neg_one_le_shrinkTime_of_neg_one_le s (le_of_lt h₁)
      rw [shrinkTime_one_eq_neg_one_of_nonpos hle hge,
        shrinkTime_one_eq_neg_one_of_nonpos h.le (le_of_lt h₁)]
    · rw [shrinkTime_eq_self_of_le_neg_one s.2.1 h₁]
  · subst h
    have hle : shrinkTime s 0 ≤ 0 := by
      rw [shrinkTime_of_nonpos (not_lt.mpr le_rfl)]
      exact le_trans (min_le_left 0 ((1 - (s : ℝ)) * 0 - s)) le_rfl
    have hge : -1 ≤ shrinkTime s 0 := neg_one_le_shrinkTime_of_neg_one_le s (by norm_num)
    rw [shrinkTime_one_eq_neg_one_of_nonpos hle hge,
      shrinkTime_one_eq_neg_one_of_nonpos le_rfl (by norm_num)]
  · rcases lt_or_ge t 1 with h₁ | h₁
    · have hge : 0 < shrinkTime s t := by
        rw [shrinkTime_of_pos h]
        exact lt_of_lt_of_le h (le_max_left _ _)
      have hle : shrinkTime s t ≤ 1 := shrinkTime_le_one_of_le_one s (le_of_lt h₁)
      rw [shrinkTime_one_eq_one_of_pos_of_le_one hge hle,
        shrinkTime_one_eq_one_of_pos_of_le_one h (le_of_lt h₁)]
    · rw [shrinkTime_eq_self_of_one_le s.2.1 h₁]

theorem shrinkTube_one_comp_shrinkTube (s : I) (z : TubeDomain) :
    shrinkTube 1 (shrinkTube s z) = shrinkTube 1 z := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact shrinkTime_one_comp_shrinkTime s z.2.1

end ShrinkTime

section CoreFun

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

theorem coreFun_tube_one (a : T.Index) (z : TubeDomain) :
    T.coreFun ((1 : I), T.tube a z) = T.tube a (shrinkTube 1 z) := by
  classical
  by_cases hz : (-1 : ℝ) < z.2.1 ∧ z.2.1 < 1
  · rw [T.coreFun_eq_of_mem_removedBand (p := ((1 : I), T.tube a z)) ⟨z, hz, rfl⟩,
      T.tubeCoord_eq_of_eq_tube (x := T.tube a z) (mem_range_self z) rfl]
  · have hnotmem : ∀ a', T.tube a z ∉ T.removedBand a' := by
      intro a' ha'
      by_cases h : a' = a
      · subst a'
        obtain ⟨z', hz', hz'x⟩ := ha'
        have hzz : z' = z := (T.embedding a).injective hz'x
        exact hz (hzz ▸ hz')
      · exact (Set.disjoint_left.mp (T.disjoint h))
          (T.removedBand_subset_range a' ha') (Set.mem_range_self z)
    have hself : shrinkTube 1 z = z := by
      refine Prod.ext rfl (Subtype.ext ?_)
      have hle : z.2.1 ≤ -1 ∨ 1 ≤ z.2.1 := by
        by_cases h₁ : z.2.1 ≤ -1
        · exact Or.inl h₁
        · refine Or.inr ?_
          by_contra h₂
          exact hz ⟨not_le.mp h₁, not_le.mp h₂⟩
      rcases hle with h | h
      · exact shrinkTime_eq_self_of_le_neg_one (s := (1 : ℝ)) (by norm_num) h
      · exact shrinkTime_eq_self_of_one_le (s := (1 : ℝ)) (by norm_num) h
    rw [T.coreFun_eq_self_of_not_mem hnotmem, hself]

theorem coreFun_one_comp_coreFun (s : I) (x : M) :
    T.coreFun ((1 : I), T.coreFun (s, x)) = T.coreFun ((1 : I), x) := by
  classical
  by_cases h : ∃ a, x ∈ T.removedBand a
  · obtain ⟨a, ha⟩ := h
    set z := T.tubeCoord a x (T.removedBand_subset_range a ha) with hzdef
    have hxz : T.tube a z = x := T.tube_tubeCoord a x (T.removedBand_subset_range a ha)
    rw [← hxz]
    rw [T.coreFun_eq_of_mem_removedBand (p := (s, T.tube a z)) (by rw [hxz]; exact ha),
      T.tubeCoord_eq_of_eq_tube (x := T.tube a z) (mem_range_self z) rfl,
      T.coreFun_tube_one a (shrinkTube s z), T.coreFun_tube_one a z,
      shrinkTube_one_comp_shrinkTube]
  · rw [T.coreFun_eq_self_of_not_mem (p := (s, x)) fun a ha' => h ⟨a, ha'⟩]

theorem coreFun_one_comp_coreFun_of_mem_puncturedCore {x : M} (hx : x ∈ T.puncturedCore)
    (s : I) : T.coreFun ((1 : I), T.coreFun (s, x)) = T.coreFun ((1 : I), x) := by
  let _ := hx
  exact T.coreFun_one_comp_coreFun s x

end CoreFun


section Component

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] (T : TubeSystem M)

def puncturedCoreComponent (c : ConnectedComponents ↥T.core) : Set ↥T.puncturedCore :=
  {u | ConnectedComponents.mk ⟨T.coreFun ((1 : I), (u : M)),
    T.coreFun_mem_core (p := ((1 : I), (u : M))) u.2⟩ = c}

omit [T2Space M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem mem_puncturedCoreComponent_iff (c : ConnectedComponents ↥T.core)
    (u : ↥T.puncturedCore) :
    u ∈ T.puncturedCoreComponent c ↔
      ConnectedComponents.mk ⟨T.coreFun ((1 : I), (u : M)),
        T.coreFun_mem_core (p := ((1 : I), (u : M))) u.2⟩ = c :=
  Iff.rfl

omit [T2Space M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem mem_puncturedCoreComponent_of_mem_connectedComponents
    {c : ConnectedComponents ↥T.core} {x : ↥T.core} (hx : ConnectedComponents.mk x = c) :
    (⟨(x : M), T.core_subset_puncturedCore x.2⟩ : ↥T.puncturedCore) ∈
      T.puncturedCoreComponent c := by
  have h : (⟨T.coreFun ((1 : I), (x : M)),
      T.coreFun_mem_core (p := ((1 : I), (x : M)))
        (T.core_subset_puncturedCore x.2)⟩ : ↥T.core) = x :=
    Subtype.ext (T.coreFun_eq_self_of_mem_core x.2 1)
  exact (mem_puncturedCoreComponent_iff T c
    ⟨(x : M), T.core_subset_puncturedCore x.2⟩).mpr
    ((congrArg ConnectedComponents.mk h).trans hx)

omit [T2Space M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem coreFun_mem_puncturedCoreComponent {c : ConnectedComponents ↥T.core} (s : I)
    {u : ↥T.puncturedCore} (h : u ∈ T.puncturedCoreComponent c) :
    (⟨T.coreFun (s, (u : M)), T.coreFun_mem_puncturedCore u.2⟩ : ↥T.puncturedCore) ∈
      T.puncturedCoreComponent c := by
  have hpt : (⟨T.coreFun ((1 : I), T.coreFun (s, (u : M))),
      T.coreFun_mem_core (p := ((1 : I), T.coreFun (s, (u : M))))
        (T.coreFun_mem_puncturedCore u.2)⟩ : ↥T.core) =
      ⟨T.coreFun ((1 : I), (u : M)),
        T.coreFun_mem_core (p := ((1 : I), (u : M))) u.2⟩ :=
    Subtype.ext (T.coreFun_one_comp_coreFun s (u : M))
  exact (mem_puncturedCoreComponent_iff T c
    ⟨T.coreFun (s, (u : M)), T.coreFun_mem_puncturedCore u.2⟩).mpr
    ((congrArg ConnectedComponents.mk hpt).trans ((mem_puncturedCoreComponent_iff T c u).mp h))

noncomputable def coreComponentInclusion (c : ConnectedComponents ↥T.core) :
    C(ComponentCarrier c, ↥(T.puncturedCoreComponent c)) where
  toFun v := ⟨⟨(v.1 : M), T.core_subset_puncturedCore v.1.2⟩,
    T.mem_puncturedCoreComponent_of_mem_connectedComponents v.2⟩
  continuous_toFun := by
    have h₁ : Continuous fun v : ComponentCarrier c => (v.1 : M) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (h₁.subtype_mk fun v => T.core_subset_puncturedCore v.1.2).subtype_mk
      fun v => T.mem_puncturedCoreComponent_of_mem_connectedComponents v.2

noncomputable def coreComponentRetraction
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    C(↥(T.puncturedCoreComponent c), ComponentCarrier c) where
  toFun u := ⟨⟨T.coreFun ((1 : I), (u.1 : M)),
    T.coreFun_mem_core (p := ((1 : I), (u.1 : M))) u.1.2⟩,
    (mem_puncturedCoreComponent_iff T c u.1).mp u.2⟩
  continuous_toFun := by
    have h₂ : Continuous fun u : ↥(T.puncturedCoreComponent c) => (u.1 : ↥T.puncturedCore) :=
      continuous_subtype_val
    have h₁ : Continuous fun u : ↥(T.puncturedCoreComponent c) => ((1 : I), u.1) :=
      continuous_const.prodMk h₂
    have hmain : Continuous fun u : ↥(T.puncturedCoreComponent c) =>
        T.coreFun ((1 : I), (u.1 : M)) :=
      Continuous.comp (T.continuous_coreFun hsm) h₁
    exact (hmain.subtype_mk fun u =>
      T.coreFun_mem_core (p := ((1 : I), (u.1 : M))) u.1.2).subtype_mk
      fun u => (mem_puncturedCoreComponent_iff T c u.1).mp u.2

omit [IsManifold ThreeModel ∞ M] in
theorem coreComponentRetraction_comp_coreComponentInclusion
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    (coreComponentRetraction T hsm c).comp (coreComponentInclusion T c) =
      ContinuousMap.id (ComponentCarrier c) := by
  ext v
  exact T.coreFun_eq_self_of_mem_core v.1.2 1

noncomputable def coreComponentHomotopy
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    ContinuousMap.Homotopy (ContinuousMap.id ↥(T.puncturedCoreComponent c))
      ((coreComponentInclusion T c).comp (coreComponentRetraction T hsm c)) where
  toFun p := ⟨⟨T.coreFun (p.1, (p.2.1 : M)), T.coreFun_mem_puncturedCore p.2.1.2⟩,
    T.coreFun_mem_puncturedCoreComponent p.1 p.2.2⟩
  continuous_toFun := by
    have h₂ : Continuous fun p : I × ↥(T.puncturedCoreComponent c) =>
        (p.2.1 : ↥T.puncturedCore) :=
      continuous_subtype_val.comp continuous_snd
    have h₁ : Continuous fun p : I × ↥(T.puncturedCoreComponent c) => (p.1, p.2.1) :=
      continuous_fst.prodMk h₂
    have hmain : Continuous fun p : I × ↥(T.puncturedCoreComponent c) =>
        T.coreFun (p.1, (p.2.1 : M)) :=
      Continuous.comp (T.continuous_coreFun hsm) h₁
    exact (hmain.subtype_mk fun p => T.coreFun_mem_puncturedCore p.2.1.2).subtype_mk
      fun p => T.coreFun_mem_puncturedCoreComponent p.1 p.2.2
  map_zero_left u := by
    apply Subtype.ext
    apply Subtype.ext
    exact T.coreFun_zero ((0 : I), (u.1 : M))
  map_one_left u := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

omit [IsManifold ThreeModel ∞ M] in
theorem coreComponentInclusion_comp_coreComponentRetraction_homotopic_id
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    ((coreComponentInclusion T c).comp (coreComponentRetraction T hsm c)).Homotopic
      (ContinuousMap.id ↥(T.puncturedCoreComponent c)) :=
  ⟨(coreComponentHomotopy T hsm c).symm⟩

noncomputable def puncturedCoreComponentHomotopyEquivCoreComponent
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    ↥(T.puncturedCoreComponent c) ≃ₕ ComponentCarrier c :=
  (homotopyEquivOfRetraction (coreComponentInclusion T c) (coreComponentRetraction T hsm c)
    (coreComponentRetraction_comp_coreComponentInclusion T hsm c)
    (coreComponentInclusion_comp_coreComponentRetraction_homotopic_id T hsm c)).symm

omit [IsManifold ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCoreComponent_iff_coreComponent
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    SimplyConnectedSpace ↥(T.puncturedCoreComponent c) ↔
      SimplyConnectedSpace (ComponentCarrier c) :=
  (puncturedCoreComponentHomotopyEquivCoreComponent T hsm c).simplyConnectedSpace_iff

omit [IsManifold ThreeModel ∞ M] in
theorem simplyConnectedSpace_coreComponent_of_puncturedCoreComponent
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core)
    (h : SimplyConnectedSpace ↥(T.puncturedCoreComponent c)) :
    SimplyConnectedSpace (ComponentCarrier c) :=
  (puncturedCoreComponentHomotopyEquivCoreComponent T hsm c).simplyConnectedSpace_iff.mp h

end Component

end TubeSystem

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem simplyConnectedSpace_childCore_of_puncturedCoreComponent
    (c : ConnectedComponents Q.Carrier)
    (h : SimplyConnectedSpace
      ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c))) :
    SimplyConnectedSpace (E.ChildCore c) :=
  TubeSystem.simplyConnectedSpace_coreComponent_of_puncturedCoreComponent
    (T := E.trace.tubes) (fun a => E.tube_smooth a) (E.childCoreComponent c) h

noncomputable def childCoreInclusionRestrict (c : ConnectedComponents Q.Carrier)
    {U : Set (E.ChildCarrier c)} (hU : Set.range (E.childCoreInclusion c) ⊆ U) :
    C(E.ChildCore c, ↥U) :=
  ⟨fun x => ⟨E.childCoreInclusion c x, hU (Set.mem_range_self x)⟩,
    (E.childCoreInclusion c).continuous.subtype_mk _⟩

structure ChildCarrierCoreCapCover (c : ConnectedComponents Q.Carrier) : Type u where
  U : Set (E.ChildCarrier c)
  V : Set (E.ChildCarrier c)
  x₀ : E.ChildCarrier c
  isOpen_U : IsOpen U
  isOpen_V : IsOpen V
  cover : U ∪ V = univ
  mem_x₀_U : x₀ ∈ U
  mem_x₀_V : x₀ ∈ V
  core_subset_U : Set.range (E.childCoreInclusion c) ⊆ U
  cap_subset_V : (⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) ⊆ V
  simplyConnected_V : SimplyConnectedSpace ↥V
  pathConnected_inter : PathConnectedSpace ↥(U ∩ V)
  retraction : C(↥U, E.ChildCore c)
  retraction_comp_inclusion :
    retraction.comp (childCoreInclusionRestrict E c core_subset_U) =
      ContinuousMap.id (E.ChildCore c)
  inclusion_comp_retraction_homotopic :
    ((childCoreInclusionRestrict E c core_subset_U).comp retraction).Homotopic
      (ContinuousMap.id ↥U)

theorem childCarrierOpenCover_of_childCarrierCoreCapCover
    (hd : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
        E.ChildCarrierCoreCapCover c)
    (hcore : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
        SimplyConnectedSpace (E.ChildCore c)) :
    E.childCarrierOpenCover := by
  intro c hpar
  let d := hd c hpar
  have hUsc : SimplyConnectedSpace ↥d.U :=
    (homotopyEquivOfRetraction (childCoreInclusionRestrict E c d.core_subset_U) d.retraction
      d.retraction_comp_inclusion d.inclusion_comp_retraction_homotopic).simplyConnectedSpace_iff.mp
      (hcore c hpar)
  exact ⟨d.U, d.V, d.x₀, d.isOpen_U, d.isOpen_V, d.cover, d.mem_x₀_U, d.mem_x₀_V,
    d.core_subset_U, d.cap_subset_V, hUsc, d.simplyConnected_V, d.pathConnected_inter⟩

theorem child_simplyConnected_of_childCarrierCoreCapCover
    (hd : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
        E.ChildCarrierCoreCapCover c)
    (hpc : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace
        ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)))
    (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    SimplyConnectedSpace (Q.component c).Carrier :=
  E.child_simplyConnected_of_childCarrierOpenCover
    (E.childCarrierOpenCover_of_childCarrierCoreCapCover hd
      fun c _ => E.simplyConnectedSpace_childCore_of_puncturedCoreComponent c (hpc c)) c

end SmoothCutCapTransition

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCoreComponentRetraction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PuncturedCoreComponent.lean ======
section


set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

def componentwiseSimplyConnected : Prop :=
  ∀ c : ConnectedComponents ↥T.puncturedCore, SimplyConnectedSpace (ComponentCarrier c)

theorem componentwiseSimplyConnected_of_simplyConnectedSpace
    [SimplyConnectedSpace ↥T.puncturedCore] : T.componentwiseSimplyConnected := by
  intro c
  have hsub : Subsingleton (ConnectedComponents ↥T.puncturedCore) := inferInstance
  have hset : {x : ↥T.puncturedCore | ConnectedComponents.mk x = c} = univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => hsub.elim _ _⟩
  have he : ComponentCarrier c ≃ₜ ↥T.puncturedCore :=
    (Homeomorph.setCongr hset).trans (Homeomorph.Set.univ ↥T.puncturedCore)
  exact he.toHomotopyEquiv.simplyConnectedSpace

theorem componentwiseSimplyConnected_of_isEmpty [IsEmpty T.Index] [SimplyConnectedSpace M] :
    T.componentwiseSimplyConnected :=
  @componentwiseSimplyConnected_of_simplyConnectedSpace M _ T
    ((simplyConnectedSpace_puncturedCore_iff_of_isEmpty T).mpr inferInstance)

end TubeSystem

theorem not_forall_simplyConnectedSpace_puncturedCore :
    ¬ (∀ (M : Type) (_ : TopologicalSpace M) (T : TubeSystem M),
      SimplyConnectedSpace ↥T.puncturedCore) := by
  intro h
  obtain ⟨M, htop, T, _, hcon⟩ :=
    exists_tubeSystem_nonemptyIndex_not_simplyConnectedSpace_puncturedCore
  exact hcon (h M htop T)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PuncturedCoreComponent.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/SimplyConnectedStarCover.lean ======
section


set_option autoImplicit false

noncomputable section

open Set

universe u v

namespace DifferentialGeometry.Topology.VanKampen

private noncomputable def subtypePreimageHomeomorph {X : Type u} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) : {x : ↥B // x.1 ∈ A} ≃ₜ ↥A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun a := ⟨⟨a.1, hAB a.2⟩, a.2⟩
  left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
  right_inv := fun _ => Subtype.ext rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

private theorem simplyConnectedSpace_of_homeomorph {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (hA : SimplyConnectedSpace A) :
    SimplyConnectedSpace B :=
  (e.toHomotopyEquiv.simplyConnectedSpace_iff).mp hA

private theorem pathConnectedSpace_of_homeomorph {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (hA : PathConnectedSpace A) : PathConnectedSpace B := by
  have h : IsPathConnected (Set.univ : Set A) := pathConnectedSpace_iff_univ.mp hA
  have h2 : IsPathConnected (Set.univ : Set B) := by
    have h3 := h.image e.continuous
    rwa [Set.image_univ, e.surjective.range_eq] at h3
  exact pathConnectedSpace_iff_univ.mpr h2

private theorem simplyConnectedSpace_of_subtype_preimage {X : Type u} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) (hA : SimplyConnectedSpace ↥A) :
    SimplyConnectedSpace {x : ↥B // x.1 ∈ A} :=
  simplyConnectedSpace_of_homeomorph (subtypePreimageHomeomorph hAB).symm hA

private theorem pathConnectedSpace_of_subtype_preimage {X : Type u} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) (hA : PathConnectedSpace ↥A) :
    PathConnectedSpace {x : ↥B // x.1 ∈ A} :=
  pathConnectedSpace_of_homeomorph (subtypePreimageHomeomorph hAB).symm hA

private theorem fin_castSucc_ne_last {n : ℕ} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hval := congrArg Fin.val h
  simp at hval
  omega

private theorem iUnion_fin_succ_eq {X : Type u} {n : ℕ} (V : Fin (n + 1) → Set X) :
    (⋃ i : Fin (n + 1), V i) =
      (⋃ i : Fin n, V i.castSucc) ∪ V (Fin.last n) :=
  Set.iUnion_fin_add_one_eq_iUnion_castSucc V

theorem simplyConnectedSpace_of_injective_fundamentalGroup {K : Type u} {X : Type u}
    [TopologicalSpace K] [TopologicalSpace X] [PathConnectedSpace K] (f : C(K, X)) (x₀ : K)
    [SimplyConnectedSpace X] (hf : Function.Injective (FundamentalGroup.map f x₀)) :
    SimplyConnectedSpace K :=
  (simplyConnectedSpace_iff_fundamentalGroup_subsingleton K x₀).2
    ⟨fun _ _ => hf (Subsingleton.elim _ _)⟩

theorem simplyConnectedSpace_of_open_cover_of_pairwise_disjoint
    {X : Type u} [TopologicalSpace X] {n : ℕ}
    (U : Set X) (V : Fin n → Set X) (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hcover : U ∪ ⋃ i, V i = univ)
    (hdisj : Pairwise fun i j => Disjoint (V i) (V j))
    [SimplyConnectedSpace ↥U] [∀ i, SimplyConnectedSpace ↥(V i)]
    [∀ i, SimplyConnectedSpace ↥(U ∩ V i)] :
    SimplyConnectedSpace X := by
  classical
  have key : ∀ (n : ℕ) (U : Set X) (V : Fin n → Set X),
      IsOpen U → (∀ i, IsOpen (V i)) → Pairwise (fun i j => Disjoint (V i) (V j)) →
      SimplyConnectedSpace ↥U → (∀ i, SimplyConnectedSpace ↥(V i)) →
      (∀ i, SimplyConnectedSpace ↥(U ∩ V i)) →
      SimplyConnectedSpace ↥(U ∪ ⋃ i, V i) := by
    intro n
    induction n with
    | zero =>
      intro U V _ _ _ hUsc _ _
      have h : (U ∪ ⋃ i : Fin 0, V i) = U := by simp
      rw [h]
      exact hUsc
    | succ n ih =>
      intro U V hU hV hdisj hUsc hVsc hUscI
      let W : Fin n → Set X := fun i => V i.castSucc
      let Y : Set X := V (Fin.last n)
      have hWopen : ∀ i, IsOpen (W i) := fun i => hV i.castSucc
      have hWsc : ∀ i, SimplyConnectedSpace ↥(W i) := fun i => hVsc i.castSucc
      have hWdisj : Pairwise fun i j => Disjoint (W i) (W j) :=
        fun i j hij => hdisj fun h => hij (Fin.castSucc_inj.mp h)
      have hWscI : ∀ i, SimplyConnectedSpace ↥(U ∩ W i) := fun i => hUscI i.castSucc
      have hscUY : SimplyConnectedSpace ↥(U ∩ Y) := hUscI (Fin.last n)
      have ihapp : SimplyConnectedSpace ↥(U ∪ ⋃ i : Fin n, W i) :=
        ih U W hU hWopen hWdisj hUsc hWsc hWscI
      have hdisjY : ∀ i : Fin n, Disjoint (W i) Y := fun i =>
        hdisj (fin_castSucc_ne_last i)
      rw [iUnion_fin_succ_eq V, ← Set.union_assoc]
      have hUo : IsOpen (U ∪ ⋃ i : Fin n, W i) :=
        hU.union (isOpen_iUnion fun i => hWopen i)
      have hYo : IsOpen Y := hV (Fin.last n)
      have hinter : (U ∪ ⋃ i : Fin n, W i) ∩ Y = U ∩ Y := by
        ext x
        constructor
        · rintro ⟨hx, hxY⟩
          rcases hx with hx | hx
          · exact ⟨hx, hxY⟩
          · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
            have hne : (W i ∩ Y) = ∅ := Set.disjoint_iff_inter_eq_empty.mp (hdisjY i)
            exact absurd (show x ∈ W i ∩ Y from ⟨hxi, hxY⟩) (by rw [hne]; exact not_false)
        · rintro ⟨hx, hxY⟩
          exact ⟨Or.inl hx, hxY⟩
      obtain ⟨z⟩ := (inferInstance : Nonempty ↥(U ∩ Y))
      let x₀ : ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y) := ⟨z.1, Or.inl (Or.inl z.2.1)⟩
      have hx₀ : x₀ ∈ (Subtype.val ⁻¹' (U ∪ ⋃ i : Fin n, W i) :
            Set ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y)) ∩
          (Subtype.val ⁻¹' Y : Set ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y)) :=
        ⟨Or.inl z.2.1, z.2.2⟩
      have hscA : SimplyConnectedSpace
          ↥(Subtype.val ⁻¹' (U ∪ ⋃ i : Fin n, W i) :
            Set ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y)) :=
        simplyConnectedSpace_of_subtype_preimage Set.subset_union_left ihapp
      have hscY : SimplyConnectedSpace
          ↥(Subtype.val ⁻¹' Y : Set ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y)) :=
        simplyConnectedSpace_of_subtype_preimage Set.subset_union_right (hVsc (Fin.last n))
      have hpc : PathConnectedSpace
          ↥((Subtype.val ⁻¹' (U ∪ ⋃ i : Fin n, W i) :
              Set ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y)) ∩
            (Subtype.val ⁻¹' Y : Set ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y))) := by
        have hset : ((Subtype.val ⁻¹' (U ∪ ⋃ i : Fin n, W i) :
              Set ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y)) ∩
            (Subtype.val ⁻¹' Y : Set ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y))) =
            (Subtype.val ⁻¹' (U ∩ Y) : Set ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y)) := by
          rw [← Set.preimage_inter, hinter]
        rw [hset]
        exact pathConnectedSpace_of_subtype_preimage
          (A := U ∩ Y) (B := (U ∪ ⋃ i : Fin n, W i) ∪ Y)
          (Set.inter_subset_right.trans Set.subset_union_right) inferInstance
      exact simplyConnectedSpace_of_open_cover
        (Subtype.val ⁻¹' (U ∪ ⋃ i : Fin n, W i) :
          Set ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y))
        (Subtype.val ⁻¹' Y : Set ↥((U ∪ ⋃ i : Fin n, W i) ∪ Y))
        (hUo.preimage continuous_subtype_val) (hYo.preimage continuous_subtype_val)
        (by
          rw [← Set.preimage_union]
          exact Set.eq_univ_of_forall fun x => x.2)
        x₀ hx₀
  have hfin := key n U V hU hV hdisj inferInstance inferInstance inferInstance
  rw [hcover] at hfin
  exact (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace_iff.mp hfin

theorem simplyConnectedSpace_of_open_cover_of_pairwise_disjoint_of_fintype
    {X : Type u} [TopologicalSpace X] {ι : Type v} [Finite ι]
    (U : Set X) (V : ι → Set X) (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hcover : U ∪ ⋃ i, V i = univ)
    (hdisj : Pairwise fun i j => Disjoint (V i) (V j))
    [SimplyConnectedSpace ↥U] [∀ i, SimplyConnectedSpace ↥(V i)]
    [∀ i, SimplyConnectedSpace ↥(U ∩ V i)] :
    SimplyConnectedSpace X := by
  classical
  have hFintype : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let V' : Fin (Fintype.card ι) → Set X := fun i => V (e.symm i)
  have hV' : ∀ i, IsOpen (V' i) := fun i => hV _
  have hdisj' : Pairwise fun i j => Disjoint (V' i) (V' j) :=
    fun i j hij => hdisj fun h => hij (e.symm.injective h)
  have hVsc : ∀ i : Fin (Fintype.card ι), SimplyConnectedSpace ↥(V' i) :=
    fun i => inferInstanceAs (SimplyConnectedSpace ↥(V (e.symm i)))
  have hUsc : ∀ i : Fin (Fintype.card ι), SimplyConnectedSpace ↥(U ∩ V' i) :=
    fun i => inferInstanceAs (SimplyConnectedSpace ↥(U ∩ V (e.symm i)))
  have hunion : (⋃ i : Fin (Fintype.card ι), V' i) = ⋃ i : ι, V i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨e.symm i, hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨e i, by simpa [V'] using hxi⟩
  exact simplyConnectedSpace_of_open_cover_of_pairwise_disjoint (X := X) U V' hU hV'
    (by rw [hunion]; exact hcover) hdisj'

end DifferentialGeometry.Topology.VanKampen
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/SimplyConnectedStarCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCarrierStarCover.lean ======
section


set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology.VanKampen in
theorem child_simplyConnected_of_starCover {P Q D N : OrientedThreeStage.{u}}
    (E : SmoothCutCapTransition P Q D N) (c : ConnectedComponents Q.Carrier)
    (U : Set (E.ChildCarrier c)) (V : E.ChildCapBoundary c → Set (E.ChildCarrier c))
    (hU : IsOpen U) (hV : ∀ b, IsOpen (V b))
    (hcover : U ∪ ⋃ b, V b = univ)
    (hdisj : Pairwise fun b b' => Disjoint (V b) (V b'))
    [hUsc : SimplyConnectedSpace ↥U] [hVsc : ∀ b, SimplyConnectedSpace ↥(V b)]
    [hInt : ∀ b, SimplyConnectedSpace ↥(U ∩ V b)] :
    SimplyConnectedSpace (Q.component c).Carrier :=
  @simplyConnectedSpace_of_open_cover_of_pairwise_disjoint_of_fintype
    (E.ChildCarrier c) _ (E.ChildCapBoundary c) _ U V hU hV hcover hdisj
    hUsc hVsc hInt

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCarrierStarCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCarrierCoreCapCoverFrontier.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace DifferentialGeometry.Topology.Manifold

theorem isOpen_image_of_isImmersion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I' : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I' ∞ M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ E' G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {f : M → N} (hf : IsImmersion I' J ∞ f)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    {W : Set M} (hW : IsOpen W) (hWi : W ⊆ I'.interior M) : IsOpen (f '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hxW, rfl⟩
  exact immersion_image_mem_nhds (hf.isImmersionAt x) hdim (hWi hxW) (hW.mem_nhds hxW)

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem isOpen_childCap_image_of_disjoint_boundary (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) {W : Set ThreeBall} (hW : IsOpen W)
    (hWi : W ⊆ (Set.range sphereToThreeBall)ᶜ) :
    IsOpen (E.childCap c b '' W) := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := E.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ ThreeBall := E.ballSmooth
  have hInt : W ⊆ (𝓡∂ 3).interior ThreeBall := by
    intro x hx
    simp only [ModelWithCorners.interior, Set.mem_ofPred_eq]
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    exact hWi hx (by rw [← E.ball_boundary]; exact hb)
  have hcap : IsOpen ((E.trace.capping.cap b.1) '' W) :=
    DifferentialGeometry.Topology.Manifold.isOpen_image_of_isImmersion
      (E.cap_smooth b.1).isImmersion rfl hW hInt
  have hpres : IsOpen (E.trace.presentation '' ((E.trace.capping.cap b.1) '' W)) :=
    E.trace.presentation.isOpenMap _ hcap
  have hEq : (Sum.inl '' (Subtype.val '' (E.childCap c b '' W)) :
        Set (Q.Carrier ⊕ D.Carrier)) =
      E.trace.presentation '' ((E.trace.capping.cap b.1) '' W) := by
    rw [Set.image_image]
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨z, ⟨x, hxW, rfl⟩, hzy⟩
      exact ⟨E.trace.capping.cap b.1 x, ⟨x, hxW, rfl⟩, (E.childCapFun_eq c b x).trans hzy⟩
    · rintro y ⟨z, ⟨x, hxW, rfl⟩, hzy⟩
      exact ⟨E.childCap c b x, ⟨x, hxW, rfl⟩, (E.childCapFun_eq c b x).symm.trans hzy⟩
  have hQ : IsOpen ((Subtype.val '' (E.childCap c b '' W)) : Set Q.Carrier) := by
    have hsum : IsOpen (Sum.inl '' (Subtype.val '' (E.childCap c b '' W)) :
        Set (Q.Carrier ⊕ D.Carrier)) := hEq ▸ hpres
    have h1 : IsOpen (Sum.inl ⁻¹' (Sum.inl '' (Subtype.val '' (E.childCap c b '' W)) :
        Set (Q.Carrier ⊕ D.Carrier))) := (isOpen_sum_iff.mp hsum).1
    rwa [Set.preimage_image_eq _ Sum.inl_injective] at h1
  exact isOpen_induced_iff.mpr ⟨_, hQ, Set.preimage_image_eq _ Subtype.val_injective⟩

noncomputable def childCapSeam (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    C(Sphere 2, E.ChildCore c) where
  toFun y := ⟨E.trace.tubes.coreBoundarySphere b.1 (E.trace.capping.attaching b.1 y), b.2 _⟩
  continuous_toFun :=
    Continuous.subtype_mk ((E.trace.tubes.coreBoundarySphere b.1).continuous.comp
      (E.trace.capping.attaching b.1).continuous) _

theorem childCap_comp_sphereToThreeBall (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) :
    (E.childCap c b).comp sphereToThreeBall =
      (E.childCoreInclusion c).comp (E.childCapSeam c b) := by
  ext y
  exact congrArg Subtype.val (E.childCap_boundary_eq c b y)

def childCoreCapCoverProducer : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace (P.component (E.childParent c)).Carrier → Nonempty (E.ChildCarrierCoreCapCover c)

theorem simplyConnectedSpace_childCarrier_of_cover_univ_V (c : ConnectedComponents Q.Carrier)
    (d : E.ChildCarrierCoreCapCover c) (hV : d.V = univ) :
    SimplyConnectedSpace (E.ChildCarrier c) :=
  (Homeomorph.Set.univ (E.ChildCarrier c)).toHomotopyEquiv.simplyConnectedSpace_iff.mp
    (hV ▸ d.simplyConnected_V)

theorem range_childCoreInclusion_eq_univ_of_isEmpty_childCapBoundary
    (c : ConnectedComponents Q.Carrier) [IsEmpty (E.ChildCapBoundary c)] :
    Set.range (E.childCoreInclusion c) = univ := by
  have h := E.range_childCoreInclusion_union_range_childCap c
  rw [Set.iUnion_eq_empty.mpr fun b => (IsEmpty.false b).elim, Set.union_empty] at h
  exact h

noncomputable def childCoreHomeomorphOfIsEmptyChildCapBoundary
    (c : ConnectedComponents Q.Carrier) [IsEmpty (E.ChildCapBoundary c)] :
    E.ChildCore c ≃ₜ E.ChildCarrier c :=
  ((E.childCoreInclusion_isEmbedding c).toHomeomorph.trans
      (Homeomorph.setCongr (E.range_childCoreInclusion_eq_univ_of_isEmpty_childCapBoundary c))).trans
    (Homeomorph.Set.univ (E.ChildCarrier c))

theorem nonempty_childCarrierCoreCapCover_of_isEmpty_childCapBoundary
    (c : ConnectedComponents Q.Carrier) [IsEmpty (E.ChildCapBoundary c)]
    (hsc : SimplyConnectedSpace (E.ChildCarrier c)) :
    Nonempty (E.ChildCarrierCoreCapCover c) := by
  let Φ := E.childCoreHomeomorphOfIsEmptyChildCapBoundary c
  have hΦ : ∀ x : E.ChildCore c, Φ x = E.childCoreInclusion c x := fun _ => rfl
  obtain ⟨y₀, hy₀⟩ := ConnectedComponents.surjective_coe (E.childCoreComponent c)
  let ρ : C(↥(univ : Set (E.ChildCarrier c)), E.ChildCore c) :=
    ⟨fun y => Φ.symm (y : E.ChildCarrier c), Φ.symm.continuous.comp continuous_subtype_val⟩
  have hρ : ∀ x : E.ChildCore c, ρ ⟨E.childCoreInclusion c x, mem_univ _⟩ = x := by
    intro x
    change Φ.symm (E.childCoreInclusion c x) = x
    rw [← hΦ x, Φ.symm_apply_apply]
  have hVsc : SimplyConnectedSpace ↥(univ : Set (E.ChildCarrier c)) :=
    (Homeomorph.Set.univ (E.ChildCarrier c)).toHomotopyEquiv.simplyConnectedSpace_iff.mpr hsc
  have hpc : PathConnectedSpace ↥(univ ∩ univ : Set (E.ChildCarrier c)) := by
    rw [Set.inter_self]
    exact (Homeomorph.Set.univ (E.ChildCarrier c)).symm.surjective.pathConnectedSpace
      (Homeomorph.Set.univ (E.ChildCarrier c)).symm.continuous
  have hcomp : (childCoreInclusionRestrict E c fun _ _ => mem_univ _).comp ρ =
      ContinuousMap.id ↥(univ : Set (E.ChildCarrier c)) := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    change E.childCoreInclusion c (ρ y) = (y : E.ChildCarrier c)
    rw [← hΦ (ρ y)]
    change Φ (Φ.symm (y : E.ChildCarrier c)) = (y : E.ChildCarrier c)
    exact Φ.apply_symm_apply _
  exact ⟨univ, univ, Φ ⟨y₀, hy₀⟩, isOpen_univ, isOpen_univ, Set.union_self univ, mem_univ _,
    mem_univ _, fun _ _ => mem_univ _, fun _ _ => mem_univ _, hVsc, hpc, ρ, (by
      apply ContinuousMap.ext
      intro x
      exact hρ x), hcomp ▸ ContinuousMap.Homotopic.refl _⟩

end SmoothCutCapTransition

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCarrierCoreCapCoverFrontier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCarrierSeamCollarReduction.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

noncomputable def childSeamSphere (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    C(Sphere 2, E.ChildCarrier c) :=
  (E.childCoreInclusion c).comp (E.childCapSeam c b)

def seamSphereSmoothlyEmbedded (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    Prop :=
  letI : ChartedSpace ThreeSpace (E.ChildCarrier c) := (Q.component c).charts
  letI : IsManifold ThreeModel ∞ (E.ChildCarrier c) := (Q.component c).smooth
  IsSmoothEmbedding (𝓡 2) ThreeModel ∞ fun y : Sphere 2 => E.childSeamSphere c b y

private theorem contMDiff_sphereToThreeBall :
    letI : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := E.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ ThreeBall := E.ballSmooth
    ContMDiff (𝓡 2) (𝓡∂ 3) ∞ sphereToThreeBall := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := E.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ ThreeBall := E.ballSmooth
  refine (ContMDiff.iff_comp_isImmersion E.ball_induced.isImmersion).mpr ?_
  exact ⟨sphereToThreeBall.continuous,
    (isSmoothEmbedding_coe_sphere (E := ThreeSpace) (n := 2)).contMDiff⟩

private theorem injective_mfderiv_sphereToThreeBall (x : Sphere 2) :
    letI : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := E.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ ThreeBall := E.ballSmooth
    Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) sphereToThreeBall x) := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := E.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ ThreeBall := E.ballSmooth
  have hinj := ((isSmoothEmbedding_coe_sphere (E := ThreeSpace) (n := 2)).isImmersion.isImmersionAt
    x).mfderiv_injective (by simp)
  have heq : (Subtype.val : Sphere 2 → ThreeSpace) =
      (Subtype.val : ThreeBall → ThreeSpace) ∘ sphereToThreeBall := rfl
  rw [heq, mfderiv_comp x (E.ball_induced.contMDiff.mdifferentiableAt (by simp))
    (E.contMDiff_sphereToThreeBall.mdifferentiableAt (by simp))] at hinj
  exact Function.Injective.of_comp hinj

private theorem capBoundary_isSmoothEmbedding (b : E.trace.tubes.Boundary) :
    IsSmoothEmbedding (𝓡 2) ThreeModel ∞ (E.trace.capping.cap b ∘ sphereToThreeBall) := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) ThreeBall := E.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ ThreeBall := E.ballSmooth
  have hsm : ContMDiff (𝓡 2) ThreeModel ∞ (E.trace.capping.cap b ∘ sphereToThreeBall) :=
    (E.cap_smooth b).contMDiff.comp E.contMDiff_sphereToThreeBall
  refine ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv
    (by simp) hsm ?_, ?_⟩
  · intro x
    rw [mfderiv_comp x ((E.cap_smooth b).contMDiff.mdifferentiableAt (by simp))
      (E.contMDiff_sphereToThreeBall.mdifferentiableAt (by simp))]
    exact ((E.cap_smooth b).isImmersion.isImmersionAt _).mfderiv_injective (by simp) |>.comp
      (E.injective_mfderiv_sphereToThreeBall x)
  · apply (E.cap_smooth b).isEmbedding.comp
    apply _root_.Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    exact _root_.Topology.IsEmbedding.subtypeVal

theorem childSeamSphere_isSmoothEmbedding (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) : E.seamSphereSmoothlyEmbedded c b := by
  let thisChart : ChartedSpace ThreeSpace (E.ChildCarrier c) := (Q.component c).charts
  let thisSmooth : IsManifold ThreeModel ∞ (E.ChildCarrier c) := (Q.component c).smooth
  let inclusion : E.ChildCarrier c → Q.Carrier ⊕ D.Carrier := fun q => Sum.inl q.1
  have heq : inclusion ∘ E.childSeamSphere c b =
      E.presentation ∘ (E.trace.capping.cap b.1 ∘ sphereToThreeBall) := by
    funext y
    change Sum.inl (E.childSeamSphere c b y).1 =
      E.presentation (E.trace.capping.cap b.1 (sphereToThreeBall y))
    rw [E.presentation_eq]
    exact (congrArg (fun q : E.ChildCarrier c => (Sum.inl q.1 : Q.Carrier ⊕ D.Carrier))
      (E.childCap_boundary_eq c b y).symm).trans (E.childCapFun_eq c b _).symm
  have hcomp : IsSmoothEmbedding (𝓡 2) ThreeModel ∞
      (inclusion ∘ E.childSeamSphere c b) := by
    rw [heq]
    exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp
      (𝓡 2) ThreeModel _ (E.capBoundary_isSmoothEmbedding b.1) E.presentation
  have hsm : ContMDiff (𝓡 2) ThreeModel ∞ (E.childSeamSphere c b) := by
    apply (ContMDiff.subtypeVal_comp_iff (Q.componentOpen c) _).mp
    exact contMDiff_of_contMDiff_inl hcomp.contMDiff
  have hi : ContMDiff ThreeModel ThreeModel ∞ inclusion :=
    ContMDiff.inl.comp (contMDiff_subtype_val (U := Q.componentOpen c))
  exact hcomp.of_comp (by simp) hsm hi

theorem nonempty_smoothTwoSidedCollar_of_seamSphereSmoothlyEmbedded
    (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c)
    (h : E.seamSphereSmoothlyEmbedded c b) :
    letI : ChartedSpace ThreeSpace (E.ChildCarrier c) := (Q.component c).charts
    letI : IsManifold ThreeModel ∞ (E.ChildCarrier c) := (Q.component c).smooth
    Nonempty (DifferentialGeometry.Topology.SmoothTwoSidedCollar
      (𝓡 2) ThreeModel fun y : Sphere 2 => E.childSeamSphere c b y) := by
  let thisChart : ChartedSpace ThreeSpace (E.ChildCarrier c) := (Q.component c).charts
  let thisSmooth : IsManifold ThreeModel ∞ (E.ChildCarrier c) := (Q.component c).smooth
  exact DifferentialGeometry.Topology.exists_smoothTwoSidedCollar_of_smoothSphereEmbedding
    (fun y : Sphere 2 => E.childSeamSphere c b y) h

theorem nonempty_twoSidedCollar_of_seamSphereSmoothlyEmbedded
    (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c)
    (h : E.seamSphereSmoothlyEmbedded c b) :
    letI : ChartedSpace ThreeSpace (E.ChildCarrier c) := (Q.component c).charts
    letI : IsManifold ThreeModel ∞ (E.ChildCarrier c) := (Q.component c).smooth
    Nonempty (DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
      fun y : Sphere 2 => E.childSeamSphere c b y) := by
  let thisChart : ChartedSpace ThreeSpace (E.ChildCarrier c) := (Q.component c).charts
  let thisSmooth : IsManifold ThreeModel ∞ (E.ChildCarrier c) := (Q.component c).smooth
  obtain ⟨h⟩ := E.nonempty_smoothTwoSidedCollar_of_seamSphereSmoothlyEmbedded c b h
  exact ⟨DifferentialGeometry.Topology.SmoothTwoSidedCollar.toTwoSidedCollar h⟩

theorem nonempty_smoothTwoSidedCollar_childSeamSphere
    (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    letI : ChartedSpace ThreeSpace (E.ChildCarrier c) := (Q.component c).charts
    letI : IsManifold ThreeModel ∞ (E.ChildCarrier c) := (Q.component c).smooth
    Nonempty (DifferentialGeometry.Topology.SmoothTwoSidedCollar
      (𝓡 2) ThreeModel fun y : Sphere 2 => E.childSeamSphere c b y) :=
  E.nonempty_smoothTwoSidedCollar_of_seamSphereSmoothlyEmbedded c b
    (E.childSeamSphere_isSmoothEmbedding c b)

theorem nonempty_twoSidedCollar_childSeamSphere
    (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    Nonempty (DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
      fun y : Sphere 2 => E.childSeamSphere c b y) :=
  E.nonempty_twoSidedCollar_of_seamSphereSmoothlyEmbedded c b
    (E.childSeamSphere_isSmoothEmbedding c b)

theorem seamSphereSmoothlyEmbedded_of_isEmpty_childCapBoundary
    (c : ConnectedComponents Q.Carrier) [IsEmpty (E.ChildCapBoundary c)] :
    ∀ b : E.ChildCapBoundary c, E.seamSphereSmoothlyEmbedded c b :=
  fun b => (IsEmpty.false b).elim

theorem simplyConnectedSpace_childCarrier_of_univ_V_producer
    (h : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
        ∃ d : E.ChildCarrierCoreCapCover c, d.V = univ)
    (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    SimplyConnectedSpace (E.ChildCarrier c) := by
  obtain ⟨d, hd⟩ := h c inferInstance
  exact E.simplyConnectedSpace_childCarrier_of_cover_univ_V c d hd

def childCoreCapCoverAssembly : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
      (∀ b : E.ChildCapBoundary c,
        Nonempty (DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
          fun y : Sphere 2 => E.childSeamSphere c b y)) →
        Nonempty (E.ChildCarrierCoreCapCover c)

theorem childCoreCapCoverProducer_of_seamCollarFrontier
    (hfrontier : ∀ (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c),
      E.seamSphereSmoothlyEmbedded c b)
    (hassembly : E.childCoreCapCoverAssembly) :
    E.childCoreCapCoverProducer := by
  intro c hpar
  exact hassembly c hpar fun b =>
    E.nonempty_twoSidedCollar_of_seamSphereSmoothlyEmbedded c b (hfrontier c b)


theorem childCoreCapCoverProducer_of_childCoreCapCoverAssembly
    (hassembly : E.childCoreCapCoverAssembly) : E.childCoreCapCoverProducer := by
  intro c hpar
  exact hassembly c hpar (E.nonempty_twoSidedCollar_childSeamSphere c)

end SmoothCutCapTransition

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Topology

theorem nonempty_smoothTwoSidedCollar_roundSphere :
    Nonempty (SmoothTwoSidedCollar (𝓡 2) (𝓡 3)
      (Subtype.val : SphereTwo → EuclideanSpace ℝ (Fin 3))) :=
  exists_smoothTwoSidedCollar_of_smoothSphereEmbedding
    (Subtype.val : SphereTwo → EuclideanSpace ℝ (Fin 3))
    (isSmoothEmbedding_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCarrierSeamCollarReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCarrierCollaredStarCover.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Topology
open scoped Manifold ContDiff ContinuousMap

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem disjoint_range_childCap {c : ConnectedComponents Q.Carrier}
    {b₁ b₂ : E.ChildCapBoundary c} (hne : b₁ ≠ b₂) :
    Disjoint (Set.range (E.childCap c b₁)) (Set.range (E.childCap c b₂)) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
  obtain ⟨z₁, rfl⟩ := hx₁
  obtain ⟨z₂, hz⟩ := hx₂
  have hne' : b₁.1 ≠ b₂.1 := fun h => hne (Subtype.ext h)
  have hpres : E.trace.presentation (E.trace.capping.cap b₂.1 z₂) =
      E.trace.presentation (E.trace.capping.cap b₁.1 z₁) := by
    rw [E.childCapFun_eq c b₁ z₁, E.childCapFun_eq c b₂ z₂]
    exact congrArg Sum.inl (congrArg Subtype.val hz)
  have hcap : E.trace.capping.cap b₂.1 z₂ = E.trace.capping.cap b₁.1 z₁ :=
    E.trace.presentation.injective hpres
  exact Set.disjoint_left.mp (E.trace.capping.cap_disjoint hne')
    (Set.mem_range_self z₁) ⟨z₂, hcap⟩

theorem isClosed_range_childCap (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) : IsClosed (Set.range (E.childCap c b)) :=
  (isCompact_range (E.childCap c b).continuous).isClosed

private theorem eq_empty_or_eq_empty_of_isPreconnected_of_isClosed_disjoint
    {α : Type*} [TopologicalSpace α] {s t t' : Set α} (hs : IsPreconnected s)
    (ht : IsClosed t) (ht' : IsClosed t') (hsub : s ⊆ t ∪ t')
    (hdisj : Disjoint t t') : s ∩ t = ∅ ∨ s ∩ t' = ∅ := by
  rcases Set.eq_empty_or_nonempty (s ∩ t) with h1 | h1
  · exact Or.inl h1
  rcases Set.eq_empty_or_nonempty (s ∩ t') with h2 | h2
  · exact Or.inr h2
  exact absurd ((isPreconnected_closed_iff.mp hs) t t' ht ht' hsub h1 h2) (by
    rintro ⟨z, _, hzt, hzt'⟩
    exact Set.disjoint_left.mp hdisj hzt hzt')

theorem not_simplyConnectedSpace_of_capRange_subset_of_two_caps
    (c : ConnectedComponents Q.Carrier) {b₁ b₂ : E.ChildCapBoundary c} (hne : b₁ ≠ b₂)
    {W : Set (E.ChildCarrier c)}
    (h₁ : Set.range (E.childCap c b₁) ⊆ W) (h₂ : Set.range (E.childCap c b₂) ⊆ W)
    (hW : W ⊆ ⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) :
    ¬ SimplyConnectedSpace ↥W := by
  classical
  intro hsc
  have hpre : IsPreconnected (univ : Set ↥W) :=
    (pathConnectedSpace_iff_univ.mp (inferInstance : PathConnectedSpace ↥W)).isConnected.isPreconnected
  set t : Set ↥W := {x | (x : E.ChildCarrier c) ∈ Set.range (E.childCap c b₁)} with ht_def
  set t' : Set ↥W := ⋃ b : E.ChildCapBoundary c,
    {x | b ≠ b₁ ∧ (x : E.ChildCarrier c) ∈ Set.range (E.childCap c b)} with ht'_def
  have ht : IsClosed t := (E.isClosed_range_childCap c b₁).preimage continuous_subtype_val
  have ht' : IsClosed t' := by
    rw [ht'_def]
    refine isClosed_iUnion_of_finite fun b => ?_
    by_cases hb : b = b₁
    · have hset : {x : ↥W | b ≠ b₁ ∧ (x : E.ChildCarrier c) ∈ Set.range (E.childCap c b)} =
          ∅ := by
        ext x
        simp [hb]
      rw [hset]
      exact isClosed_empty
    · have hset : {x : ↥W | b ≠ b₁ ∧ (x : E.ChildCarrier c) ∈ Set.range (E.childCap c b)} =
          {x : ↥W | (x : E.ChildCarrier c) ∈ Set.range (E.childCap c b)} := by
        ext x
        simp [hb]
      rw [hset]
      exact ((E.isClosed_range_childCap c b).preimage continuous_subtype_val)
  have hsub : (univ : Set ↥W) ⊆ t ∪ t' := by
    intro x _
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hW x.2)
    by_cases hbb : b = b₁
    · refine Or.inl ?_
      rw [ht_def]
      simpa [hbb] using hb
    · refine Or.inr ?_
      rw [ht'_def]
      exact Set.mem_iUnion.mpr ⟨b, hbb, hb⟩
  have hdisj : Disjoint t t' := by
    refine Set.disjoint_left.mpr fun x hxt hxt' => ?_
    rw [ht'_def] at hxt'
    obtain ⟨b, hbne, hb⟩ := Set.mem_iUnion.mp hxt'
    have hx₁ : (x : E.ChildCarrier c) ∈ Set.range (E.childCap c b₁) := by
      rw [ht_def] at hxt
      exact hxt
    exact Set.disjoint_left.mp
      (E.disjoint_range_childCap (b₁ := b) (b₂ := b₁) hbne) hb hx₁
  rcases eq_empty_or_eq_empty_of_isPreconnected_of_isClosed_disjoint hpre ht ht' hsub hdisj
    with h | h
  · have ht0 : t = ∅ := by simpa using h
    have hmem : (⟨E.childCap c b₁ ⟨(0 : ThreeSpace), by simp⟩,
        h₁ (Set.mem_range_self _)⟩ : ↥W) ∈ t := by
      rw [ht_def]
      exact Set.mem_range_self _
    rw [ht0] at hmem
    exact hmem
  · have ht'0 : t' = ∅ := by simpa using h
    have hmem : (⟨E.childCap c b₂ ⟨(0 : ThreeSpace), by simp⟩,
        h₂ (Set.mem_range_self _)⟩ : ↥W) ∈ t' := by
      rw [ht'_def]
      exact Set.mem_iUnion.mpr ⟨b₂, Ne.symm hne, Set.mem_range_self _⟩
    rw [ht'0] at hmem
    exact hmem

theorem not_simplyConnectedSpace_iUnion_range_childCap_of_two_caps
    (c : ConnectedComponents Q.Carrier) {b₁ b₂ : E.ChildCapBoundary c} (hne : b₁ ≠ b₂) :
    ¬ SimplyConnectedSpace ↥(⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) :=
  E.not_simplyConnectedSpace_of_capRange_subset_of_two_caps c hne
    (Set.subset_iUnion (fun b => Set.range (E.childCap c b)) b₁)
    (Set.subset_iUnion (fun b => Set.range (E.childCap c b)) b₂) (Subset.refl _)

structure ChildCarrierCollaredStarCover (c : ConnectedComponents Q.Carrier) : Type u where
  U : Set (E.ChildCarrier c)
  V : E.ChildCapBoundary c → Set (E.ChildCarrier c)
  isOpen_U : IsOpen U
  isOpen_V : ∀ b, IsOpen (V b)
  cover : U ∪ (⋃ b, V b) = univ
  disjoint_V : Pairwise fun b b' => Disjoint (V b) (V b')
  core_subset_U : Set.range (E.childCoreInclusion c) ⊆ U
  cap_subset_V : ∀ b, Set.range (E.childCap c b) ⊆ V b
  retraction : C(↥U, E.ChildCore c)
  retraction_comp_inclusion :
    retraction.comp (E.childCoreInclusionRestrict c core_subset_U) =
      ContinuousMap.id (E.ChildCore c)
  inclusion_comp_retraction_homotopic :
    ((E.childCoreInclusionRestrict c core_subset_U).comp retraction).Homotopic
      (ContinuousMap.id ↥U)
  ball_homotopy_V : ∀ b, Nonempty (↥(V b) ≃ₕ ThreeBall)
  sphere_homotopy_inter : ∀ b, Nonempty (↥(U ∩ V b) ≃ₕ Sphere 2)

namespace ChildCarrierCollaredStarCover

variable {E : SmoothCutCapTransition P Q D N} {c : ConnectedComponents Q.Carrier}
  (d : E.ChildCarrierCollaredStarCover c)

theorem simplyConnectedSpace_U (hcore : SimplyConnectedSpace (E.ChildCore c)) :
    SimplyConnectedSpace ↥d.U :=
  (homotopyEquivOfRetraction (E.childCoreInclusionRestrict c d.core_subset_U) d.retraction
    d.retraction_comp_inclusion d.inclusion_comp_retraction_homotopic).simplyConnectedSpace_iff.mp
    hcore

theorem simplyConnectedSpace_V (b : E.ChildCapBoundary c) : SimplyConnectedSpace ↥(d.V b) :=
  (Classical.choice (d.ball_homotopy_V b)).simplyConnectedSpace

theorem simplyConnectedSpace_inter (b : E.ChildCapBoundary c) :
    SimplyConnectedSpace ↥(d.U ∩ d.V b) :=
  @ContinuousMap.HomotopyEquiv.simplyConnectedSpace _ ↥(Sphere 2) _ _
    DifferentialGeometry.Topology.sphereTwoSimplyConnectedSpace
    (Classical.choice (d.sphere_homotopy_inter b))

theorem pathConnectedSpace_inter (b : E.ChildCapBoundary c) : PathConnectedSpace ↥(d.U ∩ d.V b) :=
  ((simply_connected_iff_paths_homotopic (Y := ↥(d.U ∩ d.V b))).mp
    (d.simplyConnectedSpace_inter b)).1

end ChildCarrierCollaredStarCover

theorem simplyConnectedSpace_childCarrier_of_collaredStarCover (c : ConnectedComponents Q.Carrier)
    (hcore : SimplyConnectedSpace (E.ChildCore c)) (d : E.ChildCarrierCollaredStarCover c) :
    SimplyConnectedSpace (E.ChildCarrier c) :=
  @child_simplyConnected_of_starCover P Q D N E c d.U d.V d.isOpen_U d.isOpen_V d.cover
    d.disjoint_V (d.simplyConnectedSpace_U hcore) (fun b => d.simplyConnectedSpace_V b)
    (fun b => d.simplyConnectedSpace_inter b)

def childCollaredStarCoverProducer : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
      Nonempty (E.ChildCarrierCollaredStarCover c)

def ChildCoreSimplyConnected : Prop :=
  ∀ c : ConnectedComponents Q.Carrier, SimplyConnectedSpace (E.ChildCore c)

def ComponentwisePuncturedCoreSimplyConnected : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c))

def childCoreSimplyConnectedOfParent : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
      SimplyConnectedSpace (E.ChildCore c)

def ComponentwisePuncturedCoreOfParent : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
      SimplyConnectedSpace ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c))

theorem simplyConnectedSpace_puncturedCoreComponent_iff_childCore
    (c : ConnectedComponents Q.Carrier) :
    SimplyConnectedSpace ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) ↔
      SimplyConnectedSpace (E.ChildCore c) :=
  E.trace.tubes.simplyConnectedSpace_puncturedCoreComponent_iff_coreComponent
    (fun a => E.tube_smooth a) (E.childCoreComponent c)

theorem componentwisePuncturedCore_iff_childCoreSimplyConnected :
    E.ComponentwisePuncturedCoreSimplyConnected ↔ E.ChildCoreSimplyConnected :=
  ⟨fun h c => (E.simplyConnectedSpace_puncturedCoreComponent_iff_childCore c).mp (h c),
    fun h c => (E.simplyConnectedSpace_puncturedCoreComponent_iff_childCore c).mpr (h c)⟩

theorem componentwisePuncturedCoreOfParent_iff_childCoreSimplyConnectedOfParent :
    E.ComponentwisePuncturedCoreOfParent ↔ E.childCoreSimplyConnectedOfParent :=
  ⟨fun h c hpar => (E.simplyConnectedSpace_puncturedCoreComponent_iff_childCore c).mp (h c hpar),
    fun h c hpar => (E.simplyConnectedSpace_puncturedCoreComponent_iff_childCore c).mpr (h c hpar)⟩

theorem childCoreSimplyConnectedOfParent_of_childCoreSimplyConnected
    (h : E.ChildCoreSimplyConnected) : E.childCoreSimplyConnectedOfParent :=
  fun c _ => h c

theorem child_simplyConnected_of_producers (hcover : E.childCollaredStarCoverProducer)
    (hcore : E.childCoreSimplyConnectedOfParent) (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    SimplyConnectedSpace (Q.component c).Carrier :=
  E.simplyConnectedSpace_childCarrier_of_collaredStarCover c (hcore c inferInstance)
    (hcover c inferInstance).some

theorem child_simplyConnected_of_puncturedCoreProducer
    (hcover : E.childCollaredStarCoverProducer)
    (hpc : E.ComponentwisePuncturedCoreOfParent) (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    SimplyConnectedSpace (Q.component c).Carrier :=
  E.child_simplyConnected_of_producers hcover
    ((E.componentwisePuncturedCoreOfParent_iff_childCoreSimplyConnectedOfParent).mp hpc) c

theorem childCoreSimplyConnectedOfParent_of_childCarrierSimplyConnected
    (hhe : ∀ c : ConnectedComponents Q.Carrier, Nonempty (E.ChildCore c ≃ₕ E.ChildCarrier c))
    (hcar : ∀ c : ConnectedComponents Q.Carrier,
      SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
        SimplyConnectedSpace (E.ChildCarrier c)) :
    E.childCoreSimplyConnectedOfParent :=
  fun c h => @ContinuousMap.HomotopyEquiv.simplyConnectedSpace _ (E.ChildCarrier c) _ _
    (hcar c h) (hhe c).some

theorem nonempty_childCarrierCollaredStarCover_of_isEmpty_childCapBoundary
    (c : ConnectedComponents Q.Carrier) [IsEmpty (E.ChildCapBoundary c)] :
    Nonempty (E.ChildCarrierCollaredStarCover c) := by
  classical
  let Φ := E.childCoreHomeomorphOfIsEmptyChildCapBoundary c
  have hΦ : ∀ x : E.ChildCore c, Φ x = E.childCoreInclusion c x := fun _ => rfl
  let ρ : C(↥(univ : Set (E.ChildCarrier c)), E.ChildCore c) :=
    ⟨fun y => Φ.symm (y : E.ChildCarrier c), Φ.symm.continuous.comp continuous_subtype_val⟩
  have hρ : ∀ x : E.ChildCore c, ρ ⟨E.childCoreInclusion c x, mem_univ _⟩ = x := by
    intro x
    change Φ.symm (E.childCoreInclusion c x) = x
    rw [← hΦ x, Φ.symm_apply_apply]
  have hri : ρ.comp (E.childCoreInclusionRestrict c fun _ _ => mem_univ _) =
      ContinuousMap.id (E.ChildCore c) := by
    apply ContinuousMap.ext
    intro x
    exact hρ x
  have hir : (E.childCoreInclusionRestrict c fun _ _ => mem_univ _).comp ρ =
      ContinuousMap.id ↥(univ : Set (E.ChildCarrier c)) := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    change E.childCoreInclusion c (ρ y) = (y : E.ChildCarrier c)
    rw [← hΦ (ρ y)]
    change Φ (Φ.symm (y : E.ChildCarrier c)) = (y : E.ChildCarrier c)
    exact Φ.apply_symm_apply _
  exact ⟨{ U := univ
           V := fun b => (IsEmpty.false b).elim
           isOpen_U := isOpen_univ
           isOpen_V := fun b => (IsEmpty.false b).elim
           cover := by
             rw [Set.iUnion_eq_empty.mpr fun b => (IsEmpty.false b).elim, Set.union_empty]
           disjoint_V := fun b => (IsEmpty.false b).elim
           core_subset_U := fun _ _ => mem_univ _
           cap_subset_V := fun b => (IsEmpty.false b).elim
           retraction := ρ
           retraction_comp_inclusion := hri
           inclusion_comp_retraction_homotopic := hir ▸ ContinuousMap.Homotopic.refl _
           ball_homotopy_V := fun b => (IsEmpty.false b).elim
           sphere_homotopy_inter := fun b => (IsEmpty.false b).elim }⟩

end SmoothCutCapTransition

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCarrierCollaredStarCover.lean ======
