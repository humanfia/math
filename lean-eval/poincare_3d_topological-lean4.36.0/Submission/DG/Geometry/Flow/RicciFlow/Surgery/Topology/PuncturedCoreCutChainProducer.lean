-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/VanKampen/TwoCoverChain.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PuncturedCoreTwoCover.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildParentReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonFrontierReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseDegreeReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonCanonicalSupport.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonInputReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PuncturedCoreTubeHalves.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PuncturedCoreCutChainProducer.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`; compile-time axiom-audit `run_cmd` block(s) replaced by a comment.
import Submission.DG.Topology.VanKampen.SimplyConnectedUnion
import Mathlib.Topology.Connected.Clopen
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCarrierCollaredStarCover
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.MiddleSphereSliceSmoothEmbedding
import Mathlib.Topology.Homotopy.Equiv
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildParent
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.StandardNeckCutCapInstance
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Analysis.Estimates.UniformScaling
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CollapseDegreeFrontierReduction
import Submission.DG.Geometry.Metric.Restriction
import Submission.DG.Geometry.Measure.Area.ManifoldEuclidean
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CollapseDegreeInputs
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildSimplicityFrontierReduction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCoreRetraction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/VanKampen/TwoCoverChain.lean ======
section


set_option autoImplicit false

noncomputable section

open Set

universe u

namespace DifferentialGeometry.Topology.VanKampen

private noncomputable def subtypePreimageHomeomorph {X : Type u} [TopologicalSpace X]
    {A B : Set X} : {x : ↥A // x.1 ∈ B} ≃ₜ ↥(A ∩ B) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk (fun x : ↥(A ∩ B) => x.2.1)).subtype_mk _

private theorem pathConnectedSpace_of_homeomorph {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) : PathConnectedSpace A ↔ PathConnectedSpace B := by
  constructor
  · intro h
    have h3 := (pathConnectedSpace_iff_univ.mp h).image e.continuous
    rw [Set.image_univ, e.surjective.range_eq] at h3
    exact pathConnectedSpace_iff_univ.mpr h3
  · intro h
    have h3 := (pathConnectedSpace_iff_univ.mp h).image e.symm.continuous
    rw [Set.image_univ, e.symm.surjective.range_eq] at h3
    exact pathConnectedSpace_iff_univ.mpr h3

private theorem simplyConnectedSpace_subtype_preimage_iff {X : Type u} [TopologicalSpace X]
    {A B : Set X} :
    SimplyConnectedSpace {x : ↥A // x.1 ∈ B} ↔ SimplyConnectedSpace ↥(A ∩ B) :=
  (subtypePreimageHomeomorph (A := A) (B := B)).toHomotopyEquiv.simplyConnectedSpace_iff

private theorem pathConnectedSpace_subtype_preimage_iff {X : Type u} [TopologicalSpace X]
    {A B : Set X} :
    PathConnectedSpace {x : ↥A // x.1 ∈ B} ↔ PathConnectedSpace ↥(A ∩ B) :=
  pathConnectedSpace_of_homeomorph (subtypePreimageHomeomorph (A := A) (B := B))

theorem simplyConnectedSpace_inter_coverMembers_of_open_twoCover
    {X : Type u} [TopologicalSpace X] (W L R : Set X)
    (hL : IsOpen L) (hR : IsOpen R) (hcov : W ⊆ L ∪ R)
    [SimplyConnectedSpace ↥W] [SimplyConnectedSpace ↥(W ∩ (L ∩ R))]
    [PathConnectedSpace ↥(W ∩ L)] [PathConnectedSpace ↥(W ∩ R)] :
    SimplyConnectedSpace ↥(W ∩ L) ∧ SimplyConnectedSpace ↥(W ∩ R) := by
  let U : Set ↥W := {x | (x : X) ∈ L}
  let V : Set ↥W := {x | (x : X) ∈ R}
  have hU : IsOpen U := hL.preimage continuous_subtype_val
  have hV : IsOpen V := hR.preimage continuous_subtype_val
  have hcover : U ∪ V = univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    rcases hcov x.2 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hnonempty : Nonempty ↥(W ∩ (L ∩ R)) := inferInstance
  let y : ↥(W ∩ (L ∩ R)) := Classical.choice hnonempty
  let x₀ : ↥W := ⟨y.1, y.2.1⟩
  have hx₀U : x₀ ∈ U := y.2.2.1
  have hx₀V : x₀ ∈ V := y.2.2.2
  have hpcU : PathConnectedSpace ↥U :=
    (pathConnectedSpace_subtype_preimage_iff (A := W) (B := L)).mpr inferInstance
  have hpcV : PathConnectedSpace ↥V :=
    (pathConnectedSpace_subtype_preimage_iff (A := W) (B := R)).mpr inferInstance
  have hUV : U ∩ V = {x : ↥W | (x : X) ∈ L ∩ R} := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  have hscUV : SimplyConnectedSpace ↥(U ∩ V) := by
    rw [hUV]
    exact (simplyConnectedSpace_subtype_preimage_iff (A := W) (B := L ∩ R)).mpr inferInstance
  obtain ⟨hUsc, hVsc⟩ :=
    @simplyConnected_coverMembers_of_union ↥W _ U V hU hV hcover x₀ ⟨hx₀U, hx₀V⟩
      hpcU hpcV inferInstance hscUV
  exact ⟨(simplyConnectedSpace_subtype_preimage_iff (A := W) (B := L)).mp hUsc,
    (simplyConnectedSpace_subtype_preimage_iff (A := W) (B := R)).mp hVsc⟩

theorem simplyConnectedSpace_of_twoCover_chain
    {X : Type u} [TopologicalSpace X] (W L R : ℕ → Set X)
    (hL : ∀ k, IsOpen (L k)) (hR : ∀ k, IsOpen (R k))
    (hcov : ∀ k, W k ⊆ L k ∪ R k)
    (hnext : ∀ k, W (k + 1) = W k ∩ L k ∨ W (k + 1) = W k ∩ R k)
    (hstart : SimplyConnectedSpace ↥(W 0))
    (hoverlap : ∀ k, SimplyConnectedSpace ↥(W k ∩ (L k ∩ R k)))
    (hpathL : ∀ k, PathConnectedSpace ↥(W k ∩ L k))
    (hpathR : ∀ k, PathConnectedSpace ↥(W k ∩ R k)) :
    ∀ n, SimplyConnectedSpace ↥(W n) := by
  intro n
  induction n with
  | zero => exact hstart
  | succ k ih =>
      have hstep :=
        @simplyConnectedSpace_inter_coverMembers_of_open_twoCover X _ (W k) (L k) (R k)
          (hL k) (hR k) (hcov k) ih (hoverlap k) (hpathL k) (hpathR k)
      rcases hnext k with h | h
      · rw [h]
        exact hstep.1
      · rw [h]
        exact hstep.2

end DifferentialGeometry.Topology.VanKampen
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/TwoCoverChain.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PuncturedCoreTwoCover.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

namespace TubeSystem

variable {M : Type u} [TopologicalSpace M] (T : TubeSystem M)

theorem tubeTop_inter_tubeBot (a : T.Index) :
    T.tubeTop a ∩ T.tubeBot a = T.middleSphere a := by
  rw [tubeTop, tubeBot, middleSphere, ← Set.image_inter (T.embedding a).injective]
  congr 1
  ext z
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨le_of_eq h.symm, le_of_eq h⟩⟩

theorem tubeTop_union_tubeBot (a : T.Index) :
    T.tubeTop a ∪ T.tubeBot a = Set.range (T.tube a) := by
  have h : ({z : TubeDomain | 0 ≤ z.2.1} ∪ {z : TubeDomain | z.2.1 ≤ 0}) = univ := by
    ext z
    exact ⟨fun _ => trivial, fun _ => (le_total z.2.1 0).elim Or.inr Or.inl⟩
  rw [tubeTop, tubeBot, ← Set.image_union, h, Set.image_univ]

theorem positiveTube_inter_negativeTube (a : T.Index) :
    T.positiveTube a ∩ T.negativeTube a = ∅ := by
  rw [positiveTube, negativeTube, ← Set.image_inter (T.embedding a).injective]
  rw [Set.image_eq_empty]
  ext z
  constructor
  · intro h
    have h1 : (0 : ℝ) < z.2.1 := h.1
    have h2 : (z.2.1 : ℝ) < 0 := h.2
    exact absurd h2 (not_lt.mpr h1.le)
  · intro h
    exact (h : False).elim

section Alignment

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] (T : TubeSystem M)

private theorem eq_of_continuous_bool_of_preconnectedSpace {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {f : X → Bool} (hf : Continuous f) (x y : X) : f x = f y := by
  have hcl : IsClopen (f ⁻¹' ({true} : Set Bool)) := (isClopen_discrete _).preimage hf
  rcases disjoint_or_subset_of_isClopen (isPreconnected_univ (α := X)) hcl with h | h
  · have hx : f x ≠ true := fun hx => Set.disjoint_left.mp h (mem_univ x) hx
    have hy : f y ≠ true := fun hy => Set.disjoint_left.mp h (mem_univ y) hy
    rw [Bool.eq_false_of_not_eq_true hx, Bool.eq_false_of_not_eq_true hy]
  · have hx : f x = true := h (mem_univ x)
    have hy : f y = true := h (mem_univ y)
    rw [hx, hy]

omit [IsManifold ThreeModel ∞ M] in
theorem puncturedCoreComponent_eq_connectedComponent
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    [LocallyConnectedSpace ↥T.core] (c : ConnectedComponents ↥T.core) :
    ∃ u : ↥T.puncturedCore, T.puncturedCoreComponent c = connectedComponent u := by
  classical
  let φ : ↥T.puncturedCore → ConnectedComponents ↥T.core := fun u =>
    ConnectedComponents.mk (T.coreRetraction hsm u)
  have hφ : Continuous φ :=
    ConnectedComponents.continuous_coe.comp (T.coreRetraction hsm).continuous
  have hA : T.puncturedCoreComponent c = φ ⁻¹' {c} := by
    ext u
    simp only [TubeSystem.puncturedCoreComponent, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, φ, TubeSystem.coreRetraction, ContinuousMap.coe_mk]
  have hclopen : IsClopen (T.puncturedCoreComponent c) := by
    rw [hA]
    exact (isClopen_discrete {c}).preimage hφ
  have hpre : IsPreconnected (T.puncturedCoreComponent c) := by
    refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
    have hfr : Continuous fun z : ↥(T.puncturedCoreComponent c) => f (z.1 : ↥T.puncturedCore) :=
      hf.domRestrict
    have hstep : ∀ z : ↥(T.puncturedCoreComponent c),
        f (z.1 : ↥T.puncturedCore) =
          f ((T.coreComponentInclusion c (T.coreComponentRetraction hsm c z)).1 :
            ↥T.puncturedCore) := by
      intro z
      have hcont : Continuous fun t : I =>
          f (((T.coreComponentHomotopy hsm c) (t, z)).1 : ↥T.puncturedCore) :=
        hfr.comp (((T.coreComponentHomotopy hsm c).continuous_toFun).comp
          (continuous_id.prodMk continuous_const))
      have h01 := eq_of_continuous_bool_of_preconnectedSpace hcont (0 : I) 1
      have h0 : (((T.coreComponentHomotopy hsm c) ((0 : I), z)).1 : ↥T.puncturedCore) =
          (z.1 : ↥T.puncturedCore) :=
        congrArg Subtype.val ((T.coreComponentHomotopy hsm c).map_zero_left z)
      have h1 : (((T.coreComponentHomotopy hsm c) ((1 : I), z)).1 : ↥T.puncturedCore) =
          ((T.coreComponentInclusion c (T.coreComponentRetraction hsm c z)).1 :
            ↥T.puncturedCore) := by
        have hmap := (T.coreComponentHomotopy hsm c).map_one_left z
        simp only [ContinuousMap.comp_apply] at hmap
        exact congrArg Subtype.val hmap
      rwa [h0, h1] at h01
    have hR : ∀ v w : ComponentCarrier c,
        f ((T.coreComponentInclusion c v).1 : ↥T.puncturedCore) =
          f ((T.coreComponentInclusion c w).1 : ↥T.puncturedCore) := by
      have hpc : PreconnectedSpace (ComponentCarrier c) := by
        obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe c
        change PreconnectedSpace
          ↥(ConnectedComponents.mk ⁻¹'
            ({ConnectedComponents.mk x₀} : Set (ConnectedComponents ↥T.core)))
        exact (connectedComponents_preimage_singleton (x := x₀)).symm ▸
          Subtype.preconnectedSpace (isPreconnected_connectedComponent (x := x₀))
      have hcomp : Continuous fun v : ComponentCarrier c =>
          f ((T.coreComponentInclusion c v).1 : ↥T.puncturedCore) :=
        hfr.comp (T.coreComponentInclusion c).continuous
      exact fun v w =>
        @eq_of_continuous_bool_of_preconnectedSpace (ComponentCarrier c) _ hpc _ hcomp v w
    calc f x = f ((T.coreComponentInclusion c
            (T.coreComponentRetraction hsm c ⟨x, hx⟩)).1 : ↥T.puncturedCore) := hstep ⟨x, hx⟩
      _ = f ((T.coreComponentInclusion c
            (T.coreComponentRetraction hsm c ⟨y, hy⟩)).1 : ↥T.puncturedCore) := hR _ _
      _ = f y := (hstep ⟨y, hy⟩).symm
  obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe c
  have hu : (⟨(x₀ : M), T.core_subset_puncturedCore x₀.2⟩ : ↥T.puncturedCore) ∈
      T.puncturedCoreComponent c :=
    T.mem_puncturedCoreComponent_of_mem_connectedComponents hx₀
  exact ⟨_, Set.Subset.antisymm (hpre.subset_connectedComponent hu)
    (hclopen.connectedComponent_subset hu)⟩

omit [IsManifold ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCoreComponent_of_simplyConnectedSpace
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    [LocallyConnectedSpace ↥T.core] [SimplyConnectedSpace ↥T.puncturedCore]
    (c : ConnectedComponents ↥T.core) :
    SimplyConnectedSpace ↥(T.puncturedCoreComponent c) := by
  obtain ⟨u, hu⟩ := T.puncturedCoreComponent_eq_connectedComponent hsm c
  rw [hu, PreconnectedSpace.connectedComponent_eq_univ u]
  exact (Homeomorph.Set.univ ↥T.puncturedCore).toHomotopyEquiv.simplyConnectedSpace

omit [IsManifold ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCoreComponent_of_isEmpty_index
    [LocallyConnectedSpace ↥T.core] [IsEmpty T.Index] [SimplyConnectedSpace M]
    (hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ThreeModel ∞ (T.tube a))
    (c : ConnectedComponents ↥T.core) :
    SimplyConnectedSpace ↥(T.puncturedCoreComponent c) :=
  @simplyConnectedSpace_puncturedCoreComponent_of_simplyConnectedSpace M _ _ _
    T hsm inferInstance
    ((simplyConnectedSpace_puncturedCore_iff_of_isEmpty T).mpr inferInstance) c

end Alignment

section CutChain

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] (T : TubeSystem M)

structure PuncturedCoreCutChain (c : ConnectedComponents ↥T.core) where
  n : ℕ
  W : ℕ → Set ↥T.puncturedCore
  L : ℕ → Set ↥T.puncturedCore
  R : ℕ → Set ↥T.puncturedCore
  isOpen_L : ∀ k, IsOpen (L k)
  isOpen_R : ∀ k, IsOpen (R k)
  cover : ∀ k, W k ⊆ L k ∪ R k
  next : ∀ k, W (k + 1) = W k ∩ L k ∨ W (k + 1) = W k ∩ R k
  simplyConnected_overlap : ∀ k, SimplyConnectedSpace ↥(W k ∩ (L k ∩ R k))
  pathConnected_left : ∀ k, PathConnectedSpace ↥(W k ∩ L k)
  pathConnected_right : ∀ k, PathConnectedSpace ↥(W k ∩ R k)
  terminal : W n = T.puncturedCoreComponent c

omit [T2Space M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCoreComponent_of_cutChain
    {c : ConnectedComponents ↥T.core} (d : PuncturedCoreCutChain T c)
    (hbase : SimplyConnectedSpace ↥(d.W 0)) :
    SimplyConnectedSpace ↥(T.puncturedCoreComponent c) := by
  rw [← d.terminal]
  exact DifferentialGeometry.Topology.VanKampen.simplyConnectedSpace_of_twoCover_chain
    d.W d.L d.R d.isOpen_L d.isOpen_R d.cover d.next hbase
    d.simplyConnected_overlap d.pathConnected_left d.pathConnected_right d.n

end CutChain

end TubeSystem

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

def PuncturedCoreCutChainProducer : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
      ∃ d : E.trace.tubes.PuncturedCoreCutChain (E.childCoreComponent c),
        SimplyConnectedSpace ↥(d.W 0)

theorem middleSphereCuttingSeparation_of_cutChainProducer
    (h : E.PuncturedCoreCutChainProducer) : E.middleSphereCuttingSeparation :=
  fun c hparent =>
    (h c hparent).elim fun d hbase =>
      E.trace.tubes.simplyConnectedSpace_puncturedCoreComponent_of_cutChain d hbase

theorem componentwisePuncturedCoreOfParent_of_cutChainProducer
    (h : E.PuncturedCoreCutChainProducer) : E.ComponentwisePuncturedCoreOfParent :=
  E.middleSphereCuttingSeparation_of_cutChainProducer h

theorem childCoreSimplyConnectedOfParent_of_cutChainProducer
    (h : E.PuncturedCoreCutChainProducer) : E.childCoreSimplyConnectedOfParent :=
  E.childCoreSimplyConnectedOfParent_of_middleSphereCuttingSeparation
    (E.middleSphereCuttingSeparation_of_cutChainProducer h)

end SmoothCutCapTransition

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PuncturedCoreTwoCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildParentReduction.lean ======
section


noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem simplyConnectedSpace_componentCarrier_of_connected {X : Type u} [TopologicalSpace X]
    [ConnectedSpace X] [SimplyConnectedSpace X] (c : ConnectedComponents X) :
    SimplyConnectedSpace (ComponentCarrier c) := by
  have hmk : ∀ x : X, ConnectedComponents.mk x = c := by
    intro x
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe c
    rw [← hy]
    exact ConnectedComponents.coe_eq_coe'.mpr (by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ x)
  let e : ComponentCarrier c ≃ₜ X :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hmk x⟩
      left_inv := fun y => Subtype.ext rfl
      right_inv := fun x => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk fun x => hmk x }
  exact e.toHomotopyEquiv.simplyConnectedSpace

theorem sphereThreeStage_componentCarrier_simplyConnected
    (c : ConnectedComponents sphereThreeStage.Carrier) :
    SimplyConnectedSpace (sphereThreeStage.component c).Carrier := by
  have hconn : ConnectedSpace (Sphere 3) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := EuclideanSpace ℝ (Fin 4))
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  exact @simplyConnectedSpace_componentCarrier_of_connected sphereThreeStage.Carrier _
    hconn (inferInstance : SimplyConnectedSpace
      DifferentialGeometry.Topology.SphereThree) c

theorem not_simplyConnectedSpace_childCarrier_of_capRange_eq_univ
    {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)
    (c : ConnectedComponents Q.Carrier) {b₁ b₂ : E.ChildCapBoundary c} (hne : b₁ ≠ b₂)
    (huniv : (⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) = Set.univ) :
    ¬ SimplyConnectedSpace (E.ChildCarrier c) := by
  intro hsc
  have hiff : SimplyConnectedSpace ↥(univ : Set (E.ChildCarrier c)) ↔
      SimplyConnectedSpace (E.ChildCarrier c) :=
    (Homeomorph.Set.univ (E.ChildCarrier c)).toHomotopyEquiv.simplyConnectedSpace_iff
  exact E.not_simplyConnectedSpace_of_capRange_subset_of_two_caps c hne
    (W := Set.univ) (subset_univ _) (subset_univ _) (by rw [huniv])
    (hiff.mpr hsc)

theorem exists_child_simplyConnected_witness (h : StandardNeckCutCapInputs) :
    ∃ E : SmoothCutCapTransition sphereThreeStage sphereThreeStage sphereThreeStage
        (sphereThreeStage.sum sphereThreeStage),
      (∀ c : ConnectedComponents sphereThreeStage.Carrier,
        SimplyConnectedSpace (sphereThreeStage.component (E.childParent c)).Carrier) ∧
      (∀ c : ConnectedComponents sphereThreeStage.Carrier,
        SimplyConnectedSpace (sphereThreeStage.component c).Carrier) := by
  obtain ⟨E⟩ := nonempty_smoothCutCapTransition_of_standardNeckInputs h
  exact ⟨E, fun c => sphereThreeStage_componentCarrier_simplyConnected _,
    fun c => sphereThreeStage_componentCarrier_simplyConnected _⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildParentReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonFrontierReduction.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem scaleMetric_inner_self_le (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (x : M) (v : TangentSpace I x) :
    (scaleMetric c hc g).inner x v v ≤ c * g.inner x v v := by
  rw [scaleMetric_inner]

theorem not_scaleMetric_inner_self_le_standardEuclideanMetric :
    ¬ (∀ x : ℝ, ∀ v : TangentSpace 𝓘(ℝ, ℝ) x,
      (scaleMetric 4 (by norm_num) (standardEuclideanMetric ℝ)).inner x v v ≤
        (1 : ℝ) ^ 2 * (standardEuclideanMetric ℝ).inner x v v) := by
  intro h
  have hle := edistOf_le_of_quad (standardEuclideanMetric ℝ)
    (scaleMetric 4 (by norm_num) (standardEuclideanMetric ℝ)) one_pos
    (fun x v => by simpa using h x v) (0 : ℝ) (1 : ℝ)
  have hbase : riemannianEDistOf (standardEuclideanMetric ℝ) (0 : ℝ) 1 = 1 := by
    rw [riemannianEDistOf_standardEuclideanMetric, edist_dist, Real.dist_eq]
    norm_num
  have hsqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hscaled : riemannianEDistOf (scaleMetric 4 (by norm_num) (standardEuclideanMetric ℝ))
      (0 : ℝ) 1 = 2 := by
    rw [edistOf_scale, hbase, mul_one, hsqrt, ENNReal.ofReal_ofNat]
  rw [hscaled, hbase, Real.sqrt_one, ENNReal.ofReal_one, one_mul] at hle
  exact absurd hle (by norm_num)

section

variable [FiniteDimensional ℝ E] [T2Space M]

theorem riemannianEDistOf_restrictOpen_self_le (g : SmoothRiemannianMetric I M)
    {U V : TopologicalSpace.Opens M} (hUV : (U : Set M) ⊆ V) (x : U) :
    riemannianEDistOf (g.restrictOpen U) x x ≤
      riemannianEDistOf (g.restrictOpen V) ⟨x.1, hUV x.2⟩ ⟨x.1, hUV x.2⟩ := by
  rw [riemannianEDistOf_self]
  exact zero_le

end

theorem riemannianEDistOf_eq_top_of_isEmpty_path (g : SmoothRiemannianMetric I M)
    {x y : M} (h : IsEmpty (Path x y)) : riemannianEDistOf g x y = ⊤ := by
  rw [edistOf_iInf]
  exact le_antisymm le_top (le_iInf fun γ => (h.false γ).elim)

def puncturedLineOpen : TopologicalSpace.Opens ℝ :=
  ⟨{x : ℝ | x ≠ 0}, isOpen_compl_singleton⟩

def puncturedLineNeg : ↥puncturedLineOpen :=
  ⟨-1, by exact (by norm_num : (-1 : ℝ) ≠ 0)⟩

def puncturedLinePos : ↥puncturedLineOpen :=
  ⟨1, by exact (by norm_num : (1 : ℝ) ≠ 0)⟩

theorem puncturedLineOpen_isEmpty_path :
    IsEmpty (Path puncturedLineNeg puncturedLinePos) := by
  refine ⟨?_⟩
  rintro γ
  have hcont : Continuous fun t : unitInterval => ((γ t : ↥puncturedLineOpen) : ℝ) :=
    continuous_subtype_val.comp γ.continuous
  have h0 : ((γ (0 : unitInterval) : ↥puncturedLineOpen) : ℝ) = -1 := by
    rw [γ.source, puncturedLineNeg]
  have h1 : ((γ (1 : unitInterval) : ↥puncturedLineOpen) : ℝ) = 1 := by
    rw [γ.target, puncturedLinePos]
  have hmem : (0 : ℝ) ∈ Icc
      (((fun t : unitInterval => ((γ t : ↥puncturedLineOpen) : ℝ)) (0 : unitInterval)))
      (((fun t : unitInterval => ((γ t : ↥puncturedLineOpen) : ℝ)) 1)) := by
    simp only [h0, h1]
    norm_num
  obtain ⟨c, -, hcv⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from zero_le_one)
    hcont.continuousOn hmem
  exact (γ c).2 hcv

theorem not_riemannianEDistOf_restrictOpen_le_puncturedLine :
    ¬ (riemannianEDistOf ((standardEuclideanMetric ℝ).restrictOpen puncturedLineOpen)
        puncturedLineNeg puncturedLinePos ≤
      riemannianEDistOf (standardEuclideanMetric ℝ) (-1) 1) := by
  intro hbad
  have htop : riemannianEDistOf ((standardEuclideanMetric ℝ).restrictOpen puncturedLineOpen)
      puncturedLineNeg puncturedLinePos = ⊤ :=
    riemannianEDistOf_eq_top_of_isEmpty_path _ puncturedLineOpen_isEmpty_path
  have hbase : riemannianEDistOf (standardEuclideanMetric ℝ) (-1 : ℝ) 1 =
      ENNReal.ofReal 2 := by
    rw [riemannianEDistOf_standardEuclideanMetric, edist_dist, Real.dist_eq]
    norm_num
  rw [htop, hbase] at hbad
  exact absurd hbad (by simp)

theorem exists_scaling_of_uniform_quad_bound
    {α : Type*} {P Q : ℝ → α → ℝ} {s₀ T : ℝ}
    (hQ : ∀ s x, 0 ≤ Q s x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ d ∈ Ioo s₀ T, ∀ s ∈ Ioo d T, ∀ x,
      |P s x - Q s x| ≤ ε * Q s x) :
    ∃ s₁ ∈ Ioo s₀ T, ∃ ell : ℝ → ℝ, (∀ s ∈ Ioo s₁ T, 1 ≤ ell s) ∧
      Filter.Tendsto ell (𝓝[<] T) (𝓝 1) ∧
      ∀ s ∈ Ioo s₁ T, ∀ x, P s x ≤ (ell s) ^ 2 * Q s x := by
  exact DifferentialGeometry.Analysis.exists_scaling_of_uniform_quad_bound hQ h

theorem exists_scaling_of_uniform_quad_bound_witness {α : Type*} {Q : ℝ → α → ℝ}
    {s₀ T : ℝ} (hT : s₀ < T) (hQ : ∀ s x, 0 ≤ Q s x) :
    ∃ s₁ ∈ Ioo s₀ T, ∃ ell : ℝ → ℝ, (∀ s ∈ Ioo s₁ T, 1 ≤ ell s) ∧
      Filter.Tendsto ell (𝓝[<] T) (𝓝 1) ∧
      ∀ s ∈ Ioo s₁ T, ∀ x, Q s x ≤ (ell s) ^ 2 * Q s x :=
  exists_scaling_of_uniform_quad_bound (P := Q) hQ fun ε hε =>
    ⟨(s₀ + T) / 2, ⟨by linarith, by linarith⟩, fun s hs x => by
      rw [sub_self, abs_zero]
      exact mul_nonneg hε.le (hQ s x)⟩

theorem not_quad_bound_shape_zero :
    ¬ (∃ ell : ℝ → ℝ, ∀ s ∈ Ioo (0 : ℝ) 1, (1 : ℝ) ≤ (ell s) ^ 2 * 0) := by
  rintro ⟨ell, h⟩
  have h1 := h (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [mul_zero] at h1
  linarith

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}

namespace GeometricCutoffRecord

def TerminalParentQuadFormComparison (_G : GeometricCutoffRecord H i parameters)
    (s₀ : ℝ) (ell : ℝ → ℝ) : Prop :=
  ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x : (H.event i).incoming.terminalRegularOpen,
    ∀ v : TangentSpace ThreeModel x,
      (H.event i).terminal.metric.inner x v v ≤ (ell s) ^ 2 *
        (((H.event i).incoming.flow.base.metric s).restrictOpen
          (H.event i).incoming.terminalRegularOpen).inner x v v

def TerminalParentRegionConvexity (G : GeometricCutoffRecord H i parameters)
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (s₀ : ℝ) : Prop :=
  ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x ∈ (Kc c).support.region, ∃ U ∈ 𝓝 x,
    (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
    ∀ y ∈ U, ∀ z ∈ U,
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
      riemannianEDistOf (((H.event i).incoming.flow.base.metric s).restrictOpen
          (H.event i).incoming.terminalRegularOpen) ⟨y.1, hy⟩ ⟨z.1, hz⟩ ≤
      riemannianEDistOf ((H.stage i.castSucc).componentMetric
        ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) y z

def TerminalParentUniformConvergence (_G : GeometricCutoffRecord H i parameters)
    (s₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d ∈ Ioo s₀ (H.time i.succ), ∀ s ∈ Ioo d (H.time i.succ),
    ∀ x : (H.event i).incoming.terminalRegularOpen, ∀ v : TangentSpace ThreeModel x,
      |(((H.event i).incoming.flow.base.metric s).restrictOpen
          (H.event i).incoming.terminalRegularOpen).inner x v v -
        (H.event i).terminal.metric.inner x v v| ≤ ε *
        (((H.event i).incoming.flow.base.metric s).restrictOpen
          (H.event i).incoming.terminalRegularOpen).inner x v v

theorem TerminalParentRegionConvexity.mono (G : GeometricCutoffRecord H i parameters)
    {Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c}
    {s₀ s₁ : ℝ} (h : G.TerminalParentRegionConvexity Kc s₀) (hle : s₀ ≤ s₁) :
    G.TerminalParentRegionConvexity Kc s₁ := by
  intro c s hs x hx
  exact h c s ⟨lt_of_le_of_lt hle hs.1, hs.2⟩ x hx

theorem exists_quadFormComparison_of_uniformConvergence
    (G : GeometricCutoffRecord H i parameters) {s₀ : ℝ}
    (h : G.TerminalParentUniformConvergence s₀) :
    ∃ s₁ ∈ Ioo s₀ (H.time i.succ), ∃ ell : ℝ → ℝ,
      (∀ s ∈ Ioo s₁ (H.time i.succ), 1 ≤ ell s) ∧
      Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
      G.TerminalParentQuadFormComparison s₁ ell := by
  obtain ⟨s₁, hs₁, ell, hell, htend, hquad⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_scaling_of_uniform_quad_bound
      (α := Σ x : (H.event i).incoming.terminalRegularOpen, TangentSpace ThreeModel x)
      (P := fun s a => (H.event i).terminal.metric.inner a.1 a.2 a.2)
      (Q := fun s a => (((H.event i).incoming.flow.base.metric s).restrictOpen
          (H.event i).incoming.terminalRegularOpen).inner a.1 a.2 a.2)
      (fun s a => DifferentialGeometry.metric_inner_self_nonneg _ a.1 a.2)
      (fun ε hε => by
        obtain ⟨d, hd, hbd⟩ := h ε hε
        exact ⟨d, hd, fun s hs a =>
          (abs_sub_comm _ _).trans_le (hbd s hs a.1 a.2)⟩)
  exact ⟨s₁, hs₁, ell, hell, htend, fun s hs x v => hquad s hs ⟨x, v⟩⟩

theorem localTerminalParentEDistComparison_of_quadFormComparison_of_regionConvexity
    (G : GeometricCutoffRecord H i parameters)
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {s₀ : ℝ} {ell : ℝ → ℝ}
    (hquad : G.TerminalParentQuadFormComparison s₀ ell)
    (hconv : G.TerminalParentRegionConvexity Kc s₀)
    (hell : ∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) :
    G.LocalTerminalParentEDistComparison Kc s₀ ell := by
  intro c s hs x hx
  obtain ⟨U, hU, hterm, hdist⟩ := hconv c s hs x hx
  refine ⟨U, hU, hterm, ?_⟩
  intro y hy z hz hy' hz'
  have hells : (0 : ℝ) < ell s := lt_of_lt_of_le zero_lt_one (hell s hs)
  have hmain : riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy'⟩ ⟨z.1, hz'⟩ ≤
      ENNReal.ofReal (ell s) *
        riemannianEDistOf (((H.event i).incoming.flow.base.metric s).restrictOpen
          (H.event i).incoming.terminalRegularOpen) ⟨y.1, hy'⟩ ⟨z.1, hz'⟩ := by
    have h := DifferentialGeometry.edistOf_le_of_quad
      (((H.event i).incoming.flow.base.metric s).restrictOpen
        (H.event i).incoming.terminalRegularOpen)
      (H.event i).terminal.metric (pow_pos hells 2)
      (fun x v => hquad s hs x v) ⟨y.1, hy'⟩ ⟨z.1, hz'⟩
    rwa [Real.sqrt_sq hells.le] at h
  exact hmain.trans (mul_le_mul_of_nonneg_left (hdist y hy z hz hy' hz') (by positivity))

theorem localLengthComparison_of_terminalParentInputs
    (G : GeometricCutoffRecord H i parameters)
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {s₀ : ℝ} {ell : ℝ → ℝ}
    (hcollapse : G.LocalTerminalEDistComparison Kc)
    (hquad : G.TerminalParentQuadFormComparison s₀ ell)
    (hconv : G.TerminalParentRegionConvexity Kc s₀)
    (hs₀ : s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ))
    (hell : ∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s)
    (htend : Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1)) :
    G.LocalLengthComparison Kc :=
  G.localLengthComparison_of_terminal_comparisons Kc hs₀ hcollapse
    (G.localTerminalParentEDistComparison_of_quadFormComparison_of_regionConvexity
      Kc hquad hconv hell) hell htend

theorem collapseDegreeMetricHalfFrontier_of_terminalParentInputs
    (G : GeometricCutoffRecord H i parameters)
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {s₀ : ℝ} {ell : ℝ → ℝ}
    (hcollapse : G.LocalTerminalEDistComparison Kc)
    (hquad : G.TerminalParentQuadFormComparison s₀ ell)
    (hconv : G.TerminalParentRegionConvexity Kc s₀)
    (hs₀ : s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ))
    (hell : ∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s)
    (htend : Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1)) :
    G.CollapseDegreeMetricHalfFrontier :=
  ⟨Kc, hcollapse, s₀, hs₀, ell, hell, htend,
    G.localTerminalParentEDistComparison_of_quadFormComparison_of_regionConvexity
      Kc hquad hconv hell⟩

theorem collapseDegreeMetricHalfFrontier_of_uniformConvergence
    (G : GeometricCutoffRecord H i parameters)
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {s₀ : ℝ} (hcollapse : G.LocalTerminalEDistComparison Kc)
    (hconv : G.TerminalParentRegionConvexity Kc s₀)
    (huni : G.TerminalParentUniformConvergence s₀)
    (hs₀ : s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    G.CollapseDegreeMetricHalfFrontier := by
  obtain ⟨s₁, hs₁, ell, hell, htend, hquad⟩ :=
    G.exists_quadFormComparison_of_uniformConvergence huni
  exact G.collapseDegreeMetricHalfFrontier_of_terminalParentInputs Kc hcollapse hquad
    (TerminalParentRegionConvexity.mono G hconv (le_of_lt hs₁.1))
    ⟨le_of_lt (lt_of_le_of_lt hs₀.1 hs₁.1), hs₁.2⟩ hell htend

theorem rfs_child_comparison_of_uniformConvergence
    (G : GeometricCutoffRecord H i parameters)
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (hdegree : ∀ c, ComparisonSupport.CollapseDegreeClassInput (Kc c))
    (hcollapse : G.LocalTerminalEDistComparison Kc)
    {s₀ : ℝ} (huni : G.TerminalParentUniformConvergence s₀)
    (hregion : G.TerminalParentRegionConvexity Kc s₀)
    (hs₀ : s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      C((G.Parent c).Carrier, (G.Child c).Carrier),
    (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
    (∀ c, integralHomologyMap 3 (f c) (fundamentalClass (G.Parent c).orientation) =
      fundamentalClass (G.Child c).orientation) ∧
    ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
      (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
      Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
      ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
        riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
          (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y := by
  obtain ⟨s₁, hs₁, ell, hell, htend, hquad⟩ :=
    G.exists_quadFormComparison_of_uniformConvergence huni
  exact G.rfs_child_comparison_of_terminalFrontiers Kc hdegree hcollapse s₁
    ⟨le_of_lt (lt_of_le_of_lt hs₀.1 hs₁.1), hs₁.2⟩ ell hell htend
    (G.localTerminalParentEDistComparison_of_quadFormComparison_of_regionConvexity Kc hquad
      (TerminalParentRegionConvexity.mono G hregion (le_of_lt hs₁.1)) hell)

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonFrontierReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseDegreeReduction.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology
universe u

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier}

namespace GeometricCutoffRecord

namespace ComparisonSupport

theorem rfs_collapse_degree_of_localTerminalEDistComparison
    (Kc : (c' : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c')
    (a : IntegralHomology (G.Parent c).Carrier 3) (b : IntegralHomology (G.Child c).Carrier 3)
    {k : ℤ} (hcollapse : G.LocalTerminalEDistComparison Kc)
    (hmap : integralHomologyMap 3 (Kc c).canonicalWholeParentMap a = k • b)
    (hgen : ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (integralHomologyMap 3 (Kc c).canonicalWholeParentMap a) = 1)
    (hk : 0 < k) :
    (Kc c).LocalTerminalLengthControl (Kc c).canonicalWholeParentMap ∧
    (∀ x ∉ (Kc c).support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      (Kc c).canonicalWholeParentMap y = (Kc c).canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      (Kc c).canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    integralHomologyMap 3 (Kc c).canonicalWholeParentMap a = b ∧
    Function.Surjective (Kc c).canonicalWholeParentMap :=
  (Kc c).rfs_collapse_degree_of_localTerminalDistanceControl_and_class_generator a b
    (localTerminalDistanceControl_of_localTerminalEDistComparison Kc hcollapse) hmap hgen hk

end ComparisonSupport

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseDegreeReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonCanonicalSupport.lean ======
section


noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}

noncomputable def canonicalComparisonSupport
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (c : ConnectedComponents (H.stage i.succ).Carrier) : G.ComparisonSupport c :=
  letI : SimplyConnectedSpace (G.Parent c).Carrier := hSC (G.transition.childParent c)
  Classical.choice (G.rfs_comparison_support c)

namespace ComparisonSupport

theorem rfs_collapse_degree_of_canonicalComparisonSupport
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (c : ConnectedComponents (H.stage i.succ).Carrier)
    (a : IntegralHomology (G.Parent c).Carrier 3) (b : IntegralHomology (G.Child c).Carrier 3)
    {k : ℤ}
    (hcollapse : G.LocalTerminalEDistComparison (G.canonicalComparisonSupport hSC))
    (hmap : integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap a
      = k • b)
    (hgen : ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap a)
        = 1)
    (hk : 0 < k) :
    (G.canonicalComparisonSupport hSC c).LocalTerminalLengthControl
        (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap ∧
    (∀ x ∉ (G.canonicalComparisonSupport hSC c).support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap y =
        (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap
          (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap a = b ∧
    Function.Surjective (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap :=
  rfs_collapse_degree_of_localTerminalEDistComparison
    (G.canonicalComparisonSupport hSC) a b hcollapse hmap hgen hk

theorem canonicalComparisonSupport_map_eq
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (c : ConnectedComponents (H.stage i.succ).Carrier)
    (a : IntegralHomology (G.Parent c).Carrier 3) (b : IntegralHomology (G.Child c).Carrier 3)
    {k : ℤ}
    (hcollapse : G.LocalTerminalEDistComparison (G.canonicalComparisonSupport hSC))
    (hmap : integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap a
      = k • b)
    (hgen : ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap a)
        = 1)
    (hk : 0 < k) :
    integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap a = b :=
  (rfs_collapse_degree_of_canonicalComparisonSupport hSC c a b hcollapse hmap hgen hk).2.2.2.1

end ComparisonSupport

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonCanonicalSupport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonInputReduction.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

theorem exists_eq_zsmul_and_exists_linearMap_eq_one_not_pos :
    ∃ (k : ℤ) (x y : ℤ), x = k • y ∧ ¬ 0 < k ∧ ∃ φ : ℤ →ₗ[ℤ] ℤ, φ x = 1 :=
  ⟨-1, 1, -1, by norm_num [zsmul_eq_mul], by norm_num, ⟨LinearMap.id, rfl⟩⟩

end DifferentialGeometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace TubeSystem

variable {M : Type u} [TopologicalSpace M] (T : TubeSystem M)

namespace PuncturedCoreCutChain

def ofSimplyConnectedComponent (c : ConnectedComponents ↥T.core)
    (h : SimplyConnectedSpace ↥(T.puncturedCoreComponent c)) : T.PuncturedCoreCutChain c where
  n := 0
  W := fun _ => T.puncturedCoreComponent c
  L := fun _ => univ
  R := fun _ => univ
  isOpen_L := fun _ => isOpen_univ
  isOpen_R := fun _ => isOpen_univ
  cover := fun _ => by simp
  next := fun _ => Or.inl (by simp)
  simplyConnected_overlap := fun _ => by
    rw [Set.inter_univ, Set.inter_univ]
    exact h
  pathConnected_left := fun _ => by
    rw [Set.inter_univ]
    let _ : SimplyConnectedSpace ↥(T.puncturedCoreComponent c) := h
    infer_instance
  pathConnected_right := fun _ => by
    rw [Set.inter_univ]
    let _ : SimplyConnectedSpace ↥(T.puncturedCoreComponent c) := h
    infer_instance
  terminal := rfl

end PuncturedCoreCutChain

end TubeSystem

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem puncturedCoreCutChainProducer_iff_middleSphereCuttingSeparation :
    E.PuncturedCoreCutChainProducer ↔ E.middleSphereCuttingSeparation :=
  ⟨E.middleSphereCuttingSeparation_of_cutChainProducer, fun h c hpar =>
    ⟨TubeSystem.PuncturedCoreCutChain.ofSimplyConnectedComponent E.trace.tubes
      (E.childCoreComponent c) (h c hpar), h c hpar⟩⟩

theorem childSimplicityFrontier_iff_childCollaredStarCoverProducer_and_puncturedCoreCutChainProducer :
    E.ChildSimplicityFrontier ↔ E.childCollaredStarCoverProducer ∧ E.PuncturedCoreCutChainProducer := by
  constructor
  · rintro ⟨hcover, hsep⟩
    exact ⟨hcover, E.puncturedCoreCutChainProducer_iff_middleSphereCuttingSeparation.mpr hsep⟩
  · rintro ⟨hcover, hchain⟩
    exact ⟨hcover, E.puncturedCoreCutChainProducer_iff_middleSphereCuttingSeparation.mp hchain⟩

theorem not_nonempty_childCarrierCollaredStarCover_of_not_simplyConnectedSpace
    (c : ConnectedComponents Q.Carrier) (hcore : SimplyConnectedSpace (E.ChildCore c))
    (hcar : ¬ SimplyConnectedSpace (E.ChildCarrier c)) :
    ¬ Nonempty (E.ChildCarrierCollaredStarCover c) :=
  fun hd => hcar (E.simplyConnectedSpace_childCarrier_of_collaredStarCover c hcore hd.some)

theorem not_nonempty_childCarrierCollaredStarCover_of_capRange_eq_univ
    (c : ConnectedComponents Q.Carrier) {b₁ b₂ : E.ChildCapBoundary c} (hne : b₁ ≠ b₂)
    (huniv : (⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) = Set.univ)
    (hcore : SimplyConnectedSpace (E.ChildCore c)) :
    ¬ Nonempty (E.ChildCarrierCollaredStarCover c) :=
  E.not_nonempty_childCarrierCollaredStarCover_of_not_simplyConnectedSpace c hcore
    (not_simplyConnectedSpace_childCarrier_of_capRange_eq_univ E c hne huniv)

theorem not_nonempty_childCarrierCollaredStarCover_of_middleSphereCuttingSeparation
    (hmiddle : E.middleSphereCuttingSeparation) (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier]
    {b₁ b₂ : E.ChildCapBoundary c} (hne : b₁ ≠ b₂)
    (huniv : (⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) = Set.univ) :
    ¬ Nonempty (E.ChildCarrierCollaredStarCover c) :=
  E.not_nonempty_childCarrierCollaredStarCover_of_capRange_eq_univ c hne huniv
    ((E.simplyConnectedSpace_puncturedCoreComponent_iff_childCore c).mp (hmiddle c inferInstance))

end SmoothCutCapTransition

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

structure ChildComparisonReducedInputs
    (a : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Parent c).Carrier 3)
    (b : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Child c).Carrier 3) where
  Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c
  distanceControl : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
    (Kc c).LocalTerminalDistanceControl (Kc c).canonicalWholeParentMap
  convergenceTime : ℝ
  convergenceTime_mem : convergenceTime ∈ Ico (H.time i.castSucc) (H.time i.succ)
  scale : ℝ → ℝ
  scale_one : ∀ s ∈ Ioo convergenceTime (H.time i.succ), 1 ≤ scale s
  scale_tendsto : Filter.Tendsto scale (𝓝[<] (H.time i.succ)) (𝓝 1)
  localEDist : G.LocalEDistComparison Kc convergenceTime scale
  multiplier : (c : ConnectedComponents (H.stage i.succ).Carrier) → ℤ
  map_eq : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
    integralHomologyMap 3 (Kc c).canonicalWholeParentMap (a c) = multiplier c • b c
  generator : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
    ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (integralHomologyMap 3 (Kc c).canonicalWholeParentMap (a c)) = 1
  positive : ∀ c : ConnectedComponents (H.stage i.succ).Carrier, 0 < multiplier c

variable {G}

def ChildComparisonInputs.toReducedInputs
    {a : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Parent c).Carrier 3}
    {b : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Child c).Carrier 3}
    (h : G.ChildComparisonInputs a b) : G.ChildComparisonReducedInputs a b where
  Kc := h.Kc
  distanceControl := fun c =>
    ComparisonSupport.localTerminalDistanceControl_of_localTerminalEDistComparison
      (c := c) h.Kc h.collapse
  convergenceTime := h.convergenceTime
  convergenceTime_mem := h.convergenceTime_mem
  scale := h.scale
  scale_one := h.scale_one
  scale_tendsto := h.scale_tendsto
  localEDist := G.localEDistComparison_of_terminal_comparisons h.Kc h.collapse h.convergence
  multiplier := h.multiplier
  map_eq := h.map_eq
  generator := h.generator
  positive := h.positive

theorem rfs_child_comparison_of_reducedInputs
    (a : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Parent c).Carrier 3)
    (b : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Child c).Carrier 3)
    (h : G.ChildComparisonReducedInputs a b) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
      (∀ c, integralHomologyMap 3 (f c) (a c) = b c) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y := by
  obtain ⟨f, hf, hlen⟩ := G.rfs_child_comparison_metric_of_local_length_comparison h.Kc
    (G.localLengthComparison_of_localEDistComparison h.Kc h.convergenceTime_mem h.localEDist
      h.scale_one h.scale_tendsto)
  refine ⟨f, fun c => ⟨h.Kc c, hf c⟩, fun c => ?_, hlen⟩
  rw [hf c]
  exact (ComparisonSupport.rfs_collapse_degree_of_localTerminalDistanceControl_and_class_generator
    (K := h.Kc c) (a c) (b c) (h.distanceControl c) (h.map_eq c) (h.generator c)
    (h.positive c)).2.2.2.1

theorem rfs_child_comparison_of_canonicalReducedInputs
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (a : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Parent c).Carrier 3)
    (b : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Child c).Carrier 3)
    (hdistanceControl : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
      (G.canonicalComparisonSupport hSC c).LocalTerminalDistanceControl
        (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap)
    (convergenceTime : ℝ)
    (hconvergenceTime : convergenceTime ∈ Ico (H.time i.castSucc) (H.time i.succ))
    (scale : ℝ → ℝ)
    (hscale_one : ∀ s ∈ Ioo convergenceTime (H.time i.succ), 1 ≤ scale s)
    (hscale_tendsto : Filter.Tendsto scale (𝓝[<] (H.time i.succ)) (𝓝 1))
    (hlocalEDist : G.LocalEDistComparison (G.canonicalComparisonSupport hSC) convergenceTime scale)
    (multiplier : (c : ConnectedComponents (H.stage i.succ).Carrier) → ℤ)
    (hmap : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
      integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap (a c) =
        multiplier c • b c)
    (hgenerator : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
      ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
        φ (integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap
          (a c)) = 1)
    (hpositive : ∀ c : ConnectedComponents (H.stage i.succ).Carrier, 0 < multiplier c) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
      (∀ c, integralHomologyMap 3 (f c) (a c) = b c) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y :=
  G.rfs_child_comparison_of_reducedInputs a b
    { Kc := G.canonicalComparisonSupport hSC
      distanceControl := hdistanceControl
      convergenceTime := convergenceTime
      convergenceTime_mem := hconvergenceTime
      scale := scale
      scale_one := hscale_one
      scale_tendsto := hscale_tendsto
      localEDist := hlocalEDist
      multiplier := multiplier
      map_eq := hmap
      generator := hgenerator
      positive := hpositive }

theorem rfs_child_comparison_of_canonicalTerminalInputs
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (a : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Parent c).Carrier 3)
    (b : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Child c).Carrier 3)
    (hcollapse : G.LocalTerminalEDistComparison (G.canonicalComparisonSupport hSC))
    (s₀ : ℝ) (hs₀ : s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ))
    (ell : ℝ → ℝ) (hell : ∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s)
    (htend : Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1))
    (hquad : G.TerminalParentQuadFormComparison s₀ ell)
    (hregion : G.TerminalParentRegionConvexity (G.canonicalComparisonSupport hSC) s₀)
    (multiplier : (c : ConnectedComponents (H.stage i.succ).Carrier) → ℤ)
    (hmap : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
      integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap (a c) =
        multiplier c • b c)
    (hgenerator : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
      ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
        φ (integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap
          (a c)) = 1)
    (hpositive : ∀ c : ConnectedComponents (H.stage i.succ).Carrier, 0 < multiplier c) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
      (∀ c, integralHomologyMap 3 (f c) (a c) = b c) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y :=
  G.rfs_child_comparison_of_canonicalReducedInputs hSC a b
    (fun c =>
      ComparisonSupport.localTerminalDistanceControl_of_localTerminalEDistComparison
        (c := c) (G.canonicalComparisonSupport hSC) hcollapse)
    s₀ hs₀ ell hell htend
    (G.localEDistComparison_of_terminal_comparisons (G.canonicalComparisonSupport hSC) hcollapse
      (G.localTerminalParentEDistComparison_of_quadFormComparison_of_regionConvexity
        (G.canonicalComparisonSupport hSC) hquad hregion hell))
    multiplier hmap hgenerator hpositive

theorem rfs_child_comparison_of_canonicalUniformConvergence
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (a : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Parent c).Carrier 3)
    (b : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Child c).Carrier 3)
    (hcollapse : G.LocalTerminalEDistComparison (G.canonicalComparisonSupport hSC))
    (s₀ : ℝ) (hs₀ : s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ))
    (hregion : G.TerminalParentRegionConvexity (G.canonicalComparisonSupport hSC) s₀)
    (huniform : G.TerminalParentUniformConvergence s₀)
    (multiplier : (c : ConnectedComponents (H.stage i.succ).Carrier) → ℤ)
    (hmap : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
      integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap (a c) =
        multiplier c • b c)
    (hgenerator : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
      ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
        φ (integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap
          (a c)) = 1)
    (hpositive : ∀ c : ConnectedComponents (H.stage i.succ).Carrier, 0 < multiplier c) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
      (∀ c, integralHomologyMap 3 (f c) (a c) = b c) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y := by
  obtain ⟨s₁, hs₁, ell, hell, htend, hquad⟩ :=
    G.exists_quadFormComparison_of_uniformConvergence huniform
  exact G.rfs_child_comparison_of_canonicalTerminalInputs hSC a b hcollapse s₁
    ⟨le_of_lt (lt_of_le_of_lt hs₀.1 hs₁.1), hs₁.2⟩ ell hell htend hquad
    (TerminalParentRegionConvexity.mono G hregion (le_of_lt hs₁.1))
    multiplier hmap hgenerator hpositive

namespace ComparisonSupport

variable {c : ConnectedComponents (H.stage i.succ).Carrier}

theorem rfs_whole_parent_map_class_eq_of_multiplierForm
    (K : G.ComparisonSupport c)
    (a : IntegralHomology (G.Parent c).Carrier 3)
    (b : IntegralHomology (G.Child c).Carrier 3)
    {k : ℤ}
    (hmap : integralHomologyMap 3 K.canonicalWholeParentMap a = k • b)
    (hgen : ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (integralHomologyMap 3 K.canonicalWholeParentMap a) = 1)
    (hk : 0 < k) :
    integralHomologyMap 3 K.canonicalWholeParentMap a = b :=
  (DifferentialGeometry.Topology.eq_of_pos_zsmul_and_linearMap_eq_one
    (A := IntegralHomology (G.Child c).Carrier 3)
    ⟨k, hgen.choose, hmap, hk, hgen.choose_spec⟩).1

end ComparisonSupport

theorem rfs_child_comparison_of_localEDistComparison_and_class_generator
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (a : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Parent c).Carrier 3)
    (b : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Child c).Carrier 3)
    (convergenceTime : ℝ)
    (hconvergenceTime : convergenceTime ∈ Ico (H.time i.castSucc) (H.time i.succ))
    (scale : ℝ → ℝ)
    (hscale_one : ∀ s ∈ Ioo convergenceTime (H.time i.succ), 1 ≤ scale s)
    (hscale_tendsto : Filter.Tendsto scale (𝓝[<] (H.time i.succ)) (𝓝 1))
    (hlocalEDist : G.LocalEDistComparison Kc convergenceTime scale)
    (multiplier : (c : ConnectedComponents (H.stage i.succ).Carrier) → ℤ)
    (hmap : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
      integralHomologyMap 3 (Kc c).canonicalWholeParentMap (a c) = multiplier c • b c)
    (hgenerator : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
      ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
        φ (integralHomologyMap 3 (Kc c).canonicalWholeParentMap (a c)) = 1)
    (hpositive : ∀ c : ConnectedComponents (H.stage i.succ).Carrier, 0 < multiplier c) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
      (∀ c, integralHomologyMap 3 (f c) (a c) = b c) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y := by
  obtain ⟨f, hf, hlen⟩ := G.rfs_child_comparison_metric_of_local_length_comparison Kc
    (G.localLengthComparison_of_localEDistComparison Kc hconvergenceTime hlocalEDist
      hscale_one hscale_tendsto)
  exact ⟨f, fun c => ⟨Kc c, hf c⟩, fun c => by
      rw [hf c]
      exact ComparisonSupport.rfs_whole_parent_map_class_eq_of_multiplierForm (Kc c) (a c) (b c)
        (hmap c) (hgenerator c) (hpositive c), hlen⟩

theorem rfs_child_comparison_of_canonicalLocalEDistComparison_and_class_generator
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (a : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Parent c).Carrier 3)
    (b : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Child c).Carrier 3)
    (convergenceTime : ℝ)
    (hconvergenceTime : convergenceTime ∈ Ico (H.time i.castSucc) (H.time i.succ))
    (scale : ℝ → ℝ)
    (hscale_one : ∀ s ∈ Ioo convergenceTime (H.time i.succ), 1 ≤ scale s)
    (hscale_tendsto : Filter.Tendsto scale (𝓝[<] (H.time i.succ)) (𝓝 1))
    (hlocalEDist : G.LocalEDistComparison (G.canonicalComparisonSupport hSC) convergenceTime scale)
    (multiplier : (c : ConnectedComponents (H.stage i.succ).Carrier) → ℤ)
    (hmap : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
      integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap (a c) =
        multiplier c • b c)
    (hgenerator : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
      ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
        φ (integralHomologyMap 3 (G.canonicalComparisonSupport hSC c).canonicalWholeParentMap
          (a c)) = 1)
    (hpositive : ∀ c : ConnectedComponents (H.stage i.succ).Carrier, 0 < multiplier c) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
      (∀ c, integralHomologyMap 3 (f c) (a c) = b c) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y :=
  G.rfs_child_comparison_of_localEDistComparison_and_class_generator
    (G.canonicalComparisonSupport hSC) a b convergenceTime hconvergenceTime scale hscale_one
    hscale_tendsto hlocalEDist multiplier hmap hgenerator hpositive

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

-- [submission] An axiom-audit `run_cmd` block of the library was removed here: at compile
-- time it only checked that the declarations it lists use no axioms beyond propext,
-- Classical.choice and Quot.sound, and it declares nothing.
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonInputReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PuncturedCoreTubeHalves.lean ======
section


set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

theorem range_tube_eq_positiveTube_union_middleSphere_union_negativeTube (a : T.Index) :
    range (T.tube a) = T.positiveTube a ∪ (T.middleSphere a ∪ T.negativeTube a) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    rcases lt_trichotomy z.2.1 0 with h | h | h
    · exact Or.inr (Or.inr ⟨z, h, rfl⟩)
    · exact Or.inr (Or.inl ⟨z, h, rfl⟩)
    · exact Or.inl ⟨z, h, rfl⟩
  · rintro (h | h | h)
    · exact image_subset_range _ _ h
    · exact image_subset_range _ _ h
    · exact image_subset_range _ _ h

theorem mem_puncturedCore_of_mem_range_of_tubeCoord_ne_zero {a : T.Index} {x : M}
    (ha : x ∈ range (T.tube a)) (hz : (T.tubeCoord a x ha).2.1 ≠ 0) :
    x ∈ T.puncturedCore := by
  rw [T.mem_puncturedCore_iff]
  intro b hb
  obtain ⟨w, hw, hwz⟩ := hb
  by_cases hba : b = a
  · subst hba
    have hcoord : T.tubeCoord b x ha = w := T.tubeCoord_eq_of_eq_tube ha hwz
    rw [hcoord] at hz
    exact hz hw
  · exact Set.disjoint_left.mp (T.disjoint (Ne.symm hba)) ha ⟨w, hwz⟩

theorem positiveTube_subset_puncturedCore (a : T.Index) :
    T.positiveTube a ⊆ T.puncturedCore := by
  rintro x ⟨z, hz, rfl⟩
  refine T.mem_puncturedCore_of_mem_range_of_tubeCoord_ne_zero (mem_range_self z) ?_
  rw [T.tubeCoord_tube]
  exact ne_of_gt hz

theorem negativeTube_subset_puncturedCore (a : T.Index) :
    T.negativeTube a ⊆ T.puncturedCore := by
  rintro x ⟨z, hz, rfl⟩
  refine T.mem_puncturedCore_of_mem_range_of_tubeCoord_ne_zero (mem_range_self z) ?_
  rw [T.tubeCoord_tube]
  exact ne_of_lt hz

theorem union_puncturedCore_tubeHalves_eq_puncturedCore (a : T.Index) :
    T.puncturedCore ∪ (T.positiveTube a ∪ T.negativeTube a) = T.puncturedCore :=
  Set.union_eq_left.mpr
    (Set.union_subset (T.positiveTube_subset_puncturedCore a)
      (T.negativeTube_subset_puncturedCore a))

theorem disjoint_middleSphere_tubeHalves (a : T.Index) :
    Disjoint (T.middleSphere a) (T.positiveTube a ∪ T.negativeTube a) := by
  rw [Set.disjoint_left]
  rintro x ⟨z, hz, rfl⟩ (h | h)
  · obtain ⟨w, hw, hwz⟩ := h
    simp only [Set.mem_ofPred_eq] at hz hw
    have hwz' : w = z := (T.embedding a).injective hwz
    subst hwz'
    exact absurd hw (not_lt_of_ge (le_of_eq hz))
  · obtain ⟨w, hw, hwz⟩ := h
    simp only [Set.mem_ofPred_eq] at hz hw
    have hwz' : w = z := (T.embedding a).injective hwz
    subst hwz'
    exact absurd hw (not_lt_of_ge (by rw [hz]))

theorem puncturedCore_ne_univ (a : T.Index) (y : Sphere 2) :
    T.puncturedCore ≠ univ := by
  intro h
  have hmem : T.tube a (y, (⟨0, by norm_num, by norm_num⟩ : Icc (-2 : ℝ) 2)) ∈
      T.middleSphere a :=
    ⟨_, rfl, rfl⟩
  have hcore : T.tube a (y, (⟨0, by norm_num, by norm_num⟩ : Icc (-2 : ℝ) 2)) ∈
      T.puncturedCore := by
    rw [h]
    trivial
  exact ((T.mem_puncturedCore_iff _).mp hcore a) hmem

end TubeSystem

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PuncturedCoreTubeHalves.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PuncturedCoreCutChainProducer.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

namespace TubeSystem

variable {M : Type u} [TopologicalSpace M] (T : TubeSystem M)

theorem middleSphere_disjoint_puncturedCore (a : T.Index) :
    Disjoint (T.middleSphere a) T.puncturedCore := by
  rw [puncturedCore]
  exact Set.disjoint_left.mpr fun x hx hx' => hx' (Set.mem_iUnion.mpr ⟨a, hx⟩)

theorem puncturedCore_eq_compl_range_union_tubeHalves :
    T.puncturedCore = (⋃ a, range (T.tube a))ᶜ ∪
      ⋃ a, (T.positiveTube a ∪ T.negativeTube a) := by
  ext x
  constructor
  · intro hx
    by_cases hrange : x ∈ ⋃ a, range (T.tube a)
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hrange
      have hne : (T.tubeCoord a x ha).2.1 ≠ 0 := T.tubeCoord_snd_ne_zero hx ha
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr (Set.mem_iUnion.mpr ⟨a, Or.inr ⟨T.tubeCoord a x ha, hlt,
          T.tube_tubeCoord a x ha⟩⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨a, Or.inl ⟨T.tubeCoord a x ha, hgt,
          T.tube_tubeCoord a x ha⟩⟩)
    · exact Or.inl hrange
  · rintro (hx | hx)
    · rw [T.mem_puncturedCore_iff]
      intro a ha
      exact hx (Set.mem_iUnion.mpr ⟨a, T.middleSphere_subset_range a ha⟩)
    · obtain ⟨a, ha | ha⟩ := Set.mem_iUnion.mp hx
      · exact T.positiveTube_subset_puncturedCore a ha
      · exact T.negativeTube_subset_puncturedCore a ha

theorem tubeHalves_inter_puncturedCore (a : T.Index) :
    (T.tubeTop a ∩ T.puncturedCore) ∩ (T.tubeBot a ∩ T.puncturedCore) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨x, hx⟩
  have h1 : x ∈ T.tubeTop a ∩ T.tubeBot a := ⟨hx.1.1, hx.2.1⟩
  rw [T.tubeTop_inter_tubeBot a] at h1
  exact Set.disjoint_left.mp (T.middleSphere_disjoint_puncturedCore a) h1 hx.2.2

theorem puncturedCore_pos_of_mem_tubeHalves_of_mem_tubeTop {a : T.Index} {x : M}
    (hx : x ∈ T.puncturedCore) (htop : x ∈ T.tubeTop a)
    (hhalves : x ∈ T.positiveTube a ∪ T.negativeTube a) : x ∈ T.positiveTube a := by
  rcases hhalves with h | h
  · exact h
  · have ha : x ∈ range (T.tube a) :=
      T.tubeBot_subset_range a (T.negativeTube_subset_tubeBot a h)
    have hle : (T.tubeCoord a x ha).2.1 ≤ 0 :=
      T.nonpos_tubeCoord_of_mem_tubeBot (T.negativeTube_subset_tubeBot a h) ha
    have hne : (T.tubeCoord a x ha).2.1 ≠ 0 := T.tubeCoord_snd_ne_zero hx ha
    have hlt : (T.tubeCoord a x ha).2.1 < 0 := lt_of_le_of_ne hle hne
    have ha' : x ∈ range (T.tube a) := T.tubeTop_subset_range a htop
    have hge : 0 ≤ (T.tubeCoord a x ha').2.1 := T.nonneg_tubeCoord_of_mem_tubeTop htop ha'
    rw [T.tubeCoord_congr a x ha ha'] at hlt
    linarith

private theorem not_pathConnectedSpace_of_isClosed_disjoint_cover {X : Type*} [TopologicalSpace X]
    {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q) (hd : Disjoint P Q)
    (hc : P ∪ Q = univ) (hPn : P.Nonempty) (hQn : Q.Nonempty) : ¬ PathConnectedSpace X := by
  have hPeq : P = Qᶜ := by
    ext x
    constructor
    · intro hx
      exact fun hxQ => Set.disjoint_left.mp hd hx hxQ
    · intro hx
      rcases (show x ∈ P ∪ Q from hc ▸ Set.mem_univ x) with h | h
      · exact h
      · exact absurd h hx
  have hQeq : Q = Pᶜ := by
    ext x
    constructor
    · intro hx
      exact fun hxP => Set.disjoint_left.mp hd hxP hx
    · intro hx
      rcases (show x ∈ P ∪ Q from hc ▸ Set.mem_univ x) with h | h
      · exact absurd h hx
      · exact h
  have hPo : IsOpen P := by rw [hPeq]; exact hQ.isOpen_compl
  have hQo : IsOpen Q := by rw [hQeq]; exact hP.isOpen_compl
  intro hpc
  have hpre : IsPreconnected (univ : Set X) :=
    (pathConnectedSpace_iff_univ.mp hpc).isConnected.isPreconnected
  have hne : (univ ∩ P).Nonempty := by rwa [Set.univ_inter]
  have hsub : (univ : Set X) ⊆ P := hpre.subset_left_of_subset_union hPo hQo hd (by rw [hc]) hne
  obtain ⟨y, hy⟩ := hQn
  exact Set.disjoint_left.mp hd (hsub (Set.mem_univ y)) hy

section Obstruction

variable [T2Space M]

theorem not_pathConnectedSpace_of_subset_puncturedTube {a : T.Index}
    {S : Set ↥T.puncturedCore}
    (hS : S ⊆ {u | (u : M) ∈ T.positiveTube a ∪ T.negativeTube a})
    (hp : (S ∩ {u | (u : M) ∈ T.positiveTube a}).Nonempty)
    (hn : (S ∩ {u | (u : M) ∈ T.negativeTube a}).Nonempty) :
    ¬ PathConnectedSpace ↥S := by
  let P : Set ↥S := {u | (u : M) ∈ T.tubeTop a}
  let Q : Set ↥S := {u | (u : M) ∈ T.tubeBot a}
  have hcont : Continuous fun u : ↥S => (u : M) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hP : IsClosed P := by
    have h_eq : P = (fun u : ↥S => (u : M)) ⁻¹' closure (T.positiveTube a) := by
      ext u
      simp only [P, Set.mem_ofPred_eq, Set.mem_preimage, T.closure_positiveTube a]
    rw [h_eq]
    exact isClosed_closure.preimage hcont
  have hQ : IsClosed Q := by
    have h_eq : Q = (fun u : ↥S => (u : M)) ⁻¹' closure (T.negativeTube a) := by
      ext u
      simp only [Q, Set.mem_ofPred_eq, Set.mem_preimage, T.closure_negativeTube a]
    rw [h_eq]
    exact isClosed_closure.preimage hcont
  have hd : Disjoint P Q := by
    rw [Set.disjoint_left]
    intro u huP huQ
    have h1 : (u : M) ∈ T.tubeTop a ∩ T.tubeBot a := ⟨huP, huQ⟩
    rw [T.tubeTop_inter_tubeBot a] at h1
    exact Set.disjoint_left.mp (T.middleSphere_disjoint_puncturedCore a) h1 u.1.2
  have hc : P ∪ Q = univ := by
    refine Set.eq_univ_of_forall fun u => ?_
    rcases hS u.2 with h | h
    · exact Or.inl (T.positiveTube_subset_tubeTop a h)
    · exact Or.inr (T.negativeTube_subset_tubeBot a h)
  obtain ⟨u, huS, huP⟩ := hp
  obtain ⟨v, hvS, hvQ⟩ := hn
  exact not_pathConnectedSpace_of_isClosed_disjoint_cover hP hQ hd hc
    ⟨⟨u, huS⟩, T.positiveTube_subset_tubeTop a huP⟩
    ⟨⟨v, hvS⟩, T.negativeTube_subset_tubeBot a hvQ⟩

theorem not_pathConnectedSpace_puncturedTube (a : T.Index) :
    ¬ PathConnectedSpace ↥({u : ↥T.puncturedCore |
      (u : M) ∈ T.positiveTube a ∪ T.negativeTube a}) := by
  have hy : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp [Sphere, PiLp.norm_single]⟩
  let lp : Set.Icc (-2 : ℝ) 2 := ⟨1, by norm_num, by norm_num⟩
  let ln : Set.Icc (-2 : ℝ) 2 := ⟨-1, by norm_num, by norm_num⟩
  have hpos : T.tube a (hy, lp) ∈ T.positiveTube a := ⟨(hy, lp), by norm_num [lp], rfl⟩
  have hneg : T.tube a (hy, ln) ∈ T.negativeTube a := ⟨(hy, ln), by norm_num [ln], rfl⟩
  have hp : ({u : ↥T.puncturedCore |
      (u : M) ∈ T.positiveTube a ∪ T.negativeTube a} ∩
      {u | (u : M) ∈ T.positiveTube a}).Nonempty :=
    ⟨⟨T.tube a (hy, lp), T.positiveTube_subset_puncturedCore a hpos⟩, Or.inl hpos, hpos⟩
  have hn : ({u : ↥T.puncturedCore |
      (u : M) ∈ T.positiveTube a ∪ T.negativeTube a} ∩
      {u | (u : M) ∈ T.negativeTube a}).Nonempty :=
    ⟨⟨T.tube a (hy, ln), T.negativeTube_subset_puncturedCore a hneg⟩, Or.inr hneg, hneg⟩
  exact T.not_pathConnectedSpace_of_subset_puncturedTube (fun _ h => h) hp hn

theorem not_pathConnectedSpace_puncturedCollar (a : T.Index) {ε : ℝ} (hε : 0 < ε) :
    ¬ PathConnectedSpace ↥({u : ↥T.puncturedCore | (u : M) ∈ T.tube a ''
      {z : TubeDomain | 0 < |(z.2 : ℝ)| ∧ |(z.2 : ℝ)| < ε}}) := by
  have hy : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp [Sphere, PiLp.norm_single]⟩
  have hδpos : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  have hδlt : min (ε / 2) 1 < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let lp : Set.Icc (-2 : ℝ) 2 := ⟨min (ε / 2) 1, by
    exact ⟨by linarith [min_le_right (ε / 2) 1], by linarith [min_le_right (ε / 2) 1]⟩⟩
  let ln : Set.Icc (-2 : ℝ) 2 := ⟨-(min (ε / 2) 1), by
    exact ⟨by linarith [min_le_right (ε / 2) 1], by linarith [min_le_right (ε / 2) 1]⟩⟩
  have hpos : T.tube a (hy, lp) ∈ T.positiveTube a := ⟨(hy, lp), hδpos, rfl⟩
  have hneg : T.tube a (hy, ln) ∈ T.negativeTube a := ⟨(hy, ln), by dsimp [ln]; linarith, rfl⟩
  have hlp : (lp : ℝ) = min (ε / 2) 1 := rfl
  have hln : (ln : ℝ) = -(min (ε / 2) 1) := rfl
  have hcolpos : T.tube a (hy, lp) ∈ T.tube a ''
      {z : TubeDomain | 0 < |(z.2 : ℝ)| ∧ |(z.2 : ℝ)| < ε} := by
    refine ⟨(hy, lp), ?_, rfl⟩
    change 0 < |(lp : ℝ)| ∧ |(lp : ℝ)| < ε
    rw [hlp, abs_of_pos hδpos]
    exact ⟨hδpos, hδlt⟩
  have hcolneg : T.tube a (hy, ln) ∈ T.tube a ''
      {z : TubeDomain | 0 < |(z.2 : ℝ)| ∧ |(z.2 : ℝ)| < ε} := by
    refine ⟨(hy, ln), ?_, rfl⟩
    change 0 < |(ln : ℝ)| ∧ |(ln : ℝ)| < ε
    rw [hln, abs_neg, abs_of_pos hδpos]
    exact ⟨by linarith, hδlt⟩
  have hp : ({u : ↥T.puncturedCore | (u : M) ∈ T.tube a ''
      {z : TubeDomain | 0 < |(z.2 : ℝ)| ∧ |(z.2 : ℝ)| < ε}} ∩
      {u | (u : M) ∈ T.positiveTube a}).Nonempty :=
    ⟨⟨T.tube a (hy, lp), T.positiveTube_subset_puncturedCore a hpos⟩, hcolpos, hpos⟩
  have hn : ({u : ↥T.puncturedCore | (u : M) ∈ T.tube a ''
      {z : TubeDomain | 0 < |(z.2 : ℝ)| ∧ |(z.2 : ℝ)| < ε}} ∩
      {u | (u : M) ∈ T.negativeTube a}).Nonempty :=
    ⟨⟨T.tube a (hy, ln), T.negativeTube_subset_puncturedCore a hneg⟩, hcolneg, hneg⟩
  refine T.not_pathConnectedSpace_of_subset_puncturedTube ?_ hp hn
  rintro u ⟨z, hz, hzu⟩
  have hz0 : (z.2 : ℝ) ≠ 0 := abs_pos.mp hz.1
  change (u : M) ∈ T.positiveTube a ∪ T.negativeTube a
  rw [← hzu]
  rcases lt_or_gt_of_ne hz0 with hlt | hgt
  · exact Or.inr ⟨z, hlt, rfl⟩
  · exact Or.inl ⟨z, hgt, rfl⟩

end Obstruction

structure MiddleSphereSides (a : T.Index) : Type u where
  A : Set M
  B : Set M
  isOpen_A : IsOpen A
  isOpen_B : IsOpen B
  disjoint : Disjoint A B
  union_eq : A ∪ B = (T.middleSphere a)ᶜ
  positiveTube_subset : T.positiveTube a ⊆ A
  negativeTube_subset : T.negativeTube a ⊆ B

def middleSphereSeparation (T : TubeSystem M) : Prop :=
  ∀ a : T.Index, Nonempty (T.MiddleSphereSides a)

section Sides

variable {T}

theorem puncturedCore_subset_sides {a : T.Index} (H : T.MiddleSphereSides a) :
    T.puncturedCore ⊆ H.A ∪ H.B := by
  intro x hx
  rw [H.union_eq]
  exact fun h => (T.mem_puncturedCore_iff x).mp hx a h

theorem isOpen_preimage_side_A {a : T.Index} (H : T.MiddleSphereSides a) :
    IsOpen ((Subtype.val : ↥T.puncturedCore → M) ⁻¹' H.A) :=
  H.isOpen_A.preimage continuous_subtype_val

theorem isOpen_preimage_side_B {a : T.Index} (H : T.MiddleSphereSides a) :
    IsOpen ((Subtype.val : ↥T.puncturedCore → M) ⁻¹' H.B) :=
  H.isOpen_B.preimage continuous_subtype_val

theorem preimage_side_A_union_preimage_side_B {a : T.Index} (H : T.MiddleSphereSides a) :
    ((Subtype.val : ↥T.puncturedCore → M) ⁻¹' H.A) ∪
      ((Subtype.val : ↥T.puncturedCore → M) ⁻¹' H.B) = univ :=
  Set.eq_univ_of_forall fun u => T.puncturedCore_subset_sides H u.2

theorem preimage_side_A_inter_preimage_side_B {a : T.Index} (H : T.MiddleSphereSides a) :
    ((Subtype.val : ↥T.puncturedCore → M) ⁻¹' H.A) ∩
      ((Subtype.val : ↥T.puncturedCore → M) ⁻¹' H.B) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨u, huA, huB⟩
  exact Set.disjoint_left.mp H.disjoint huA huB

end Sides

private def neckTubeSystem : TubeSystem TubeDomain where
  Index := PUnit
  finiteIndex := inferInstance
  tube := fun _ => ContinuousMap.id TubeDomain
  embedding := fun _ => Topology.IsEmbedding.id
  disjoint := fun a b hab => (hab (Subsingleton.elim a b)).elim

private theorem neckTubeSystem_middleSphere :
    (neckTubeSystem).middleSphere PUnit.unit = {z : TubeDomain | (z.2 : ℝ) = 0} := by
  simp [TubeSystem.middleSphere, neckTubeSystem]

private theorem neckTubeSystem_positiveTube :
    (neckTubeSystem).positiveTube PUnit.unit = {z : TubeDomain | 0 < (z.2 : ℝ)} := by
  simp [TubeSystem.positiveTube, neckTubeSystem]

private theorem neckTubeSystem_negativeTube :
    (neckTubeSystem).negativeTube PUnit.unit = {z : TubeDomain | (z.2 : ℝ) < 0} := by
  simp [TubeSystem.negativeTube, neckTubeSystem]

private def neckTubeSystemSides : (neckTubeSystem).MiddleSphereSides PUnit.unit where
  A := {z : TubeDomain | 0 < (z.2 : ℝ)}
  B := {z : TubeDomain | (z.2 : ℝ) < 0}
  isOpen_A := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  isOpen_B := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  disjoint := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have h1 : (0 : ℝ) < (z.2 : ℝ) := hz
    have h2 : (z.2 : ℝ) < 0 := hz'
    exact absurd h1 (not_lt.mpr h2.le)
  union_eq := by
    rw [neckTubeSystem_middleSphere]
    ext z
    constructor
    · rintro (h | h)
      · exact fun hz => (ne_of_gt h) hz
      · exact fun hz => (ne_of_lt h) hz
    · intro hz
      have hz' : (z.2 : ℝ) ≠ 0 := fun h => hz h
      rcases lt_or_gt_of_ne hz' with h | h
      · exact Or.inr h
      · exact Or.inl h
  positiveTube_subset := by rw [neckTubeSystem_positiveTube]
  negativeTube_subset := by rw [neckTubeSystem_negativeTube]

private theorem neckTubeSystem_middleSphereSeparation :
    (neckTubeSystem).middleSphereSeparation :=
  fun _ => ⟨neckTubeSystemSides⟩

section CutSystem

variable [T2Space M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] (T : TubeSystem M)

structure PuncturedCoreCutSystem (c : ConnectedComponents ↥T.core) : Type u where
  n : ℕ
  W : ℕ → Set ↥T.puncturedCore
  L : ℕ → Set ↥T.puncturedCore
  R : ℕ → Set ↥T.puncturedCore
  isOpen_L : ∀ k, IsOpen (L k)
  isOpen_R : ∀ k, IsOpen (R k)
  cover : ∀ k, W k ⊆ L k ∪ R k
  next : ∀ k, W (k + 1) = W k ∩ L k ∨ W (k + 1) = W k ∩ R k
  simplyConnected_overlap : ∀ k, SimplyConnectedSpace ↥(W k ∩ (L k ∩ R k))
  pathConnected_left : ∀ k, PathConnectedSpace ↥(W k ∩ L k)
  pathConnected_right : ∀ k, PathConnectedSpace ↥(W k ∩ R k)
  terminal : W n = T.puncturedCoreComponent c
  base : SimplyConnectedSpace ↥(W 0)

namespace PuncturedCoreCutSystem

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] {T : TubeSystem M} {c : ConnectedComponents ↥T.core}

omit [T2Space M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
def toCutChain (d : T.PuncturedCoreCutSystem c) : T.PuncturedCoreCutChain c where
  n := d.n
  W := d.W
  L := d.L
  R := d.R
  isOpen_L := d.isOpen_L
  isOpen_R := d.isOpen_R
  cover := d.cover
  next := d.next
  simplyConnected_overlap := d.simplyConnected_overlap
  pathConnected_left := d.pathConnected_left
  pathConnected_right := d.pathConnected_right
  terminal := d.terminal

omit [T2Space M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem simplyConnectedSpace_puncturedCoreComponent (d : T.PuncturedCoreCutSystem c) :
    SimplyConnectedSpace ↥(T.puncturedCoreComponent c) :=
  T.simplyConnectedSpace_puncturedCoreComponent_of_cutChain d.toCutChain d.base

end PuncturedCoreCutSystem

end CutSystem

end TubeSystem

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem puncturedCoreCutChainProducer_of_isEmpty_index
    [IsEmpty E.trace.tubes.Index] [LocallyConnectedSpace ↥E.trace.tubes.core]
    [SimplyConnectedSpace P.Carrier] : E.PuncturedCoreCutChainProducer := by
  intro c _
  have hsc : SimplyConnectedSpace
      ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) :=
    E.trace.tubes.simplyConnectedSpace_puncturedCoreComponent_of_isEmpty_index
      (fun a => E.tube_smooth a) (E.childCoreComponent c)
  exact ⟨TubeSystem.PuncturedCoreCutChain.ofSimplyConnectedComponent E.trace.tubes
    (E.childCoreComponent c) hsc, hsc⟩

def PuncturedCoreCutSystemProducer : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
      Nonempty (E.trace.tubes.PuncturedCoreCutSystem (E.childCoreComponent c))

theorem puncturedCoreCutChainProducer_of_cutSystemProducer
    (h : E.PuncturedCoreCutSystemProducer) : E.PuncturedCoreCutChainProducer :=
  fun c hpar => (h c hpar).elim fun d => ⟨d.toCutChain, d.base⟩

theorem puncturedCoreCutSystemProducer_of_middleSphereCuttingSeparation
    (h : E.middleSphereCuttingSeparation) : E.PuncturedCoreCutSystemProducer :=
  fun c hpar =>
    let hsc : SimplyConnectedSpace
        ↥(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) := h c hpar
    let ch := TubeSystem.PuncturedCoreCutChain.ofSimplyConnectedComponent E.trace.tubes
      (E.childCoreComponent c) hsc
    ⟨{ n := ch.n
       W := ch.W
       L := ch.L
       R := ch.R
       isOpen_L := ch.isOpen_L
       isOpen_R := ch.isOpen_R
       cover := ch.cover
       next := ch.next
       simplyConnected_overlap := ch.simplyConnected_overlap
       pathConnected_left := ch.pathConnected_left
       pathConnected_right := ch.pathConnected_right
       terminal := ch.terminal
       base := hsc }⟩

end SmoothCutCapTransition

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PuncturedCoreCutChainProducer.lean ======
