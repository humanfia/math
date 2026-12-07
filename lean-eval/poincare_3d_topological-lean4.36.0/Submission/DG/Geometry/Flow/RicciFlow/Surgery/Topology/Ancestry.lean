-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/AncestryCore.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TubePuncturedCore.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCoreSimplyConnected.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildSimplyConnected.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Ancestry.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildParent
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.PuncturedCoreCutChainProducer
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCarrierCollaredStarCover
import Submission.DG.Topology.VanKampen.TwoSidedCollarRescale
import Submission.DG.Topology.FundamentalGroup.Sphere
import Submission.DG.Topology.VanKampen.TwoSidedCollarSimplyConnected
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCapInterior
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildComparison
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.FreeLoopClass

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/AncestryCore.lean ======
section


noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

structure FiniteAncestorChain (H : ObservedHistory.{u})
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) where
  component : (j : Fin (H.eventCount + 1)) → ConnectedComponents (H.stage j).Carrier
  terminal_eq : component (Fin.last H.eventCount) = terminal
  parent_eq : ∀ j : Fin H.eventCount,
    component j.castSucc = (H.event j).transition.childParent (component j.succ)

@[ext] theorem FiniteAncestorChain.ext {H : ObservedHistory.{u}}
    {terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier}
    (A B : FiniteAncestorChain H terminal) (h : A.component = B.component) : A = B := by
  cases A
  cases B
  cases h
  rfl

def ancestorComponent (H : ObservedHistory.{u})
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    (j : Fin (H.eventCount + 1)) → ConnectedComponents (H.stage j).Carrier :=
  Fin.reverseInduction terminal (fun j c => (H.event j).transition.childParent c)

def finiteAncestorChain (H : ObservedHistory.{u})
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    FiniteAncestorChain H terminal where
  component := ancestorComponent H terminal
  terminal_eq := by simp [ancestorComponent]
  parent_eq j := by simp [ancestorComponent]

theorem exists_unique_finiteAncestorChain (H : ObservedHistory.{u})
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    Nonempty (Unique (FiniteAncestorChain H terminal)) := by
  let canonical := finiteAncestorChain H terminal
  refine ⟨{ default := canonical, uniq := ?_ }⟩
  intro chain
  have hcomponent : chain.component = canonical.component := by
    funext j
    induction j using Fin.reverseInduction with
    | last => exact chain.terminal_eq.trans canonical.terminal_eq.symm
    | cast j ih => rw [chain.parent_eq, canonical.parent_eq, ih]
  exact FiniteAncestorChain.ext chain canonical hcomponent

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/AncestryCore.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TubePuncturedCore.lean ======
section


noncomputable section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private def middleBandIntervalInclusion : Ioo (-1 : ℝ) 1 → Icc (-2 : ℝ) 2 :=
  fun t => ⟨t.1, by constructor <;> linarith [t.2.1, t.2.2]⟩

private theorem middleBandIntervalInclusion_isEmbedding :
    _root_.Topology.IsEmbedding middleBandIntervalInclusion := by
  apply _root_.Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
  exact _root_.Topology.IsEmbedding.subtypeVal

private def middleBandInclusion : Sphere 2 × Ioo (-1 : ℝ) 1 → TubeDomain :=
  Prod.map id middleBandIntervalInclusion

private theorem middleBandInclusion_isEmbedding :
    _root_.Topology.IsEmbedding middleBandInclusion :=
  _root_.Topology.IsEmbedding.id.prodMap middleBandIntervalInclusion_isEmbedding

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

private theorem range_tube_middleBandInclusion (a : T.Index) :
    Set.range (T.tube a ∘ middleBandInclusion) = T.removedBand a := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨middleBandInclusion z, z.2.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z.1, ⟨z.2.1, hz⟩), ?_⟩
    congr 1

private theorem tube_middleBandInclusion_isOpenEmbedding (a : T.Index)
    (hopen : IsOpen (T.removedBand a)) :
    _root_.Topology.IsOpenEmbedding (T.tube a ∘ middleBandInclusion) :=
  ⟨(T.embedding a).comp middleBandInclusion_isEmbedding,
    (T.range_tube_middleBandInclusion a).symm ▸ hopen⟩

def middleSphereCollar (a : T.Index) (hopen : IsOpen (T.removedBand a)) :
    DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
      (fun y : Sphere 2 => T.tube a (y, (⟨0, by norm_num⟩ : Icc (-2 : ℝ) 2))) :=
  DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar.ofOpenInterval one_pos
    (T.tube a ∘ middleBandInclusion)
    (T.tube_middleBandInclusion_isOpenEmbedding a hopen)
    (by intro y; rfl)

@[simp] theorem middleSphereCollar_zero (a : T.Index) (hopen : IsOpen (T.removedBand a))
    (y : Sphere 2) :
    (T.middleSphereCollar a hopen).toFun (y, 0) = T.tube a (y, (⟨0, by norm_num⟩ : Icc (-2 : ℝ) 2)) :=
  (T.middleSphereCollar a hopen).zero_eq y

theorem middleSphereCollar_range (a : T.Index) (hopen : IsOpen (T.removedBand a)) :
    (T.middleSphereCollar a hopen).range = T.removedBand a := by
  let h : Sphere 2 × ℝ ≃ₜ Sphere 2 × Ioo (-1 : ℝ) 1 :=
    (Homeomorph.refl (Sphere 2)).prodCongr
      (DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar.realHomeomorphIoo 1 one_pos)
  change Set.range ((T.tube a ∘ middleBandInclusion) ∘ h) = _
  rw [h.surjective.range_comp]
  exact T.range_tube_middleBandInclusion a

theorem middleSphereCollar_toFun (a : T.Index) (hopen : IsOpen (T.removedBand a))
    (y : Sphere 2) (t : ℝ) :
    (T.middleSphereCollar a hopen).toFun (y, t) =
      T.tube a (y, ⟨
        (DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar.realHomeomorphIoo
          1 one_pos t : Set.Ioo (-1 : ℝ) 1).1,
        by
          have ht := (DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar.realHomeomorphIoo
            1 one_pos t : Set.Ioo (-1 : ℝ) 1).2
          constructor <;> linarith [ht.1, ht.2]⟩) := rfl

theorem middleSphereCollar_mem_positiveTube (a : T.Index) (hopen : IsOpen (T.removedBand a))
    (y : Sphere 2)
    {t : ℝ} (ht : 0 < t) :
    (T.middleSphereCollar a hopen).toFun (y, t) ∈ T.positiveTube a := by
  let r := DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar.realHomeomorphIoo
    1 one_pos t
  refine ⟨(y, middleBandIntervalInclusion r), ?_, rfl⟩
  exact (DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar.realHomeomorphIoo_pos_iff
    1 one_pos t).mpr ht

theorem middleSphereCollar_mem_negativeTube (a : T.Index) (hopen : IsOpen (T.removedBand a))
    (y : Sphere 2)
    {t : ℝ} (ht : t < 0) :
    (T.middleSphereCollar a hopen).toFun (y, t) ∈ T.negativeTube a := by
  let r := DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar.realHomeomorphIoo
    1 one_pos t
  refine ⟨(y, middleBandIntervalInclusion r), ?_, rfl⟩
  exact (DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar.realHomeomorphIoo_neg_iff
    1 one_pos t).mpr ht

end TubeSystem

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

noncomputable section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)
    (hopen : ∀ a, IsOpen (T.removedBand a))

theorem pairwise_disjoint_middleSphereCollar_range :
    Pairwise fun a b => Disjoint (T.middleSphereCollar a (hopen a)).range
      (T.middleSphereCollar b (hopen b)).range := by
  intro a b hab
  rw [T.middleSphereCollar_range, T.middleSphereCollar_range]
  exact (T.disjoint hab).mono (T.removedBand_subset_range a) (T.removedBand_subset_range b)

theorem middleSphereCollar_zero_range (a : T.Index) :
    Set.range (fun y : Sphere 2 => (T.middleSphereCollar a (hopen a)).toFun (y, 0)) =
      T.middleSphere a := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    dsimp only
    rw [T.middleSphereCollar_zero]
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.1, ?_⟩
    dsimp only
    rw [T.middleSphereCollar_zero]
    apply congrArg (T.tube a)
    exact Prod.ext rfl (Subtype.ext hz.symm)

theorem puncturedCore_eq_compl_iUnion_middleSphereCollar_zero_range :
    T.puncturedCore =
      (⋃ a, Set.range (fun y : Sphere 2 => (T.middleSphereCollar a (hopen a)).toFun (y, 0)))ᶜ := by
  simp_rw [T.middleSphereCollar_zero_range]
  rfl

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TubeSystem

end

noncomputable section

open Set
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
namespace TubeSystem
variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

theorem isConnected_positiveTube (a : T.Index) : IsConnected (T.positiveTube a) := by
  let f : Sphere 2 × Ioc (0 : ℝ) 2 → M := fun z =>
    T.tube a (z.1, ⟨z.2.1, by
      exact ⟨by linarith [z.2.2.1], z.2.2.2⟩⟩)
  have hi : ConnectedSpace (Ioc (0 : ℝ) 2) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioc (by norm_num))
  have hs : ConnectedSpace (Sphere 2) := inferInstanceAs
    (ConnectedSpace DifferentialGeometry.Topology.SphereTwo)
  have hf : Continuous f := by
    apply (T.tube a).continuous.comp
    exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hrange : Set.range f = T.positiveTube a := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, z.2.2.1, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z.1, ⟨z.2.1, hz, z.2.2.2⟩), rfl⟩
  rw [← hrange]
  exact isConnected_range hf

theorem isConnected_negativeTube (a : T.Index) : IsConnected (T.negativeTube a) := by
  let f : Sphere 2 × Ico (-2 : ℝ) 0 → M := fun z =>
    T.tube a (z.1, ⟨z.2.1, by
      exact ⟨z.2.2.1, by linarith [z.2.2.2]⟩⟩)
  have hi : ConnectedSpace (Ico (-2 : ℝ) 0) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ico (by norm_num))
  have hs : ConnectedSpace (Sphere 2) := inferInstanceAs
    (ConnectedSpace DifferentialGeometry.Topology.SphereTwo)
  have hf : Continuous f := by
    apply (T.tube a).continuous.comp
    exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hrange : Set.range f = T.negativeTube a := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, z.2.2.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z.1, ⟨z.2.1, z.2.2.1, hz⟩), rfl⟩
  rw [← hrange]
  exact isConnected_range hf
end TubeSystem
end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

noncomputable section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

private theorem middleSphereCollar_complement (a : T.Index) (hopen : IsOpen (T.removedBand a)) :
    (T.middleSphereCollar a hopen).complement = (T.middleSphere a)ᶜ := by
  change (Set.range (fun y : Sphere 2 => T.tube a (y, middleLevel)))ᶜ = _
  rw [show (fun y : Sphere 2 => T.tube a (y, middleLevel)) =
    (fun y : Sphere 2 => T.tube a (middleSphereSlice y)) from rfl,
    T.range_tube_middleSphereSlice]

def middleSphereSides [T2Space M] [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]
    (a : T.Index) (hopen : IsOpen (T.removedBand a)) :
    T.MiddleSphereSides a := by
  let h := T.middleSphereCollar a hopen
  let : ConnectedSpace (Sphere 2) :=
    inferInstanceAs (ConnectedSpace DifferentialGeometry.Topology.SphereTwo)
  let y : Sphere 2 := DifferentialGeometry.Topology.sphereTwoNorth
  refine
    { A := h.positiveSide
      B := h.negativeSide
      isOpen_A := h.isOpen_positiveSide
      isOpen_B := h.isOpen_negativeSide
      disjoint := h.disjoint_negativeSide_positiveSide.symm
      union_eq := ?_
      positiveTube_subset := ?_
      negativeTube_subset := ?_ }
  · rw [Set.union_comm, ← h.complement_eq_negativeSide_union_positiveSide]
    exact T.middleSphereCollar_complement a hopen
  · have hsub : T.positiveTube a ⊆ h.positiveSide ∪ h.negativeSide := by
      rw [Set.union_comm, ← h.complement_eq_negativeSide_union_positiveSide,
        T.middleSphereCollar_complement]
      intro x hx hm
      exact (T.mem_puncturedCore_iff x).mp
        (T.positiveTube_subset_puncturedCore a hx) a hm
    exact (T.isConnected_positiveTube a).isPreconnected.subset_left_of_subset_union
      h.isOpen_positiveSide h.isOpen_negativeSide h.disjoint_negativeSide_positiveSide.symm
      hsub ⟨h.toFun (y, 1), T.middleSphereCollar_mem_positiveTube a hopen y (by norm_num),
        h.toFun_mem_positiveSide_of_pos y (by norm_num)⟩
  · have hsub : T.negativeTube a ⊆ h.positiveSide ∪ h.negativeSide := by
      rw [Set.union_comm, ← h.complement_eq_negativeSide_union_positiveSide,
        T.middleSphereCollar_complement]
      intro x hx hm
      exact (T.mem_puncturedCore_iff x).mp
        (T.negativeTube_subset_puncturedCore a hx) a hm
    exact (T.isConnected_negativeTube a).isPreconnected.subset_right_of_subset_union
      h.isOpen_positiveSide h.isOpen_negativeSide h.disjoint_negativeSide_positiveSide.symm
      hsub ⟨h.toFun (y, -1), T.middleSphereCollar_mem_negativeTube a hopen y (by norm_num),
        h.toFun_mem_negativeSide_of_neg y (by norm_num)⟩

theorem middleSphereSeparation_of_isOpen_removedBand
    [T2Space M] [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]
    (hopen : ∀ a, IsOpen (T.removedBand a)) : T.middleSphereSeparation :=
  fun a => ⟨T.middleSphereSides a (hopen a)⟩

end TubeSystem

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

noncomputable section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TubeSystem

variable {M : Type*} [TopologicalSpace M] [T2Space M]
    [LocallyPathConnectedSpace M] [SimplyConnectedSpace M] (T : TubeSystem M)

theorem simplyConnectedSpace_connectedComponentIn_puncturedCore
    (hopen : ∀ a, IsOpen (T.removedBand a))
    {x : M} (hx : x ∈ T.puncturedCore) :
    SimplyConnectedSpace ↥(connectedComponentIn T.puncturedCore x) := by
  let _ : SimplyConnectedSpace (Sphere 2) :=
    DifferentialGeometry.Topology.sphereTwoSimplyConnectedSpace
  have heq := T.puncturedCore_eq_compl_iUnion_middleSphereCollar_zero_range hopen
  simp only [T.middleSphereCollar_zero] at heq
  rw [heq] at hx ⊢
  exact DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar.simplyConnectedSpace_connectedComponentIn_compl_iUnion
    (fun a => T.middleSphereCollar a (hopen a))
    (T.pairwise_disjoint_middleSphereCollar_range hopen) hx

theorem componentwiseSimplyConnected_of_isOpen_removedBand
    (hopen : ∀ a, IsOpen (T.removedBand a)) :
    T.componentwiseSimplyConnected := by
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hset : {y : ↥T.puncturedCore | ConnectedComponents.mk y = ConnectedComponents.mk x} =
      connectedComponent x := connectedComponents_preimage_singleton
  change SimplyConnectedSpace {y : ↥T.puncturedCore |
    ConnectedComponents.mk y = ConnectedComponents.mk x}
  rw [hset]
  exact (DifferentialGeometry.Topology.simplyConnectedSpace_connectedComponentIn_iff x.2).mp
    (T.simplyConnectedSpace_connectedComponentIn_puncturedCore hopen x.2)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TubeSystem

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TubePuncturedCore.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCoreSimplyConnected.lean ======
section


noncomputable section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

def tubeComponent (a : T.Index) : ConnectedComponents M :=
  ConnectedComponents.mk (T.tube a (DifferentialGeometry.Topology.sphereTwoNorth, ⟨0, by norm_num⟩))

theorem mk_tube_eq_tubeComponent (a : T.Index) (z : TubeDomain) :
    ConnectedComponents.mk (T.tube a z) = T.tubeComponent a := by
  let : ConnectedSpace (Sphere 2) :=
    inferInstanceAs (ConnectedSpace DifferentialGeometry.Topology.SphereTwo)
  let : ConnectedSpace (Icc (-2 : ℝ) 2) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  change ConnectedComponents.mk (T.tube a z) =
    ConnectedComponents.mk (T.tube a (DifferentialGeometry.Topology.sphereTwoNorth, ⟨0, by norm_num⟩))
  apply ConnectedComponents.coe_eq_coe'.mpr
  exact (isPreconnected_range (T.tube a).continuous).subset_connectedComponent
    (Set.mem_range_self (DifferentialGeometry.Topology.sphereTwoNorth, ⟨0, by norm_num⟩)) (Set.mem_range_self z)

def component (p : ConnectedComponents M) : TubeSystem (ComponentCarrier p) where
  Index := {a : T.Index // T.tubeComponent a = p}
  finiteIndex := by
    letI : Finite {a : T.Index // T.tubeComponent a = p} :=
      Finite.of_injective (f := (fun a : {a : T.Index // T.tubeComponent a = p} => a.1))
        Subtype.val_injective
    exact Fintype.ofFinite _
  tube a :=
    ⟨fun z => ⟨T.tube a.1 z, (T.mk_tube_eq_tubeComponent a.1 z).trans a.2⟩,
      (T.tube a.1).continuous.subtype_mk _⟩
  embedding a := by
    apply _root_.Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    exact T.embedding a.1
  disjoint := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro x ⟨z, rfl⟩ ⟨w, hw⟩
    exact Set.disjoint_left.mp (T.disjoint (Subtype.val_injective.ne hab))
      (Set.mem_range_self z) ⟨w, congrArg Subtype.val hw⟩

@[simp] theorem component_tube_val (p : ConnectedComponents M) (a : (T.component p).Index)
    (z : TubeDomain) : ((T.component p).tube a z).1 = T.tube a.1 z := rfl

theorem tubeComponent_eq_of_mem_range (p : ConnectedComponents M) {a : T.Index}
    {x : M} (hx : ConnectedComponents.mk x = p) (ha : x ∈ Set.range (T.tube a)) :
    T.tubeComponent a = p := by
  obtain ⟨z, rfl⟩ := ha
  exact (T.mk_tube_eq_tubeComponent a z).symm.trans hx

@[simp] theorem mem_component_middleSphere (p : ConnectedComponents M)
    (a : (T.component p).Index) (x : ComponentCarrier p) :
    x ∈ (T.component p).middleSphere a ↔ x.1 ∈ T.middleSphere a.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, heq⟩
    exact ⟨z, hz, Subtype.ext heq⟩

@[simp] theorem mem_component_removedBand (p : ConnectedComponents M)
    (a : (T.component p).Index) (x : ComponentCarrier p) :
    x ∈ (T.component p).removedBand a ↔ x.1 ∈ T.removedBand a.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, heq⟩
    exact ⟨z, hz, Subtype.ext heq⟩

@[simp] theorem mem_component_positiveTube (p : ConnectedComponents M)
    (a : (T.component p).Index) (x : ComponentCarrier p) :
    x ∈ (T.component p).positiveTube a ↔ x.1 ∈ T.positiveTube a.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, heq⟩
    exact ⟨z, hz, Subtype.ext heq⟩

@[simp] theorem mem_component_negativeTube (p : ConnectedComponents M)
    (a : (T.component p).Index) (x : ComponentCarrier p) :
    x ∈ (T.component p).negativeTube a ↔ x.1 ∈ T.negativeTube a.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, heq⟩
    exact ⟨z, hz, Subtype.ext heq⟩

@[simp] theorem mem_component_puncturedCore (p : ConnectedComponents M)
    (x : ComponentCarrier p) :
    x ∈ (T.component p).puncturedCore ↔ x.1 ∈ T.puncturedCore := by
  rw [(T.component p).mem_puncturedCore_iff, T.mem_puncturedCore_iff]
  constructor
  · intro hx a ha
    let b : (T.component p).Index :=
      ⟨a, T.tubeComponent_eq_of_mem_range p x.2 (T.middleSphere_subset_range a ha)⟩
    exact hx b ((T.mem_component_middleSphere p b x).mpr ha)
  · intro hx a ha
    exact hx a.1 ((T.mem_component_middleSphere p a x).mp ha)

end TubeSystem

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

noncomputable section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem component_removedBand_isOpen (p : ConnectedComponents P.Carrier)
    (a : (E.trace.tubes.component p).Index) :
    IsOpen ((E.trace.tubes.component p).removedBand a) := by
  have heq : (E.trace.tubes.component p).removedBand a =
      Subtype.val ⁻¹' E.trace.tubes.removedBand a.1 := by
    ext x
    exact E.trace.tubes.mem_component_removedBand p a x
  rw [heq]
  exact (E.removedBand_isOpen a.1).preimage continuous_subtype_val

theorem component_middleSphereSeparation (p : ConnectedComponents P.Carrier)
    [SimplyConnectedSpace (P.component p).Carrier] :
    (E.trace.tubes.component p).middleSphereSeparation := by
  let : SimplyConnectedSpace (ComponentCarrier p) :=
    inferInstanceAs (SimplyConnectedSpace (P.component p).Carrier)
  let : LocallyPathConnectedSpace (ComponentCarrier p) :=
    ChartedSpace.locallyPathConnectedSpace ThreeSpace (P.component p).Carrier
  exact (E.trace.tubes.component p).middleSphereSeparation_of_isOpen_removedBand
    (E.component_removedBand_isOpen p)

theorem parent_middleSphereSeparation (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    (E.trace.tubes.component (E.childParent c)).middleSphereSeparation :=
  E.component_middleSphereSeparation (E.childParent c)

theorem tubeComponent_eq_childParent_of_childCapBoundary (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) :
    E.trace.tubes.tubeComponent b.1.1 = E.childParent c := by
  let y : Sphere 2 := DifferentialGeometry.Topology.sphereTwoNorth
  have hb := E.childCore_mem_parent c ⟨E.trace.tubes.coreBoundarySphere b.1 y, b.2 y⟩
  exact E.trace.tubes.tubeComponent_eq_of_mem_range (E.childParent c) hb
    ⟨(y, TubeSystem.boundaryLevel b.1.2), rfl⟩

end SmoothCutCapTransition

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition

universe u

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem component_tubes_componentwiseSimplyConnected
    (p : ConnectedComponents P.Carrier)
    [SimplyConnectedSpace (P.component p).Carrier] :
    (E.trace.tubes.component p).componentwiseSimplyConnected := by
  let _ : SimplyConnectedSpace (ComponentCarrier p) :=
    inferInstanceAs (SimplyConnectedSpace (P.component p).Carrier)
  let _ : LocallyPathConnectedSpace (ComponentCarrier p) :=
    ChartedSpace.locallyPathConnectedSpace ThreeSpace (P.component p).Carrier
  exact (E.trace.tubes.component p).componentwiseSimplyConnected_of_isOpen_removedBand
    (E.component_removedBand_isOpen p)

theorem parent_tubes_componentwiseSimplyConnected
    (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    (E.trace.tubes.component (E.childParent c)).componentwiseSimplyConnected :=
  E.component_tubes_componentwiseSimplyConnected (E.childParent c)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition

end

noncomputable section

open Set
open scoped unitInterval

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

theorem mk_coreFun (s : I) (x : M) :
    ConnectedComponents.mk (T.coreFun (s, x)) = ConnectedComponents.mk x := by
  classical
  by_cases hx : ∃ a, x ∈ T.removedBand a
  · obtain ⟨a, ha⟩ := hx
    rw [T.coreFun_eq_of_mem_removedBand (p := (s, x)) ha]
    exact (T.mk_tube_eq_tubeComponent a _).trans
      (T.tubeComponent_eq_of_mem_range (ConnectedComponents.mk x) rfl
        (T.removedBand_subset_range a ha))
  · rw [T.coreFun_eq_self_of_not_mem (p := (s, x)) (fun a ha => hx ⟨a, ha⟩)]

end TubeSystem

namespace SmoothCutCapTransition

universe u

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem puncturedCoreComponent_mem_parent (c : ConnectedComponents Q.Carrier)
    (x : E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) :
    ConnectedComponents.mk (x.1.1 : P.Carrier) = E.childParent c := by
  let y : E.ChildCore c :=
    ⟨⟨E.trace.tubes.coreFun ((1 : I), x.1.1),
      E.trace.tubes.coreFun_mem_core (p := ((1 : I), (x.1 : P.Carrier))) x.1.2⟩, x.2⟩
  exact (E.trace.tubes.mk_coreFun 1 x.1.1).symm.trans (E.childCore_mem_parent c y)

def puncturedCoreComponentIntoParent (c : ConnectedComponents Q.Carrier) :
    C(E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c),
      (E.trace.tubes.component (E.childParent c)).puncturedCore) :=
  ⟨fun x =>
    ⟨⟨x.1.1, E.puncturedCoreComponent_mem_parent c x⟩,
      (E.trace.tubes.mem_component_puncturedCore (E.childParent c) _).mpr x.1.2⟩,
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩

@[simp] theorem puncturedCoreComponentIntoParent_val (c : ConnectedComponents Q.Carrier)
    (x : E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) :
    ((E.puncturedCoreComponentIntoParent c x).1.1 : P.Carrier) = x.1.1 := rfl

end SmoothCutCapTransition

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

noncomputable section
open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
universe u
namespace SmoothCutCapTransition
variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

private def parentPuncturedCoreInclusion (c : ConnectedComponents Q.Carrier) :
    C((E.trace.tubes.component (E.childParent c)).puncturedCore, E.trace.tubes.puncturedCore) :=
  ⟨fun y => ⟨y.1.1,
    (E.trace.tubes.mem_component_puncturedCore (E.childParent c) y.1).mp y.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private theorem puncturedCoreComponent_connected (c : ConnectedComponents Q.Carrier) :
    ConnectedSpace (E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) := by
  let : LocallyConnectedSpace E.trace.tubes.core := E.core_locallyConnected
  obtain ⟨u, hu⟩ := E.trace.tubes.puncturedCoreComponent_eq_connectedComponent
    (fun a => E.tube_smooth a) (E.childCoreComponent c)
  exact isConnected_iff_connectedSpace.mp (hu ▸ isConnected_connectedComponent)

private theorem mem_source_of_mem_target_component (c : ConnectedComponents Q.Carrier)
    (x : E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c))
    (y : (E.trace.tubes.component (E.childParent c)).puncturedCore)
    (hy : ConnectedComponents.mk y = ConnectedComponents.mk (E.puncturedCoreComponentIntoParent c x)) :
    E.parentPuncturedCoreInclusion c y ∈
      E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c) := by
  let : LocallyConnectedSpace E.trace.tubes.core := E.core_locallyConnected
  obtain ⟨u, hu⟩ := E.trace.tubes.puncturedCoreComponent_eq_connectedComponent
    (fun a => E.tube_smooth a) (E.childCoreComponent c)
  have hmap := congrArg (E.parentPuncturedCoreInclusion c).continuous.connectedComponentsMap hy
  have hmap' : ConnectedComponents.mk (E.parentPuncturedCoreInclusion c y) =
      ConnectedComponents.mk x.1 := by
    simpa only [Continuous.connectedComponentsMap_mk, parentPuncturedCoreInclusion,
      puncturedCoreComponentIntoParent, ContinuousMap.coe_mk] using hmap
  rw [hu]
  have hx : x.1 ∈ connectedComponent u := hu ▸ x.2
  exact ConnectedComponents.coe_eq_coe'.mp
    (hmap'.trans (ConnectedComponents.coe_eq_coe'.mpr hx))

def puncturedCoreComponentHomeomorphParentComponent (c : ConnectedComponents Q.Carrier)
    (x : E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) :
    E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c) ≃ₜ
      ComponentCarrier (ConnectedComponents.mk (E.puncturedCoreComponentIntoParent c x)) := by
  let : ConnectedSpace (E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) :=
    E.puncturedCoreComponent_connected c
  have hmk (z : E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) :
      ConnectedComponents.mk (E.puncturedCoreComponentIntoParent c z) =
        ConnectedComponents.mk (E.puncturedCoreComponentIntoParent c x) := by
    have hz : ConnectedComponents.mk z = ConnectedComponents.mk x := Subsingleton.elim _ _
    simpa only [Continuous.connectedComponentsMap_mk] using
      congrArg (E.puncturedCoreComponentIntoParent c).continuous.connectedComponentsMap hz
  exact
    { toFun := fun z => ⟨E.puncturedCoreComponentIntoParent c z, hmk z⟩
      invFun := fun y => ⟨E.parentPuncturedCoreInclusion c y.1,
        E.mem_source_of_mem_target_component c x y.1 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (E.puncturedCoreComponentIntoParent c).continuous.subtype_mk _
      continuous_invFun := ((E.parentPuncturedCoreInclusion c).continuous.comp
        continuous_subtype_val).subtype_mk _ }

theorem simplyConnectedSpace_puncturedCoreComponent_of_parent_componentwiseSimplyConnected
    (c : ConnectedComponents Q.Carrier)
    (h : (E.trace.tubes.component (E.childParent c)).componentwiseSimplyConnected) :
    SimplyConnectedSpace (E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) := by
  let : ConnectedSpace (E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) :=
    E.puncturedCoreComponent_connected c
  let x : E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c) := Classical.choice inferInstance
  let := h (ConnectedComponents.mk (E.puncturedCoreComponentIntoParent c x))
  exact (E.puncturedCoreComponentHomeomorphParentComponent c x).toHomotopyEquiv.simplyConnectedSpace

end SmoothCutCapTransition
end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition

universe u

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem simplyConnectedSpace_puncturedCoreComponent_of_parent_simplyConnected
    (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    SimplyConnectedSpace (E.trace.tubes.puncturedCoreComponent (E.childCoreComponent c)) :=
  E.simplyConnectedSpace_puncturedCoreComponent_of_parent_componentwiseSimplyConnected c
    (E.parent_tubes_componentwiseSimplyConnected c)

theorem simplyConnectedSpace_childCore_of_parent_simplyConnected
    (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    SimplyConnectedSpace (E.ChildCore c) :=
  E.simplyConnectedSpace_childCore_of_puncturedCoreComponent c
    (E.simplyConnectedSpace_puncturedCoreComponent_of_parent_simplyConnected c)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildCoreSimplyConnected.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildSimplyConnected.lean ======
section


noncomputable section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem child_simplyConnected_of_childCore_simplyConnected
    (c : ConnectedComponents Q.Carrier) [SimplyConnectedSpace (E.ChildCore c)] :
    SimplyConnectedSpace (Q.component c).Carrier := by
  let r : ℝ := 1 / 2
  have hr : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  let : SimplyConnectedSpace (E.childCoreNeighborhood c r) :=
    E.simplyConnectedSpace_childCoreNeighborhood c hr hr1
  let : ∀ b : E.ChildCapBoundary c, SimplyConnectedSpace (E.childCapInterior c b) :=
    fun b => E.simplyConnectedSpace_childCapInterior c b
  let : ∀ b : E.ChildCapBoundary c,
      SimplyConnectedSpace ↥(E.childCoreNeighborhood c r ∩ E.childCapInterior c b) :=
    fun b => E.simplyConnectedSpace_childCoreNeighborhood_inter_childCapInterior c b hr1
  exact child_simplyConnected_of_starCover E c (E.childCoreNeighborhood c r)
    (E.childCapInterior c) (E.isOpen_childCoreNeighborhood c r)
    (E.isOpen_childCapInterior c)
    (E.childCoreNeighborhood_union_iUnion_childCapInterior c hr1)
    (E.pairwise_disjoint_childCapInterior c)

theorem child_simplyConnected (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    SimplyConnectedSpace (Q.component c).Carrier := by
  let : SimplyConnectedSpace (E.ChildCore c) :=
    E.simplyConnectedSpace_childCore_of_parent_simplyConnected c
  exact E.child_simplyConnected_of_childCore_simplyConnected c

include E in
theorem capped_children_simply_connected
    (hSC : ∀ p : ConnectedComponents P.Carrier,
      SimplyConnectedSpace (P.component p).Carrier) :
    ∀ c : ConnectedComponents Q.Carrier, SimplyConnectedSpace (Q.component c).Carrier := by
  intro c
  let := hSC (E.childParent c)
  exact E.child_simplyConnected c

end SmoothCutCapTransition

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildSimplyConnected.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Ancestry.lean ======
section




noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem rfs_simply_connected_history (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier) :
    ∀ j : Fin (H.eventCount + 1), ∀ c : ConnectedComponents (H.stage j).Carrier,
      SimplyConnectedSpace ((H.stage j).component c).Carrier := by
  intro j
  induction j using Fin.induction with
  | zero => exact h0
  | succ j ih =>
    intro c
    let := ih ((H.event j).transition.childParent c)
    exact (H.event j).transition.child_simplyConnected c

theorem rfs_finite_ancestry (H : ObservedHistory.{u}) (parameters : CutoffParameters)
    (cutoff : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters)
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    let chain := finiteAncestorChain H terminal
    let hSC := rfs_simply_connected_history H h0
    (∀ j : Fin (H.eventCount + 1),
      let P := (H.stage j).component (chain.component j)
      letI : ConnectedSpace P.Carrier := (H.stage j).component_connected (chain.component j)
      letI : SimplyConnectedSpace P.Carrier := hSC j (chain.component j)
      ∀ q : P.Carrier,
        Function.Injective (fun z : ℤ => positiveHomotopyClass P.orientation q ^ z) ∧
        positiveFreeContractibleClass P.orientation ≠ FreeHomotopyClass.mk
          (ContinuousMap.const (Sphere 2)
            (⟨constantLoops q, isContractibleLoop_constant q⟩ : ContractibleContinuousLoop P.Carrier))) ∧
    (∀ j : Fin H.eventCount,
      let G := cutoff j
      let child := chain.component j.succ
      let P := G.Parent child
      let Q := G.Child child
      letI : ConnectedSpace P.Carrier := (H.stage j.castSucc).component_connected
        ((H.event j).transition.childParent child)
      letI : ConnectedSpace Q.Carrier := (H.stage j.succ).component_connected child
      letI : SimplyConnectedSpace P.Carrier := hSC j.castSucc ((H.event j).transition.childParent child)
      letI : SimplyConnectedSpace Q.Carrier := hSC j.succ child
      ∃ K : G.ComparisonSupport child,
        (∀ p : P.Carrier, basedHomotopyMap K.canonicalWholeParentMap p
          (positiveHomotopyClass P.orientation p) =
            positiveHomotopyClass Q.orientation (K.canonicalWholeParentMap p)) ∧
        FreeHomotopyClass.map (contractibleLoopPostcompose K.canonicalWholeParentMap)
          (positiveFreeContractibleClass P.orientation) = positiveFreeContractibleClass Q.orientation) := by
  let chain := finiteAncestorChain H terminal
  let hSC := rfs_simply_connected_history H h0
  constructor
  · intro j
    let P := (H.stage j).component (chain.component j)
    let : ConnectedSpace P.Carrier := (H.stage j).component_connected (chain.component j)
    let : SimplyConnectedSpace P.Carrier := hSC j (chain.component j)
    dsimp only
    intro q
    exact ⟨positiveHomotopyClass_infiniteOrder P.orientation q,
      positiveFreeContractibleClass_nontrivial P.orientation q⟩
  · intro j
    let G := cutoff j
    let child := chain.component j.succ
    let P := G.Parent child
    let Q := G.Child child
    let : ConnectedSpace P.Carrier := (H.stage j.castSucc).component_connected
      ((H.event j).transition.childParent child)
    let : ConnectedSpace Q.Carrier := (H.stage j.succ).component_connected child
    let : SimplyConnectedSpace P.Carrier := hSC j.castSucc ((H.event j).transition.childParent child)
    let : SimplyConnectedSpace Q.Carrier := hSC j.succ child
    obtain ⟨K⟩ := G.rfs_comparison_support child
    have hd : orientedDegree P.orientation Q.orientation K.canonicalWholeParentMap = 1 := by
      apply (orientedDegree_eq_iff P.orientation Q.orientation K.canonicalWholeParentMap 1).mpr
      simpa only [one_smul] using K.rfs_collapse_degree.2.2.2.1
    refine ⟨K, ?_, positiveFreeContractibleClass_natural P.orientation Q.orientation
      K.canonicalWholeParentMap hd⟩
    intro p
    simpa only [hd, zpow_one] using
      rfs_degree_class_transport P.orientation Q.orientation K.canonicalWholeParentMap p

structure AncestorRestrictionData (short long : ObservedHistory.{u}) where
  count_le : short.eventCount ≤ long.eventCount
  stage_eq : ∀ j : Fin (short.eventCount + 1), short.stage j =
    long.stage (Fin.castLE (Nat.add_le_add_right count_le 1) j)
  discarded_eq : ∀ j : Fin short.eventCount, (short.event j).discarded =
    (long.event (Fin.castLE count_le j)).discarded
  capped_eq : ∀ j : Fin short.eventCount, (short.event j).capped =
    (long.event (Fin.castLE count_le j)).capped
  transition_eq : ∀ j : Fin short.eventCount,
    HEq (short.event j).transition (long.event (Fin.castLE count_le j)).transition

namespace AncestorRestrictionData

variable {short long : ObservedHistory.{u}} (R : AncestorRestrictionData short long)


def componentToLong (j : Fin (short.eventCount + 1)) :
    ConnectedComponents (short.stage j).Carrier →
      ConnectedComponents (long.stage (Fin.castLE (Nat.add_le_add_right R.count_le 1) j)).Carrier :=
  fun c => (R.stage_eq j) ▸ c

private theorem componentToLong_parent (j : Fin short.eventCount)
    (c : ConnectedComponents (short.stage j.succ).Carrier) :
    R.componentToLong j.castSucc ((short.event j).transition.childParent c) =
      (long.event (Fin.castLE R.count_le j)).transition.childParent
        (R.componentToLong j.succ c) :=
  SmoothCutCapTransition.childParent_congr (short.event j).transition
    (long.event (Fin.castLE R.count_le j)).transition
    (R.stage_eq j.castSucc) (R.stage_eq j.succ) (R.discarded_eq j) (R.capped_eq j)
    (R.transition_eq j) c

theorem rfs_finite_ancestry_restrict
    (terminal : ConnectedComponents (long.stage (Fin.last long.eventCount)).Carrier)
    (earlier : ConnectedComponents (short.stage (Fin.last short.eventCount)).Carrier)
    (hearlier : R.componentToLong (Fin.last short.eventCount) earlier =
      (finiteAncestorChain long terminal).component
        (Fin.castLE (Nat.add_le_add_right R.count_le 1) (Fin.last short.eventCount))) :
    ∀ j : Fin (short.eventCount + 1), R.componentToLong j
      ((finiteAncestorChain short earlier).component j) =
        (finiteAncestorChain long terminal).component
          (Fin.castLE (Nat.add_le_add_right R.count_le 1) j) := by
  intro j
  induction j using Fin.reverseInduction with
  | last =>
    rw [(finiteAncestorChain short earlier).terminal_eq]
    exact hearlier
  | cast j ih =>
    rw [(finiteAncestorChain short earlier).parent_eq, componentToLong_parent R j, ih]
    exact ((finiteAncestorChain long terminal).parent_eq (Fin.castLE R.count_le j)).symm

end AncestorRestrictionData

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Ancestry.lean ======
