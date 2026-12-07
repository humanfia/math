-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialCapContact.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialFiniteCapFrontier.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialCapConnectedInterior.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapSlabCapture
import Submission.DG.Topology.OpenPartialHomeomorph.CapFilling
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapCoreSphereFilling
import Submission.DG.Geometry.Neck.SpatialLevelEmbedding
import Submission.DG.Topology.Connected.InteriorUnion
import Submission.DG.Topology.ThreeManifold.BallSphereSides

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialCapContact.lean ======
section


noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
  {eps epsc t : ℝ} {p y : M} {U : Set M}


theorem SpatialNeck.exists_cap_filling_or_containment_of_sphere_subset
    {g : SmoothRiemannianMetric I3 M} (nk : SpatialNeck g eps p)
    {level : ℝ} (hlevel : |level| ≤ 4) (cap : CapCore U)
    (hinside : range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior U)
    {W R : Set M} (hW : closure (interior W) = W)
    (hconn : IsPreconnected (interior W)) (hR : IsClosed R)
    (hfront : frontier W = range (fun z : Sphere 2 => nk.map (z, level)) ∪ R)
    (hdis : Disjoint (range (fun z : Sphere 2 => nk.map (z, level))) R) :
    ∃ K : Set M, IsCompact K ∧ closure (interior K) = K ∧
      frontier K = range (fun z : Sphere 2 => nk.map (z, level)) ∧
      K ⊆ interior U ∧
      (W ⊆ K ∨ K ∩ W = range (fun z : Sphere 2 => nk.map (z, level)) ∧
        closure (interior (W ∪ K)) = W ∪ K ∧ frontier (W ∪ K) = R ∧
        range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior (W ∪ K)) := by
  obtain ⟨K, hcompact, hreg, hfrontK, hKin⟩ :=
    cap.exists_compact_side_of_sphere_embedding (fun z : Sphere 2 => nk.map (z, level))
      (nk.isSmoothEmbedding_level (hlevel.trans_lt
        ((lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith [nk.eps_small])))) hinside
  let A : Cylinder ≃ₜ Cylinder :=
    { toFun := fun z => (z.1, level + z.2)
      invFun := fun z => (z.1, z.2 - level)
      left_inv := by intro z; ext <;> simp
      right_inv := by intro z; ext <;> simp
      continuous_toFun := continuous_fst.prodMk (continuous_const.add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_const) }
  let T := A.transOpenPartialHomeomorph nk.map.toOpenPartialHomeomorph
  have hzero (z : Sphere 2) : T (z, 0) = nk.map (z, level) := by
    change nk.map (z, level + 0) = _
    rw [add_zero]
  have hsrc (z : Sphere 2) : (z, 0) ∈ T.source := by
    change (z, level + 0) ∈ nk.map.source
    rw [add_zero]
    have hlen : (4 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith [nk.eps_small])
    exact nk.domain ⟨mem_univ _, by constructor <;>
      linarith [(abs_le.mp hlevel).1, (abs_le.mp hlevel).2]⟩
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) zero_le_one)
  refine ⟨K, hcompact, hreg, hfrontK, hKin, ?_⟩
  simpa only [hzero] using
    DifferentialGeometry.Topology.subset_or_fill_of_shared_cylinder_boundary T hsrc hW hreg
      hconn hR (by simpa only [hzero] using hfront)
      (by simpa only [hzero] using hfrontK) (by simpa only [hzero] using hdis)

theorem SpatialNeck.exists_cap_filling_or_containment
    (nk : SpatialNeck (S.base.metric t) eps p) (heps : eps ≤ 1 / 8646)
    (q : Sphere 2) {level : ℝ} (hlevel : |level| ≤ 4) (hy : nk.map (q, level) = y)
    (cap : LocalCap S epsc y t U)
    (hdepth : ∀ z ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t y) ≤ metricDistance (S.base.metric t) y z)
    {W R : Set M} (hW : closure (interior W) = W)
    (hconn : IsPreconnected (interior W)) (hR : IsClosed R)
    (hfront : frontier W = range (fun z : Sphere 2 => nk.map (z, level)) ∪ R)
    (hdis : Disjoint (range (fun z : Sphere 2 => nk.map (z, level))) R) :
    ∃ K : Set M, IsCompact K ∧ closure (interior K) = K ∧
      frontier K = range (fun z : Sphere 2 => nk.map (z, level)) ∧
      K ⊆ interior cap.core.carrier ∧
      (W ⊆ K ∨ K ∩ W = range (fun z : Sphere 2 => nk.map (z, level)) ∧
        closure (interior (W ∪ K)) = W ∪ K ∧ frontier (W ∪ K) = R ∧
        range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior (W ∪ K)) := by
  have hcapture := nk.image_slab_subset_cap_core_of_center_in_slab heps q hlevel hy cap hdepth
  exact nk.exists_cap_filling_or_containment_of_sphere_subset hlevel cap.coreModel
    (by
      rintro z ⟨v, rfl⟩
      exact hcapture ⟨(v, level), ⟨mem_univ _, abs_le.mp hlevel⟩, rfl⟩)
    hW hconn hR hfront hdis

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialCapContact.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialFiniteCapFrontier.lean ======
section


noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
  {eps epsc t : ℝ} {y : M} {U : Set M}

theorem exists_cap_move_on_finite_spatial_neck_frontier_of_sphere_subset
    {g : SmoothRiemannianMetric I3 M} {ι : Type*} (alive : Finset ι) (point : ι → M)
    (neck : ∀ i, SpatialNeck g eps (point i)) (level : ι → ℝ)
    (hlevel : ∀ i ∈ alive, |level i| ≤ 4)
    (hdisjoint : (alive : Set ι).Pairwise (fun i j =>
      Disjoint (range (fun q : Sphere 2 => (neck i).map (q, level i)))
        (range (fun q : Sphere 2 => (neck j).map (q, level j)))))
    (i : ι) (hi : i ∈ alive) (cap : CapCore U)
    (hinside : range (fun z : Sphere 2 => (neck i).map (z, level i)) ⊆ interior U)
    {W : Set M} (hcompact : IsCompact W) (hW : closure (interior W) = W)
    (hconn : IsPreconnected (interior W))
    (hfront : frontier W = ⋃ j ∈ alive, range (fun z : Sphere 2 => (neck j).map (z, level j))) :
    ∃ (V K : Set M) (next : Finset ι),
      IsCompact V ∧ closure (interior V) = V ∧ W ⊆ V ∧
      IsCompact K ∧ closure (interior K) = K ∧ K ⊆ interior U ∧
      frontier K = range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
      frontier V = ⋃ j ∈ next, range (fun z : Sphere 2 => (neck j).map (z, level j)) ∧
      next ⊆ alive ∧ next.card ≤ alive.card ∧
      (1 < alive.card → next.card < alive.card) ∧
      ((V = K ∧ next = {i}) ∨
        (V = W ∪ K ∧ (next : Set ι) = (alive : Set ι) \ {i} ∧
          K ∩ W = range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
          range (fun z : Sphere 2 => (neck i).map (z, level i)) ⊆ interior V ∧
          next.card < alive.card)) := by
  classical
  let F (j : ι) := range (fun z : Sphere 2 => (neck j).map (z, level j))
  let R := ⋃ j ∈ alive.erase i, F j
  have hFclosed (j : ι) (hj : j ∈ alive) : IsClosed (F j) := by
    have hlen : (4 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (neck j).eps_pos).mpr (by linarith [(neck j).eps_small])
    apply IsCompact.isClosed
    apply isCompact_range
    exact (neck j).map.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const)
      (fun q => (neck j).domain ⟨mem_univ _, by constructor <;>
        linarith [(abs_le.mp (hlevel j hj)).1, (abs_le.mp (hlevel j hj)).2]⟩)
  have hR : IsClosed R := by
    apply Set.Finite.isClosed_biUnion (alive.erase i).finite_toSet
    intro j hj
    exact hFclosed j (Finset.mem_of_mem_erase hj)
  have hfront' : frontier W = F i ∪ R := by
    rw [hfront]
    ext x
    simp only [F, R, mem_union, mem_iUnion, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, hx⟩
      by_cases hji : j = i
      · subst j; exact Or.inl hx
      · exact Or.inr ⟨j, ⟨hji, hj⟩, hx⟩
    · rintro (hx | ⟨j, hj, hx⟩)
      · exact ⟨i, hi, hx⟩
      · exact ⟨j, hj.2, hx⟩
  have hdis : Disjoint (F i) R := by
    apply disjoint_iUnion_right.mpr
    intro j
    apply disjoint_iUnion_right.mpr
    intro hj
    exact hdisjoint hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  obtain ⟨K, hK, hKr, hKf, hKin, hcases⟩ :=
    (neck i).exists_cap_filling_or_containment_of_sphere_subset (hlevel i hi) cap hinside
      hW hconn hR hfront' hdis
  rcases hcases with hsub | ⟨hinter, hreg, hfrontV, hfill⟩
  · refine ⟨K, K, {i}, hK, hKr, hsub, hK, hKr, hKin, hKf, ?_, ?_, ?_, ?_,
      Or.inl ⟨rfl, rfl⟩⟩
    · simpa using hKf
    · exact Finset.singleton_subset_iff.mpr hi
    · simpa only [Finset.card_singleton] using Finset.one_le_card.mpr ⟨i, hi⟩
    · simpa only [Finset.card_singleton] using fun h : 1 < alive.card => h
  · have hlt : (alive.erase i).card < alive.card := Finset.card_erase_lt_of_mem hi
    refine ⟨W ∪ K, K, alive.erase i, hcompact.union hK, hreg, subset_union_left,
      hK, hKr, hKin, hKf, hfrontV, Finset.erase_subset _ _, hlt.le, fun _ => hlt,
      Or.inr ⟨rfl, by ext j; simp [and_comm], hinter, hfill, hlt⟩⟩

theorem exists_cap_move_on_finite_spatial_neck_frontier
    {ι : Type*} (alive : Finset ι) (point : ι → M)
    (neck : ∀ i, SpatialNeck (S.base.metric t) eps (point i)) (level : ι → ℝ)
    (hlevel : ∀ i ∈ alive, |level i| ≤ 4)
    (hdisjoint : (alive : Set ι).Pairwise (fun i j =>
      Disjoint (range (fun q : Sphere 2 => (neck i).map (q, level i)))
        (range (fun q : Sphere 2 => (neck j).map (q, level j)))))
    (heps : eps ≤ 1 / 8646) (i : ι) (hi : i ∈ alive) (q : Sphere 2)
    (hy : (neck i).map (q, level i) = y)
    (cap : LocalCap S epsc y t U)
    (hdepth : ∀ z ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t y) ≤ metricDistance (S.base.metric t) y z)
    {W : Set M} (hcompact : IsCompact W) (hW : closure (interior W) = W)
    (hconn : IsPreconnected (interior W))
    (hfront : frontier W = ⋃ j ∈ alive, range (fun z : Sphere 2 => (neck j).map (z, level j))) :
    ∃ (V K : Set M) (next : Finset ι),
      IsCompact V ∧ closure (interior V) = V ∧ W ⊆ V ∧
      IsCompact K ∧ closure (interior K) = K ∧ K ⊆ interior cap.core.carrier ∧
      frontier K = range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
      frontier V = ⋃ j ∈ next, range (fun z : Sphere 2 => (neck j).map (z, level j)) ∧
      next ⊆ alive ∧ next.card ≤ alive.card ∧
      (1 < alive.card → next.card < alive.card) ∧
      ((V = K ∧ next = {i}) ∨
        (V = W ∪ K ∧ (next : Set ι) = (alive : Set ι) \ {i} ∧
          K ∩ W = range (fun z : Sphere 2 => (neck i).map (z, level i)) ∧
          range (fun z : Sphere 2 => (neck i).map (z, level i)) ⊆ interior V ∧
          next.card < alive.card)) := by
  exact exists_cap_move_on_finite_spatial_neck_frontier_of_sphere_subset alive point neck level
    hlevel hdisjoint i hi cap.coreModel
    (by
      rintro z ⟨v, rfl⟩
      exact (neck i).image_slab_subset_cap_core_of_center_in_slab heps q (hlevel i hi) hy cap hdepth
        ⟨(v, level i), ⟨mem_univ _, abs_le.mp (hlevel i hi)⟩, rfl⟩)
    hcompact hW hconn hfront

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialFiniteCapFrontier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialCapConnectedInterior.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M]
  {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M}

theorem isConnected_interior_of_compact_regular_neck_boundary
    (nk : SpatialNeck g eps p) {level : ℝ} (hlevel : |level| ≤ 4)
    {K : Set M} (hK : IsCompact K) (hKr : closure (interior K) = K)
    (hfront : frontier K = range (fun z : Sphere 2 => nk.map (z, level))) :
    IsConnected (interior K) := by
  have hnonempty : (interior K).Nonempty := by
    by_contra h
    have hi : interior K = ∅ := not_nonempty_iff_eq_empty.mp h
    have hKe : K = ∅ := by simpa only [hi, closure_empty] using hKr.symm
    have hf := hfront.symm ▸ (mem_range_self nk.center :
      nk.map (nk.center, level) ∈ range (fun z : Sphere 2 => nk.map (z, level)))
    simp only [hKe, frontier_empty, notMem_empty] at hf
  have he := nk.isSmoothEmbedding_level (hlevel.trans_lt
    ((lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith [nk.eps_small])))
  exact (DifferentialGeometry.Topology.Manifold.isConnected_interior_and_compl_of_sphere_boundary
    hK.isClosed hnonempty _ he hfront).1

theorem isConnected_interior_union_of_neck_cap_filling
    (nk : SpatialNeck g eps p) {level : ℝ} (hlevel : |level| ≤ 4)
    {W K : Set M} (hW : closure (interior W) = W)
    (hconn : IsPreconnected (interior W)) (hK : IsCompact K)
    (hKr : closure (interior K) = K)
    (hfront : frontier K = range (fun z : Sphere 2 => nk.map (z, level)))
    (hinter : K ∩ W = range (fun z : Sphere 2 => nk.map (z, level)))
    (hfill : range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior (W ∪ K)) :
    IsConnected (interior (W ∪ K)) := by
  have hkc := isConnected_interior_of_compact_regular_neck_boundary nk hlevel hK hKr hfront
  have hx : nk.map (nk.center, level) ∈ range (fun z : Sphere 2 => nk.map (z, level)) :=
    mem_range_self _
  have hxm := hinter.symm ▸ hx
  exact DifferentialGeometry.Topology.isConnected_interior_union
    (S := W) (T := K) hW.symm.subset hKr.symm.subset hconn hkc.isPreconnected
    ⟨_, ⟨hW.symm ▸ hxm.2, hKr.symm ▸ hxm.1⟩, hfill hx⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialCapConnectedInterior.lean ======
