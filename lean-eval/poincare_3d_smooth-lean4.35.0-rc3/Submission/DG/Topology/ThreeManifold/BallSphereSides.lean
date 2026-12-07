-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/SphereBoundaryDomain.lean, DifferentialGeometry/Topology/ThreeManifold/BallSphereSides.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Embedding.LocalSeparation
import Submission.DG.Topology.Connected.OpenPartition
import Submission.DG.Topology.Connected.Frontier
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Boundary
import Submission.DG.Topology.OpenPartialHomeomorph.Images
import Submission.DG.Topology.Manifold.PartialChartEmbedding
import Submission.DG.Topology.Embedding.Sphere

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereBoundaryDomain.lean ======
section


noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [PreconnectedSpace M] [T2Space M]

theorem isConnected_interior_and_compl_of_sphere_boundary
    {K : Set M} (hK : IsClosed K) (hne : (interior K).Nonempty)
    (e : S2 → M) (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hfront : frontier K = range e) :
    IsConnected (interior K) ∧ IsConnected Kᶜ := by
  let _ : ConnectedSpace S2 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : E3) zero_le_one)
  have hout : Kᶜ.Nonempty := by
    by_contra h
    have hKU : K = univ := eq_univ_of_forall fun x => by
      by_contra hx
      exact h ⟨x, hx⟩
    have hfne : (frontier K).Nonempty := hfront.symm ▸ range_nonempty e
    simp only [hKU, frontier_univ, Set.not_nonempty_empty] at hfne
  have hcover : interior K ∪ Kᶜ = (frontier K)ᶜ := by
    rw [compl_frontier_eq_union_interior, hK.isOpen_compl.interior_eq]
  have hcard : ENat.card (ConnectedComponents ↥(interior K ∪ Kᶜ)) ≤ 2 := by
    rw [hcover, hfront]
    exact he.card_connectedComponents_compl_le_two_of_compact (by simp)
  exact DifferentialGeometry.Topology.isConnected_open_partition_of_card_connectedComponents_le_two
    isOpen_interior hK.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hne hout hcard

omit [ChartedSpace E3 M] [PreconnectedSpace M] [T2Space M] in
theorem subset_or_union_eq_univ_of_frontier_subset_interior
    {A K : Set M} (hA : IsClosed A) (hKcompl : IsPreconnected Kᶜ)
    (hfront : frontier A ⊆ interior K) : A ⊆ K ∨ A ∪ K = univ := by
  have havoid : Kᶜ ⊆ (frontier A)ᶜ :=
    fun _ h hA => h (interior_subset (hfront hA))
  have hcover : Kᶜ ⊆ interior A ∪ Aᶜ := by
    rw [← hA.isOpen_compl.interior_eq, ← compl_frontier_eq_union_interior]
    exact havoid
  rcases hKcompl.subset_or_subset isOpen_interior hA.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover with hin | hout
  · right
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ K
    · exact Or.inr hx
    · exact Or.inl (interior_subset (hin hx))
  · exact Or.inl (fun x hx => by by_contra h; exact hout h hx)

theorem ball_union_eq_univ_of_sphere_boundary_and_point_outside
    {K : Set M} (hK : IsClosed K) (hne : (interior K).Nonempty)
    (e : S2 → M) (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hfrontK : frontier K = range e)
    (B : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞)
    (hB : closedBall (0 : E3) 1 ⊆ B.source)
    (hinside : B '' sphere (0 : E3) 1 ⊆ interior K)
    {y : M} (hy : y ∈ B '' closedBall (0 : E3) 1) (hyK : y ∉ K) :
    B '' closedBall (0 : E3) 1 ∪ K = univ := by
  have hBc : IsClosed (B '' closedBall (0 : E3) 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (B.contMDiffOn_toFun.continuousOn.mono hB)).isClosed
  have hBfront : frontier (B '' closedBall (0 : E3) 1) = B '' sphere (0 : E3) 1 := by
    have h := B.toOpenPartialHomeomorph.image_frontier_of_subset_source hB isClosed_closedBall hBc
    rw [frontier_closedBall _ one_ne_zero] at h
    exact h.symm
  have hconn := (isConnected_interior_and_compl_of_sphere_boundary hK hne e he hfrontK).2
  rcases subset_or_union_eq_univ_of_frontier_subset_interior hBc hconn.isPreconnected
    (hBfront ▸ hinside) with h | h
  · exact (hyK (h hy)).elim
  · exact h

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereBoundaryDomain.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/BallSphereSides.lean ======
section


noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by norm_num [Module.finrank_fin_fun]⟩
private abbrev S2 := sphere (0 : E3) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [PreconnectedSpace M]

theorem eq_ball_or_complement_of_connected_sphere_frontier
    (G : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞)
    (hG : closedBall (0 : E3) 1 ⊆ G.source)
    {C : Set M} (hC : IsOpen C) (hconn : IsConnected C)
    (hfront : frontier C = G '' sphere (0 : E3) 1) :
    C = G '' ball (0 : E3) 1 ∨ C = (G '' closedBall (0 : E3) 1)ᶜ := by
  let K := G '' closedBall (0 : E3) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (G.contMDiffOn_toFun.continuousOn.mono hG)
  have hKi : interior K = G '' ball (0 : E3) 1 := by
    have hh := G.toOpenPartialHomeomorph.image_interior_of_subset_source hG
    change G '' interior (closedBall (0 : E3) 1) = interior K at hh
    rw [interior_closedBall _ one_ne_zero] at hh
    exact hh.symm
  have hKf : frontier K = G '' sphere (0 : E3) 1 := by
    have hh := G.image_frontier_of_isCompact (isCompact_closedBall (0 : E3) 1) hG
    rw [frontier_closedBall _ one_ne_zero] at hh
    exact hh.symm
  let e : S2 → M := G ∘ Subtype.val
  have he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e :=
    DifferentialGeometry.Topology.isSmoothEmbedding_comp_partialDiffeomorph G
      (isSmoothEmbedding_coe_sphere (E := E3) (n := 2))
      (by rw [Subtype.range_val]; exact sphere_subset_closedBall.trans hG)
  have hfr : frontier K = range e := by rw [hKf, range_comp, Subtype.range_val]
  have hi : (interior K).Nonempty := by
    rw [hKi]
    exact (nonempty_ball.mpr zero_lt_one).image G
  have hsides :=
    DifferentialGeometry.Topology.Manifold.isConnected_interior_and_compl_of_sphere_boundary
    hK.isClosed hi e he hfr
  have havoid : Disjoint C (frontier K) := by
    rw [hKf, ← hfront]
    exact disjoint_left.mpr fun x hx hxf => hxf.2 (hC.interior_eq.symm ▸ hx)
  have hcover : C ⊆ interior K ∪ Kᶜ := by
    intro x hx
    have hh : x ∈ (frontier K)ᶜ := fun h => havoid.le_bot ⟨hx, h⟩
    rwa [compl_frontier_eq_union_interior, hK.isClosed.isOpen_compl.interior_eq] at hh
  have hreverse {U : Set M} (hU : IsPreconnected U) (hUK : Disjoint U (frontier K))
      (hCU : C ⊆ U) : U ⊆ C := by
    apply hU.subset_of_closure_inter_subset hC
    · obtain ⟨x, hx⟩ := hconn.nonempty
      exact ⟨x, hCU hx, hx⟩
    · rintro x ⟨hxc, hxU⟩
      by_contra hxn
      have hxf : x ∈ frontier C := ⟨hxc, fun h => hxn (interior_subset h)⟩
      exact hUK.le_bot ⟨hxU, (hfront.trans hKf.symm) ▸ hxf⟩
  rcases hconn.isPreconnected.subset_or_subset isOpen_interior hK.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover with hiC | hoC
  · left
    rw [← hKi]
    exact subset_antisymm hiC (hreverse hsides.1.isPreconnected disjoint_interior_frontier hiC)
  · right
    exact subset_antisymm hoC (hreverse hsides.2.isPreconnected
      (disjoint_compl_left.mono_right hK.isClosed.frontier_subset) hoC)

end DifferentialGeometry.Topology.ThreeManifold
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/BallSphereSides.lean ======
