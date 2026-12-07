-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Peripheral/Components.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.BuildZ
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SeparatorCoreDiskBallSwap
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceFillingGraphExtension
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.ConnectedFrontier

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
section

open Set Topology
variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.isClosed_componentIn, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/Components.lean:10-16, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology | variable {X : Type*} [TopologicalSpace X]
/-- A component of a closed subset is closed in the ambient space. -/
theorem isClosed_componentIn {F : Set X} (hF : IsClosed F) (p : X) :
    IsClosed (connectedComponentIn F p) := by
  by_cases hp : p ∈ F
  · rw [connectedComponentIn_eq_image hp]
    exact hF.isClosedMap_subtype_val _ isClosed_connectedComponent
  · simp only [connectedComponentIn, hp, dite_false, isClosed_empty]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.frontier_componentIn_subset, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/Components.lean:18-32, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology | variable {X : Type*} [TopologicalSpace X]
/-- In a locally connected ambient space, taking a component of a closed set
introduces no new frontier points. -/
theorem frontier_componentIn_subset [LocallyConnectedSpace X]
    {F : Set X} (hF : IsClosed F) (p : X) :
    frontier (connectedComponentIn F p) ⊆ frontier F := by
  intro x hx
  have hxC := (isClosed_componentIn hF p).frontier_subset hx
  refine ⟨hF.closure_eq.symm ▸ connectedComponentIn_subset F p hxC, ?_⟩
  intro hxi
  apply hx.2
  have hsub : connectedComponentIn (interior F) x ⊆ connectedComponentIn F p := by
    rw [connectedComponentIn_eq hxC]
    exact connectedComponentIn_mono x interior_subset
  exact interior_maximal hsub isOpen_interior.connectedComponentIn
    (mem_connectedComponentIn hxi)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.complement_frontier_subset_one, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/Components.lean:34-60, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology | variable {X : Type*} [TopologicalSpace X]
/-- A complementary component of a connected closed set has its frontier on
one of any finite disjoint closed curves covering the original frontier. -/
theorem complement_frontier_subset_one
    [T2Space X] [NormalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {ι : Type*} [Finite ι] (C : ι → Set X) (hC : ∀ i, IsClosed (C i))
    (hdis : Pairwise (fun i j => Disjoint (C i) (C j)))
    {K : Set X} (hK : IsClosed K) (hKc : IsConnected K)
    (hfront : frontier K ⊆ ⋃ i, C i) {p : X} (hp : p ∉ K) :
    ∃ i, frontier (connectedComponentIn Kᶜ p) ⊆ C i := by
  let U := connectedComponentIn Kᶜ p
  have hUfront : frontier U ⊆ frontier K := by
    intro x hx
    exact Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension.mem_frontier_of_component_closure
      hK hx.1 (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ.frontier_component_subset hK p hx)
  have hne : (frontier U).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    rcases frontier_eq_empty_iff.mp he with h | h
    · exact (connectedComponentIn_nonempty_iff.mpr hp).ne_empty h
    · obtain ⟨x, hx⟩ := hKc.nonempty
      have hxu : x ∈ U := h ▸ mem_univ x
      exact connectedComponentIn_subset Kᶜ p hxu hx
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hfront (hUfront hx))
  exact ⟨i, Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorCoreDiskBallSwap.preconnected_subset_one_of_finite_closed_disjoint
    C hC hdis (isPreconnected_frontier_complement_component hK hKc hp)
    (hUfront.trans hfront) i ⟨x, hx, hi⟩⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
