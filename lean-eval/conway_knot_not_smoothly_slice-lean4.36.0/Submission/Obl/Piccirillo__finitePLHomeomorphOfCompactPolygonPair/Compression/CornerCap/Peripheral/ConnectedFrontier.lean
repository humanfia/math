-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Peripheral/ConnectedFrontier.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.BuildZ
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.FullSeparatorProperCrossing

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
section

open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.isPreconnected_frontier_of_connected_complement, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/ConnectedFrontier.lean:7-70, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology
/-- In a simply connected locally path connected normal space, an open connected
set with connected complement has connected frontier (when the frontier is nonempty). -/
theorem isPreconnected_frontier_of_connected_complement
    {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {U : Set X} (hUo : IsOpen U) (hUc : IsConnected U)
    (hUcc : IsConnected Uᶜ) : IsPreconnected (frontier U) := by
  rw [isPreconnected_closed_iff]
  intro A B hA hB hcover hAne hBne
  by_contra hdis
  have hAB : Disjoint (frontier U ∩ A) (frontier U ∩ B) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hdis ⟨x, hx.1, hx.2, hy.2⟩
  obtain ⟨V, W, hVo, hWo, hAV, hBW, hVW⟩ :=
    normal_separation (isClosed_frontier.inter hA) (isClosed_frontier.inter hB) hAB
  let O := (closure U)ᶜ ∪ (V ∪ W)
  have hOo : IsOpen O := isClosed_closure.isOpen_compl.union (hVo.union hWo)
  have hUO : Uᶜ ⊆ O := by
    intro x hx
    by_cases hxc : x ∈ closure U
    · have hxf : x ∈ frontier U := by
        rw [hUo.frontier_eq]
        exact ⟨hxc, hx⟩
      exact Or.inr ((hcover hxf).elim
        (fun ha => Or.inl (hAV ⟨hxf, ha⟩))
        (fun hb => Or.inr (hBW ⟨hxf, hb⟩)))
    · exact Or.inl hxc
  obtain ⟨p, hp⟩ := hUcc.nonempty
  let T := connectedComponentIn O p
  have hTo : IsOpen T := hOo.connectedComponentIn
  have hTc : IsConnected T := isConnected_connectedComponentIn_iff.mpr (hUO hp)
  have hUcT : Uᶜ ⊆ T := hUcc.isPreconnected.subset_connectedComponentIn hp hUO
  have hUT : U ∪ T = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · exact Or.inr (hUcT hx)
  have hc := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.FullSeparatorProperCrossing.isConnected_inter_of_simplyConnected_open_cover
    hUo hTo hUc hTc hUT
  have hsub : U ∩ T ⊆ V ∪ W := by
    intro x hx
    rcases connectedComponentIn_subset O p hx.2 with ho | ho
    · exact (ho (subset_closure hx.1)).elim
    · exact ho
  have hmeet (D : Set X) (hDo : IsOpen D) (hne : (frontier U ∩ D).Nonempty) :
      (U ∩ T ∩ D).Nonempty := by
    obtain ⟨a, haf, haD⟩ := hne
    have haT : a ∈ T := hUcT (by
      change a ∉ U
      simpa only [hUo.interior_eq] using haf.2)
    obtain ⟨x, hxTD, hxU⟩ := mem_closure_iff.mp haf.1 (T ∩ D)
      (hTo.inter hDo) ⟨haT, haD⟩
    exact ⟨x, ⟨hxU, hxTD.1⟩, hxTD.2⟩
  have hVne : (frontier U ∩ V).Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    exact ⟨a, ha.1, hAV ha⟩
  have hWne : (frontier U ∩ W).Nonempty := by
    obtain ⟨b, hb⟩ := hBne
    exact ⟨b, hb.1, hBW hb⟩
  obtain ⟨x, -, hxV, hxW⟩ := hc.isPreconnected V W hVo hWo hsub
    (hmeet V hVo hVne) (hmeet W hWo hWne)
  exact disjoint_left.mp hVW hxV hxW

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.isPreconnected_frontier_complement_component, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/ConnectedFrontier.lean:72-80, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology
/-- Complementary components of a closed connected set have preconnected frontiers. -/
theorem isPreconnected_frontier_complement_component
    {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {K : Set X} (hK : IsClosed K) (hKc : IsConnected K) {p : X} (hp : p ∉ K) :
    IsPreconnected (frontier (connectedComponentIn Kᶜ p)) :=
  isPreconnected_frontier_of_connected_complement hK.isOpen_compl.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr hp)
    (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ.isConnected_compl_component hK hKc p)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
