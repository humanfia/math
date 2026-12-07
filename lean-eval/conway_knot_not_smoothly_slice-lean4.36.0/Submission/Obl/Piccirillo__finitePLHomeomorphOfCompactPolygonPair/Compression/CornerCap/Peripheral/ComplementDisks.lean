-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Peripheral/ComplementDisks.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.BuildZ
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SeparatorCoreDiskBallSwap
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.Components
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.Jordan
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.Region
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.SphericalDisks
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SphericalTopology

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
section

open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.complementRegions, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/ComplementDisks.lean:8-10, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology
/-- The open complementary components, indexed by their underlying sets. -/
def complementRegions {X : Type*} [TopologicalSpace X] (K : Set X) : Set (Set X) :=
  {U | ∃ p ∉ K, U = connectedComponentIn Kᶜ p}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.finite_complement_disks, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/ComplementDisks.lean:12-59, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology
/-- A connected closed subset of a sphere with finitely many circular frontier
carriers has finitely many complementary regions, each a Jordan disk interior. -/
theorem finite_complement_disks
    {X : Type} [TopologicalSpace X] [T2Space X] (e : X ≃ₜ Sphere)
    {ι : Type*} [Finite ι] (c : ι → C(Circle, X))
    (hc : ∀ i, Function.Injective (c i))
    (hdis : Pairwise (fun i j => Disjoint (range (c i)) (range (c j))))
    {K : Set X} (hK : IsClosed K) (hKc : IsConnected K)
    (hfront : frontier K ⊆ ⋃ i, range (c i))
    (habsorb : ∀ i, (range (c i) ∩ K).Nonempty → range (c i) ⊆ K) :
    (complementRegions K).Finite ∧
      ∀ U ∈ complementRegions K, ∃ d : C(Disk, X), Function.Injective d ∧
        range d = closure U ∧ interior (range d) = U ∧
        frontier (range d) ⊆ K ∩ (⋃ i, range (c i)) := by
  classical
  letI : ChartedSpace Plane X := e.symm.chartedSpace
  letI : CompactSpace X := e.symm.compactSpace
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  letI : SimplyConnectedSpace Sphere :=
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SphericalTopology.simplyConnected_sphere
  letI : SimplyConnectedSpace X := e.toHomotopyEquiv.simplyConnectedSpace
  choose d hd hbd hcover hinter using fun i => spherical_circle_disk_pair e (c i) (hc i)
  have hstep (U : Set X) (hU : U ∈ complementRegions K) :
      ∃ i s, U = interior (range (d i s)) ∧ range (c i) ⊆ K := by
    obtain ⟨p, hp, rfl⟩ := hU
    obtain ⟨i, hi⟩ := complement_frontier_subset_one (fun i => range (c i))
      (fun i => (isCompact_range (c i).continuous).isClosed) hdis hK hKc hfront hp
    obtain ⟨x, hxcl, hxK⟩ := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BuildZ.closure_component_inter_nonempty hK hKc.nonempty hp
    have hxf : x ∈ frontier (connectedComponentIn Kᶜ p) := by
      rw [hK.isOpen_compl.connectedComponentIn.frontier_eq]
      exact ⟨hxcl, fun h => connectedComponentIn_subset Kᶜ p h hxK⟩
    have hciK := habsorb i ⟨x, hi hxf, hxK⟩
    obtain ⟨s, hs⟩ := open_eq_disk_interior_of_frontier_subset (d i) (hd i)
      (range (c i)) (hbd i) (hcover i) (hinter i)
      hK.isOpen_compl.connectedComponentIn (isConnected_connectedComponentIn_iff.mpr hp)
      (disjoint_left.mpr fun x hx hxC => connectedComponentIn_subset Kᶜ p hx (hciK hxC)) hi
    exact ⟨i, s, hs, hciK⟩
  constructor
  · apply (finite_range (fun j : ι × Bool => interior (range (d j.1 j.2)))).subset
    intro U hU
    obtain ⟨i, s, hs, -⟩ := hstep U hU
    exact ⟨(i, s), hs.symm⟩
  · intro U hU
    obtain ⟨i, s, hs, hciK⟩ := hstep U hU
    refine ⟨d i s, hd i s, ?_, hs.symm, ?_⟩
    · rw [hs, Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorCoreDiskBallSwap.embedded_complex_disk_regular _ (hd i s)]
    · rw [hbd i s]
      exact fun x hx => ⟨hciK hx, mem_iUnion_of_mem i hx⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
