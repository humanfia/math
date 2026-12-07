-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Peripheral/PeripheralFilling.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceCrossingEmptyBigon
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfacePi1EndomorphismMap
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.ComplementGluing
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
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.fill_circle_of_simplyConnected, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/PeripheralFilling.lean:7-14, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology
/-- Circle maps into a simply connected space have disk extensions with exact values. -/
theorem fill_circle_of_simplyConnected {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] (b : C(Circle, X)) :
    ∃ g : C(Disk, X), ∀ z, g (diskCircle z) = b z := by
  obtain ⟨x, hx⟩ := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCrossingEmptyBigon.circle_nullhomotopic_of_simplyConnected b
  obtain ⟨g, hg, -⟩ := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfacePi1EndomorphismMap.exists_disk_extension_of_nullhomotopic
    (E := ℂ) (1 : Circle) b x hx.symm
  exact ⟨g, hg⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.fill_loop_of_peripheral_fillings, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/PeripheralFilling.lean:16-60, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology
/-- A map on a closed subset of a sphere kills every loop once it fills all
embedded circles on a finite disjoint family covering the frontier. -/
theorem fill_loop_of_peripheral_fillings
    {X Z : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z]
    (e : X ≃ₜ Sphere) {ι : Type*} [Finite ι] (c : ι → C(Circle, X))
    (hc : ∀ i, Function.Injective (c i))
    (hdis : Pairwise (fun i j => Disjoint (range (c i)) (range (c j))))
    {F : Set X} (hF : IsClosed F) (hcF : ∀ i, range (c i) ⊆ F)
    (hfront : frontier F ⊆ ⋃ i, range (c i))
    (f : C(F, Z)) (b : C(Circle, F))
    (hfill : ∀ a : C(Circle, F), Function.Injective a →
      (∀ z, (a z : X) ∈ ⋃ i, range (c i)) →
      ∃ g : C(Disk, Z), ∀ z, g (diskCircle z) = f (a z)) :
    ∃ g : C(Disk, Z), ∀ z, g (diskCircle z) = f (b z) := by
  letI : ChartedSpace Plane X := e.symm.chartedSpace
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  let K := connectedComponentIn F (b 1 : X)
  have hK : IsClosed K := isClosed_componentIn hF _
  have hKc : IsConnected K := isConnected_connectedComponentIn_iff.mpr (b 1).property
  have hKF : K ⊆ F := connectedComponentIn_subset F _
  have hfrontK : frontier K ⊆ ⋃ i, range (c i) :=
    (frontier_componentIn_subset hF _).trans hfront
  have habsorb (i : ι) (hi : (range (c i) ∩ K).Nonempty) : range (c i) ⊆ K := by
    obtain ⟨x, hx, hxK⟩ := hi
    have hs := (isPreconnected_range (c i).continuous).subset_connectedComponentIn hx (hcF i)
    exact hs.trans (connectedComponentIn_eq hxK).symm.subset
  let j : C(K, F) := ⟨Set.inclusion hKF, continuous_inclusion hKF⟩
  obtain ⟨H, hH⟩ := extend_connected_spherical_region e c hc hdis hK hKc hfrontK habsorb
    (f.comp j) (by
      intro a ha hca
      exact hfill (j.comp a) ((Set.inclusion_injective hKF).comp ha) hca)
  have hbK : ∀ z, (b z : X) ∈ K := by
    have hp : IsPreconnected (range (fun z => (b z : X))) :=
      isPreconnected_range (continuous_subtype_val.comp b.continuous)
    exact fun z => hp.subset_connectedComponentIn (mem_range_self 1)
      (by rintro _ ⟨w, rfl⟩; exact (b w).property) (mem_range_self z)
  let bx : C(Circle, X) := ⟨fun z => b z, continuous_subtype_val.comp b.continuous⟩
  letI : SimplyConnectedSpace Sphere :=
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SphericalTopology.simplyConnected_sphere
  letI : SimplyConnectedSpace X := e.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨D, hD⟩ := fill_circle_of_simplyConnected bx
  refine ⟨H.comp D, fun z => ?_⟩
  change H (D (diskCircle z)) = _
  rw [hD z]
  exact hH ⟨(b z : X), hbK z⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
