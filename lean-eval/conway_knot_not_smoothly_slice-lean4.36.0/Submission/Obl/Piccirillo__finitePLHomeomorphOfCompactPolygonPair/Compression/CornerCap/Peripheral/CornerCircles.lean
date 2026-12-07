-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Peripheral/CornerCircles.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.ConicalPointsAmbientSmoothing
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.PuncturedSurfacePeripheralPresentation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.CornerCurve
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.Region

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
section

open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.compact_real_charted_circle_family, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/CornerCircles.lean:9-39, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology
/-- A compact one-manifold is a finite disjoint family of parametrized circles. -/
theorem compact_real_charted_circle_family
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℝ X] :
    ∃ c : ConnectedComponents X → C(Circle, X),
      (∀ i, Function.Injective (c i)) ∧
      (∀ i z, ConnectedComponents.mk (c i z) = i) ∧
      Function.Surjective (fun p : ConnectedComponents X × Circle => c p.1 p.2) := by
  classical
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℝ X
  let S := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PuncturedSurfacePeripheralPresentation.componentSet X
  have he (i : ConnectedComponents X) : Nonempty (Circle ≃ₜ S i) := by
    letI : CompactSpace (S i) :=
      isCompact_iff_compactSpace.mp
        (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PuncturedSurfacePeripheralPresentation.componentSet_closed X i).isCompact
    letI : ConnectedSpace (S i) :=
      isConnected_iff_connectedSpace.mp
        (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PuncturedSurfacePeripheralPresentation.componentSet_connected X i)
    letI : ChartedSpace X (S i) :=
      (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PuncturedSurfacePeripheralPresentation.componentSet_open X i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ChartedSpace ℝ (S i) := ChartedSpace.comp ℝ X (S i)
    exact Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.ConicalPointsAmbientSmoothing.circle_homeomorph_compact_connected_real_charted
  let e (i : ConnectedComponents X) := (he i).some
  let c : ConnectedComponents X → C(Circle, X) := fun i =>
    ⟨fun z => e i z, continuous_subtype_val.comp (e i).continuous⟩
  refine ⟨c, fun i => Subtype.val_injective.comp (e i).injective,
    fun i z => (e i z).property, ?_⟩
  intro x
  let y : S (ConnectedComponents.mk x) := ⟨x, rfl⟩
  refine ⟨(ConnectedComponents.mk x, (e _).symm y), ?_⟩
  change (e _ ((e _).symm y)).val = x
  rw [Homeomorph.apply_symm_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.exists_corner_circle_family, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/CornerCircles.lean:41-71, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology
/-- The common zero locus is covered by finitely many disjoint embedded circles. -/
theorem exists_corner_circle_family
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → E} {ρ : E → ℝ} {ψ : Y → ℝ}
    (hc : IsCompact (cornerLocus q ρ ψ))
    (hchart : Nonempty (ChartedSpace ℝ (cornerLocus q ρ ψ))) :
    ∃ c : ConnectedComponents (cornerLocus q ρ ψ) → C(Circle, Y),
      (∀ i, Function.Injective (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (⋃ i, range (c i)) = cornerLocus q ρ ψ := by
  letI := hchart.some
  letI := isCompact_iff_compactSpace.mp hc
  obtain ⟨d, hd, hdcomp, hdsurj⟩ := compact_real_charted_circle_family
    (X := cornerLocus q ρ ψ)
  let c : ConnectedComponents (cornerLocus q ρ ψ) → C(Circle, Y) := fun i =>
    ⟨fun z => d i z, continuous_subtype_val.comp (d i).continuous⟩
  refine ⟨c, fun i => Subtype.val_injective.comp (hd i), ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have hzw : d j w = d i z := Subtype.ext hw
    apply hij
    rw [← hdcomp i z, ← hdcomp j w, hzw]
  · ext y
    constructor
    · intro hy
      obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hy
      exact (d i z).property
    · intro hy
      obtain ⟨⟨i, z⟩, heq⟩ := hdsurj ⟨y, hy⟩
      exact mem_iUnion.mpr ⟨i, z, congrArg Subtype.val heq⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
