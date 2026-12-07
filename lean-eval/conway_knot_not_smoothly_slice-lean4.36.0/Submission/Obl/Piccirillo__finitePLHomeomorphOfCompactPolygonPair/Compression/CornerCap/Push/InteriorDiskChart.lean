-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/InteriorDiskChart.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeSurface
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Region
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceFillingGraphExtension

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push

open Set Metric Topology Manifold
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.native_interior_disk_chart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeSurface.lean:139-169, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
/-- At an interior parameter point, an embedded disk in a smooth surface
fills an open part of that surface. -/
theorem native_interior_disk_chart
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace F M]
    {S : Set M} (hS : NativeSurface (F := F) S)
    (g : C(Disk, M)) (hg : Function.Injective g) (hgS : range g ⊆ S)
    (z : Disk) (hz : ‖(z : ℂ)‖ < 1) :
    ∃ e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, ℂ × ℝ)) M (ℂ × ℝ) ∞,
      g z ∈ e.source ∧ ∀ x ∈ e.source, x ∈ range g ↔ (e x).2 = 0 := by
  letI := hS.chartedSpace.some
  let d : C(Disk, S) := ⟨fun z => ⟨g z, hgS (mem_range_self z)⟩, g.continuous.subtype_mk _⟩
  have hd : Function.Injective d := fun x y h => hg (congrArg Subtype.val h)
  have hi := (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension.embedded_disk_mem_interior_iff d hd z).mpr hz
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior (range d)))
  have hzU : g z ∈ U := by
    change d z ∈ (Subtype.val : S → M) ⁻¹' U
    rw [heq]
    exact hi
  obtain ⟨e, hze, he⟩ := hS (g z) (hgS (mem_range_self z))
  refine ⟨restrictSmoothChart e U hU, ⟨hze, hzU⟩, ?_⟩
  intro x hx
  change x ∈ range g ↔ (e x).2 = 0
  rw [← he x hx.1]
  constructor
  · exact fun h => hgS h
  · intro hxS
    have hxU : (⟨x, hxS⟩ : S) ∈ interior (range d) := by
      rw [← heq]
      exact hx.2
    obtain ⟨w, hw⟩ := interior_subset hxU
    exact ⟨w, congrArg Subtype.val hw⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
