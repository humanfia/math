-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/BoundaryCharts.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.PuncturedSurfacePeripheralPresentation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SeparatorCoreDiskBallSwap
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceCyclicRegionAnnulus
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceFillingGraphExtension
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.BoundaryTopology
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeSurface
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Region

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Metric Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.reflectComplexPlane, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/BoundaryCharts.lean:10-14, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff
/-- Reverse the real coordinate in a surface chart if the disk occupies the
positive side of its edge. -/
def reflectComplexPlane : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
  ((LinearEquiv.smulOfNeZero ℝ ℂ (-1) (by norm_num)).prodCongr
    (LinearEquiv.refl ℝ ℝ)).toContinuousLinearEquiv

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.reflectComplexPlane_apply, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/BoundaryCharts.lean:16-18, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff
theorem reflectComplexPlane_apply (p : ℂ × ℝ) : reflectComplexPlane p = (-p.1, p.2) := by
  change ((-1 : ℝ) • p.1, p.2) = (-p.1, p.2)
  simp only [neg_one_smul]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.native_boundary_disk_chart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/BoundaryCharts.lean:20-100, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff
/-- A disk whose frontier is a smooth line in a surface occupies one of the
two closed half-planes locally. The sign of the chart can be chosen accordingly. -/
theorem native_boundary_disk_chart
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace F M]
    {S : Set M} (hS : NativeSurface (F := F) S)
    (g : C(Disk, M)) (hg : Function.Injective g) (hgS : range g ⊆ S)
    {b : M → ℝ} (z : Disk) (hz : ‖(z : ℂ)‖ = 1)
    (e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, ℂ × ℝ)) M (ℂ × ℝ) ∞)
    (hze : g z ∈ e.source)
    (heS : ∀ x ∈ e.source, x ∈ S ↔ (e x).2 = 0)
    (heB : ∀ x ∈ e.source, b x = 0 ↔ (e x).1.re = 0)
    (hedge : ∀ x ∈ e.source, x ∈ S → (b x = 0 ↔ x ∈ diskEdge g)) :
    ∃ c : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, ℂ × ℝ)) M (ℂ × ℝ) ∞,
      g z ∈ c.source ∧ ∀ x ∈ c.source,
        (x ∈ range g ↔ (c x).2 = 0 ∧ (c x).1.re ≤ 0) ∧
        (b x = 0 ↔ (c x).1.re = 0) := by
  letI := hS.chartedSpace.some
  let d : C(Disk, S) := ⟨fun z => ⟨g z, hgS (mem_range_self z)⟩, g.continuous.subtype_mk _⟩
  have hd : Function.Injective d := fun x y h => hg (congrArg Subtype.val h)
  let c₀ := surfacePlaneChart e.toOpenPartialHomeomorph S heS (d z)
  let swap : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.prodComm ℝ ℝ)
  let c := c₀.trans swap.toOpenPartialHomeomorph
  have hcs (x : S) : x ∈ c.source ↔ x.val ∈ e.source := by
    change (x.val ∈ e.source ∧ c₀ x ∈ (univ : Set ℂ)) ↔ _
    simp
  have hcv (x : S) : (c x).2 = (e x.val).1.re := rfl
  have hfront (x : S) : x ∈ frontier (range d) ↔ x.val ∈ diskEdge g := by
    rw [← SurfaceFillingGraphExtension.embedded_disk_boundary_eq_frontier d hd]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, hwx⟩
      exact ⟨w, hw, Subtype.ext hwx⟩
  have hflat (x : S) (hx : x ∈ c.source) : x ∈ frontier (range d) ↔ (c x).2 = 0 := by
    rw [hfront, ← hedge x.val ((hcs x).mp hx) x.property,
      heB x.val ((hcs x).mp hx), hcv]
  have hzF : d z ∈ frontier (range d) := (hfront _).mpr ⟨z, hz, rfl⟩
  obtain ⟨V, hV, hzV, hVc, hside⟩ := SurfaceCyclicRegionAnnulus.flat_frontier_region_side
    (SeparatorCoreDiskBallSwap.embedded_complex_disk_regular d hd)
    c hflat ((hcs _).mpr hze) hzF
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp hV
  have hzU : g z ∈ U := by change d z ∈ (Subtype.val : S → M) ⁻¹' U; rwa [heq]
  let e' := restrictSmoothChart e U hU
  have hxV (x : M) (hx : x ∈ e'.source) (hxS : x ∈ S) : (⟨x, hxS⟩ : S) ∈ V := by
    rw [← heq]
    exact hx.2
  have hrange (x : M) (hxS : x ∈ S) : (⟨x, hxS⟩ : S) ∈ range d ↔ x ∈ range g := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, congrArg Subtype.val hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, Subtype.ext hw⟩
  rcases hside with hp | hn
  · let R := reflectComplexPlane.toDiffeomorph.toPartialDiffeomorph
    refine ⟨e'.trans R, ⟨⟨hze, hzU⟩, mem_univ _⟩, ?_⟩
    intro x hx
    have hx' : x ∈ e'.source := hx.1
    have hcval : (e'.trans R) x = (-(e x).1, (e x).2) := reflectComplexPlane_apply _
    rw [hcval]
    simp only [Complex.neg_re, neg_nonpos, neg_eq_zero]
    refine ⟨?_, heB x hx'.1⟩
    constructor
    · intro hxg
      have hxS := hgS hxg
      exact ⟨(heS x hx'.1).mp hxS,
        (hp ⟨x, hxS⟩ (hxV x hx' hxS)).mp ((hrange x hxS).mpr hxg)⟩
    · rintro ⟨hx0, hxpos⟩
      have hxS := (heS x hx'.1).mpr hx0
      exact (hrange x hxS).mp ((hp ⟨x, hxS⟩ (hxV x hx' hxS)).mpr hxpos)
  · refine ⟨e', ⟨hze, hzU⟩, ?_⟩
    intro x hx
    refine ⟨?_, heB x hx.1⟩
    constructor
    · intro hxg
      have hxS := hgS hxg
      exact ⟨(heS x hx.1).mp hxS,
        (hn ⟨x, hxS⟩ (hxV x hx hxS)).mp ((hrange x hxS).mpr hxg)⟩
    · rintro ⟨hx0, hxneg⟩
      have hxS := (heS x hx.1).mpr hx0
      exact (hrange x hxS).mp ((hn ⟨x, hxS⟩ (hxV x hx hxS)).mpr hxneg)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
