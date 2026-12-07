-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/TransverseChart.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.relativePlaneCoordinates, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/TransverseChart.lean:10-43, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold | open scoped ContDiff
/-- Coordinates adapted to the linear equation produced by relative rounding. -/
def relativePlaneCoordinates (s : ℝ) (hs : s ≠ 0) :
    ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => ((⟨p.1.2, p.2⟩ : ℂ), (p.1.1 + p.1.2 - (1 - s) * (p.1.1 - p.1.2)) / 2)
    invFun := fun q => (((2 * q.2 - (2 - s) * q.1.re) / s, q.1.re), q.1.im)
    left_inv := by
      rintro ⟨⟨a, b⟩, t⟩
      apply Prod.ext
      · apply Prod.ext
        · dsimp
          field_simp
          ring
        · rfl
      · rfl
    right_inv := by
      rintro ⟨⟨b, t⟩, u⟩
      apply Prod.ext
      · rfl
      · dsimp
        field_simp
        ring
    map_add' := by
      rintro ⟨⟨a, b⟩, t⟩ ⟨⟨a', b'⟩, t'⟩
      apply Prod.ext
      · apply Complex.ext <;> simp [smul_eq_mul]
      · dsimp
        ring
    map_smul' := by
      rintro r ⟨⟨a, b⟩, t⟩
      apply Prod.ext
      · apply Complex.ext <;> simp [smul_eq_mul]
      · dsimp
        ring }

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.relativePlaneCoordinates_apply, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/TransverseChart.lean:45-47, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold | open scoped ContDiff
theorem relativePlaneCoordinates_apply (s : ℝ) (hs : s ≠ 0) (p : (ℝ × ℝ) × ℝ) :
    relativePlaneCoordinates s hs p =
      ((⟨p.1.2, p.2⟩ : ℂ), (p.1.1 + p.1.2 - (1 - s) * (p.1.1 - p.1.2)) / 2) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_relative_plane_chart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/TransverseChart.lean:49-64, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold | open scoped ContDiff
theorem exists_relative_plane_chart
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M]
    {a b : M → ℝ} {x : M} (s : ℝ) (hs : s ≠ 0)
    (e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ)) M ((ℝ × ℝ) × ℝ) ∞)
    (hxe : x ∈ e.source) (he : ∀ y ∈ e.source, (e y).1 = (a y, b y)) :
    ∃ c : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, ℂ × ℝ)) M (ℂ × ℝ) ∞,
      x ∈ c.source ∧ ∀ y ∈ c.source,
        (c y).1.re = b y ∧ (c y).2 = (a y + b y - (1 - s) * (a y - b y)) / 2 := by
  let L := (relativePlaneCoordinates s hs).toDiffeomorph.toPartialDiffeomorph
  refine ⟨e.trans L, ⟨hxe, mem_univ _⟩, ?_⟩
  intro y hy
  change ((relativePlaneCoordinates s hs (e y)).1.re = b y) ∧
    ((relativePlaneCoordinates s hs (e y)).2 = (a y + b y - (1 - s) * (a y - b y)) / 2)
  rw [relativePlaneCoordinates_apply]
  simp [he y hy.1]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
