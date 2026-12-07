-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Peripheral/Region.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
section

open Set Filter Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.E, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/Region.lean:9-9, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/Region.lean.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Filter Topology
abbrev E := EuclideanSpace ℝ (Fin 3)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.Disk, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/Region.lean:10-10, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/Region.lean.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Filter Topology
abbrev Disk := Metric.closedBall (0 : ℂ) 1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.region, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/Region.lean:12-13, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/Region.lean.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Filter Topology
def region {Y : Type*} (q : Y → E) (ρ : E → ℝ) (ε : ℝ) (ψ : Y → ℝ) : Set Y :=
  {y | ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.regionBoundary, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/Region.lean:15-17, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/Region.lean.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Filter Topology
def regionBoundary {Y : Type*} (q : Y → E) (ρ : E → ℝ) (ε : ℝ)
    (ψ : Y → ℝ) : Set Y :=
  {y | ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0 ∧ (ψ y = 0 ∨ ρ (q y) = 0)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.continuous_of_continuousOn_sheets, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/Region.lean:19-30, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/Region.lean.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Filter Topology
/-- Continuity can be checked in the sheets of a local homeomorphism. -/
theorem continuous_of_continuousOn_sheets {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] {q : Y → E} {f : Y → Z}
    (hq : IsLocalHomeomorph q)
    (hf : ∀ e : OpenPartialHomeomorph Y E, (∀ y, e y = q y) →
      ContinuousOn (f ∘ e.symm) e.target) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨e, hy, he⟩ := hq y
  have hc := (hf e (fun y => congrFun he.symm y)) (e y) (e.map_source hy)
  exact (e.symm.continuousAt_iff_continuousAt_comp_right hy).mpr
    (hc.continuousAt (e.open_target.mem_nhds (e.map_source hy)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.continuous_of_smooth_sheets, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/Region.lean:32-38, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/Region.lean.
--   where it stands there: namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Filter Topology
/-- In particular the smoothness assumption in the frozen statement makes psi
continuous on the whole level. -/
theorem continuous_of_smooth_sheets {Y : Type*} [TopologicalSpace Y]
    {q : Y → E} {ψ : Y → ℝ} (hq : IsLocalHomeomorph q)
    (hψ : ∀ e : OpenPartialHomeomorph Y E, (∀ y, e y = q y) →
      ContDiffOn ℝ (↑(⊤ : ENat)) (ψ ∘ e.symm) e.target) : Continuous ψ :=
  continuous_of_continuousOn_sheets hq (fun e he => (hψ e he).continuousOn)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
