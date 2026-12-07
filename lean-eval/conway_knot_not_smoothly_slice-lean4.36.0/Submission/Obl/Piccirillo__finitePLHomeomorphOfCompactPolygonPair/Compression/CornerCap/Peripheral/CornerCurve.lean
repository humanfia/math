-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Peripheral/CornerCurve.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.Region
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerFrontier

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
section

open Set Topology
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.cornerLocus, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/CornerCurve.lean:13-15, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/CornerCurve.lean.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology | open scoped ContDiff
/-- The transverse intersection of the two faces. -/
def cornerLocus {Y : Type*} (q : Y → E) (ρ : E → ℝ) (ψ : Y → ℝ) : Set Y :=
  {y | ψ y = 0 ∧ ρ (q y) = 0}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.cornerAxis, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/CornerCurve.lean:17-18, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/CornerCurve.lean.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology | open scoped ContDiff
/-- The axis in the corner-coordinate model. -/
def cornerAxis : Set ((ℝ × ℝ) × ℝ) := {z | z.1 = (0, 0)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.cornerAxisHomeomorph, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/CornerCurve.lean:20-29, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/CornerCurve.lean.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology | open scoped ContDiff
/-- The common zero slice of the face heights is a real line. -/
def cornerAxisHomeomorph : cornerAxis ≃ₜ ℝ where
  toFun z := z.val.2
  invFun t := ⟨((0, 0), t), rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext z.property.symm rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.exists_corner_locus_chart_of_coordinates, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/CornerCurve.lean:31-45, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/CornerCurve.lean.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology | open scoped ContDiff
/-- A local corner chart restricts to a line chart on the corner locus. -/
theorem exists_corner_locus_chart_of_coordinates
    {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {ψ : Y → ℝ}
    (x : cornerLocus q ρ ψ)
    (e : OpenPartialHomeomorph Y ((ℝ × ℝ) × ℝ)) (hx : x.val ∈ e.source)
    (he : ∀ y ∈ e.source, (e y).1 = (ρ (q y), ψ y)) :
    ∃ c : OpenPartialHomeomorph (cornerLocus q ρ ψ) ℝ, x ∈ c.source := by
  have hmem (y : Y) (hy : y ∈ e.source) :
      y ∈ cornerLocus q ρ ψ ↔ e y ∈ cornerAxis := by
    change (ψ y = 0 ∧ ρ (q y) = 0) ↔ (e y).1 = (0, 0)
    rw [he y hy, Prod.mk.injEq, and_comm]
  obtain ⟨c, hc⟩ :=
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerModel.exists_subspace_chart_of_partialHomeomorph
      e (cornerLocus q ρ ψ) cornerAxis hmem x hx
  exact ⟨c.trans cornerAxisHomeomorph.toOpenPartialHomeomorph, hc, mem_univ _⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.corner_locus_chartedSpace, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/CornerCurve.lean:47-72, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/CornerCurve.lean.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology | open scoped ContDiff
/-- The exact frozen face regularity hypotheses make the corner locus a
one-dimensional manifold. -/
theorem corner_locus_chartedSpace
    {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {ψ : Y → ℝ}
    (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ ∞ ρ)
    (hρreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (hψ : ∀ e : OpenPartialHomeomorph Y E, (∀ y, e y = q y) →
      ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target)
    (htrans : ∀ e : OpenPartialHomeomorph Y E, (∀ y, e y = q y) →
      ∀ x ∈ e.target, ψ (e.symm x) = 0 → ρ x = 0 →
        ∀ c : ℝ, fderiv ℝ (ψ ∘ e.symm) x ≠ c • fderiv ℝ ρ x) :
    Nonempty (ChartedSpace ℝ (cornerLocus q ρ ψ)) := by
  apply Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerModel.nonempty_chartedSpace_of_charts
  intro x
  obtain ⟨e, hx, he⟩ := hq x.val
  have heq (y : Y) : e y = q y := congrFun he.symm y
  have hρx : ρ (e x.val) = 0 := by rw [heq]; exact x.property.2
  have hψx : ψ (e.symm (e x.val)) = 0 := by rw [e.left_inv hx]; exact x.property.1
  obtain ⟨φ, hxφ, hφU, -, -, hfirst, -⟩ :=
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCoordinates.exists_three_dimensional_corner_chart e.open_target (e.map_source hx)
      hρ.contDiffOn (hψ e heq) (hρreg _ hρx)
      (htrans e heq _ (e.map_source hx) hψx hρx)
  apply exists_corner_locus_chart_of_coordinates x (e.trans φ) ⟨hx, hxφ⟩
  intro y hy
  change (φ (e y)).1 = (ρ (q y), ψ y)
  rw [hfirst, Function.comp_apply, e.left_inv hy.1, heq]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.isCompact_cornerLocus, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/CornerCurve.lean:74-86, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/CornerCurve.lean.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology | open scoped ContDiff
/-- The corner locus is a closed subset of the compact region. -/
theorem isCompact_cornerLocus
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → E} {ρ : E → ℝ} {ψ : Y → ℝ} {ε : ℝ}
    (hq : Continuous q) (hρ : Continuous ρ) (hψ : Continuous ψ)
    (hV : IsCompact (region q ρ ε ψ)) : IsCompact (cornerLocus q ρ ψ) := by
  apply hV.of_isClosed_subset
  · exact (isClosed_eq hψ continuous_const).inter
      (isClosed_eq (hρ.comp hq) continuous_const)
  · intro y hy
    change ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0
    rw [hy.1, hy.2, mul_zero]
    exact ⟨le_rfl, le_rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_spherical_corner_essential_peripheral_circle.finite_corner_components, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle/CornerCurve.lean:88-97, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o307/x0563, commit f5d2944,
--     Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/CornerCurve.lean.
--   where it stands there: section | namespace Submission.Obl.hs_spherical_corner_essential_peripheral_circle | open Set Topology | open scoped ContDiff
/-- Compactness and the local line charts give finitely many corner components. -/
theorem finite_corner_components
    {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {ψ : Y → ℝ}
    (hc : IsCompact (cornerLocus q ρ ψ))
    (hchart : Nonempty (ChartedSpace ℝ (cornerLocus q ρ ψ))) :
    Finite (ConnectedComponents (cornerLocus q ρ ψ)) := by
  letI := hchart.some
  letI := isCompact_iff_compactSpace.mp hc
  letI := ChartedSpace.locallyPathConnectedSpace ℝ (cornerLocus q ρ ψ)
  infer_instance

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
