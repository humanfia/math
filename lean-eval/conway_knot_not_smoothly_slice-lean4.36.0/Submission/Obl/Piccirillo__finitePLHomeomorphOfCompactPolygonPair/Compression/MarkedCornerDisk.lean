-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/MarkedCornerDisk.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Conclusion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SphericalJordan
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerFrontier
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.TowerDescent

/-! Pointwise marked disks on a spherical component and along a transverse crease. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Function Topology LeanEval.KnotTheory
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.hs_sphere_boundary_corner_region_embedded_disk, obligation o307, Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk.lean:18-81, lib 73afa41051ce.
--   where it stands there: open Submission.Obl.hs_sphere_boundary_corner_region_embedded_disk
/-- An embedded circle on a spherical component bounds a disk on that component
with the prescribed boundary parametrization. -/
theorem disk_on_spherical_component {Y : Type*} [TopologicalSpace Y] [T2Space Y] {B : Set Y}
    (γ : C(Circle,Y)) (hγinj : Injective γ) (into : ∀ z, γ z ∈ B)
    (sphereComponent : Nonempty (connectedComponentIn B (γ 1) ≃ₜ sphere (0 : R3) 1)) :
    ∃ g : C(RoundDisk,Y), Injective g ∧ (∀ z, g z ∈ B) ∧ ∀ z, g (roundRim z) = γ z := by
  let K := connectedComponentIn B (γ 1)
  have hγK : Set.range γ ⊆ K := by
    apply (isPreconnected_range γ.continuous).subset_connectedComponentIn
      (Set.mem_range_self 1)
    rintro _ ⟨z, rfl⟩
    exact into z
  let γK : ContinuousMap Circle K :=
    ⟨fun z => ⟨γ z, hγK (Set.mem_range_self z)⟩,
      γ.continuous.subtype_mk _⟩
  have hγKinj : Function.Injective γK := by
    intro z w hzw
    exact hγinj (congrArg Subtype.val hzw)
  obtain ⟨e⟩ := sphereComponent
  obtain ⟨gK, hgKinj, hgKbd⟩ := SphericalTopology.exists_spherical_jordan_disk e γK hγKinj
  let g : ContinuousMap RoundDisk Y :=
    ⟨fun z => (gK z : Y), continuous_subtype_val.comp gK.continuous⟩
  have hginj : Function.Injective g := Subtype.val_injective.comp hgKinj
  have hgB : ∀ z : RoundDisk, g z ∈ B := by
    intro z
    exact connectedComponentIn_subset B (γ 1) (gK z).property
  exact ⟨g, hginj, hgB, fun z => congrArg Subtype.val (hgKbd z)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.hs_sphere_boundary_corner_region_embedded_disk, obligation o307, Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk.lean:18-81, lib 73afa41051ce.
--   where it stands there: open Submission.Obl.hs_sphere_boundary_corner_region_embedded_disk
/-- A prescribed embedded circle on the crease of a transverse two-face region
bounds a smooth neat disk whenever its frontier component is a sphere. -/
theorem neat_disk_of_marked_crease {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (q : Y → R3) (ρ : R3 → ℝ) (ε : ℝ) (ψ : Y → ℝ) (γ : C(Circle,Y))
    (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ ∞ ρ)
    (hρreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) (hε : ε = 1 ∨ ε = -1)
    (hψ : ∀ e : OpenPartialHomeomorph Y R3, (∀ y, e y = q y) → ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target)
    (hψreg : ∀ e : OpenPartialHomeomorph Y R3, (∀ y, e y = q y) → ∀ x ∈ e.target, ψ (e.symm x) = 0 →
      fderiv ℝ (ψ ∘ e.symm) x ≠ 0 ∧ (ρ x = 0 → ∀ c : ℝ, fderiv ℝ (ψ ∘ e.symm) x ≠ c • fderiv ℝ ρ x))
    (hcompact : IsCompact (cornerRegion q ρ ε ψ))
    (hγinj : Injective γ) (corner : ∀ z, ψ (γ z) = 0 ∧ ρ (q (γ z)) = 0)
    (sphereComponent : Nonempty (connectedComponentIn
      {y : Y | ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0 ∧ (ψ y = 0 ∨ ρ (q y) = 0)} (γ 1) ≃ₜ sphere (0 : R3) 1)) :
    ∃ d : C(RoundDisk,Y), Injective d ∧ (∀ z, d (roundRim z) = γ z) ∧
      (∀ z, ρ (q (d z)) = 0 ↔ ‖z.val‖ = 1) ∧ NeatLevelCharts q ρ d := by
  let B := {y : Y | ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0 ∧ (ψ y = 0 ∨ ρ (q y) = 0)}
  have into (z : Circle) : γ z ∈ B := by
    exact ⟨(corner z).1.le, by rw [(corner z).2, mul_zero], Or.inl (corner z).1⟩
  obtain ⟨g, gi, gB, gb⟩ := disk_on_spherical_component γ hγinj into sphereComponent
  have onCrease (z : RoundDisk) (hz : ‖z.val‖ = 1) : ψ (g z) = 0 ∧ ρ (q (g z)) = 0 := by
    let w : Circle := ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩
    have eq : g z = γ w := gb w
    rw [eq]
    exact corner w
  obtain ⟨d, di, fix, contact, charts⟩ := CornerCap.Push.conclusion
    Y q ρ ε ψ g hq hρ hρreg hε hψ hψreg hcompact gi gB onCrease
  exact ⟨d, di, fun z => (fix (roundRim z) (Circle.norm_coe z)).trans (gb z), contact, charts⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
