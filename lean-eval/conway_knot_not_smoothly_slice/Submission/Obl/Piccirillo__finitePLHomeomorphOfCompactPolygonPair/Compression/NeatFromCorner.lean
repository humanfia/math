-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/NeatFromCorner.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.Conclusion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.MarkedCornerDisk

/-! On the terminal region, a spherical frontier turns an essential
singular boundary loop into an embedded disk in smooth neat position. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Function Topology LeanEval.KnotTheory
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.hs_sphere_boundary_corner_region_embedded_disk, obligation o307, Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk.lean:18-81, lib 73afa41051ce.
--   where it stands there: open Submission.Obl.hs_sphere_boundary_corner_region_embedded_disk
theorem neat_from_spherical_corner {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (q : Y → R3) (ρ : R3 → ℝ) (ε : ℝ) (ψ : Y → ℝ) (h : C(RoundDisk,Y))
    (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ ∞ ρ)
    (hρreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) (hε : ε = 1 ∨ ε = -1)
    (hψ : ∀ e : OpenPartialHomeomorph Y R3, (∀ y, e y = q y) → ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target)
    (hψreg : ∀ e : OpenPartialHomeomorph Y R3, (∀ y, e y = q y) → ∀ x ∈ e.target, ψ (e.symm x) = 0 →
      fderiv ℝ (ψ ∘ e.symm) x ≠ 0 ∧ (ρ x = 0 → ∀ c : ℝ, fderiv ℝ (ψ ∘ e.symm) x ≠ c • fderiv ℝ ρ x))
    (hcompact : IsCompact (cornerRegion q ρ ε ψ))
    (hspheres : ∀ x ∈ {y : Y | ψ y ≤ 0 ∧ ε*ρ (q y) ≤ 0 ∧ (ψ y = 0 ∨ ρ (q y) = 0)},
      Nonempty (connectedComponentIn {y : Y | ψ y ≤ 0 ∧ ε*ρ (q y) ≤ 0 ∧ (ψ y = 0 ∨ ρ (q y) = 0)} x ≃ₜ sphere (0:R3) 1))
    (hV : ∀ z, h z ∈ cornerRegion q ρ ε ψ) (hzero : ∀ z : RoundDisk, ‖z.val‖ = 1 → ρ (q (h z)) = 0)
    (hess : ¬∃ c : C(RoundDisk,{x | ρ x = 0}), ∀ z : RoundDisk, ‖z.val‖ = 1 → (c z).val = q (h z)) :
    Nonempty (NeatCompressionDisk q ρ) := by
  let diskCircle : C(Circle,RoundDisk) := ContinuousMap.inclusion sphere_subset_closedBall
  let β : ContinuousMap Circle Y := h.comp diskCircle
  have hβ : ∀ z : Circle, ψ (β z) ≤ 0 ∧ ρ (q (β z)) = 0 := by
    intro z
    exact ⟨(hV (diskCircle z)).1,
      hzero (diskCircle z) (Circle.norm_coe z)⟩
  have hβess : ¬ ∃ c : ContinuousMap RoundDisk {x : R3 | ρ x = 0},
      ∀ z : Circle, (c (diskCircle z) : R3) = q (β z) := by
    rintro ⟨c, hc⟩
    apply hess
    refine ⟨c, ?_⟩
    intro z hz
    let w : Circle := ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩
    exact hc w
  obtain ⟨γ, hγinj, hγcorner, hγess⟩ :=
    CornerCap.Peripheral.conclusion
      Y q ρ ε ψ β hq hρ hρreg hε hψ hψreg hcompact hspheres hβ hβess
  have onRim : ψ (γ 1) ≤ 0 ∧ ε * ρ (q (γ 1)) ≤ 0 ∧
      (ψ (γ 1) = 0 ∨ ρ (q (γ 1)) = 0) :=
    ⟨(hγcorner 1).1.le, by rw [(hγcorner 1).2, mul_zero], Or.inl (hγcorner 1).1⟩
  obtain ⟨d, hdinj, hdbd, hdzero, hdcharts⟩ := neat_disk_of_marked_crease
    q ρ ε ψ γ hq hρ hρreg hε hψ hψreg hcompact hγinj hγcorner (hspheres (γ 1) onRim)
  refine ⟨⟨d, hdinj, hdzero, ?_, hdcharts⟩⟩
  rintro ⟨c, hc⟩
  apply hγess
  refine ⟨c, ?_⟩
  intro z
  change (c (diskCircle z) : R3) = q (γ z)
  rw [hc (diskCircle z) (Circle.norm_coe z),
    show d (diskCircle z) = γ z from hdbd z]

theorem TerminalCorner.neat {ρ : R3 → ℝ} {O : Set R3} {A : AffineLevelDisk ρ O}
    {L : LiftedDisk A.baseMap} {U : Set L.ambient} (C : TerminalCorner A L U)
    (smooth : ContDiff ℝ ∞ ρ) (regular : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (spheres : ∀ x ∈ cornerRim (A.physicalProjection L) ρ A.sign C.cutoff.height,
      Nonempty (connectedComponentIn (cornerRim (A.physicalProjection L) ρ A.sign C.cutoff.height) x ≃ₜ sphere (0:R3) 1)) :
    Nonempty (NeatCompressionDisk (A.physicalProjection L) ρ) := by
  let := L.hausdorff
  apply neat_from_spherical_corner (A.physicalProjection L) ρ A.sign C.cutoff.height C.disk
    (A.physical_local L) smooth regular A.sign_unit C.cutoff.smooth C.cutoff.regular C.compact _ _
    C.rim C.essential
  · have rim : cornerRim (A.physicalProjection L) ρ A.sign C.cutoff.height =
        {y | C.cutoff.height y ≤ 0 ∧ A.sign * ρ (A.physicalProjection L y) ≤ 0 ∧
          (C.cutoff.height y = 0 ∨ ρ (A.physicalProjection L y) = 0)} := by
      ext y
      exact and_assoc
    rwa [rim] at spheres
  · exact fun z => ⟨(C.disk_inside z).1.le,(C.disk_inside z).2⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
