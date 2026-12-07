-- Adapted from: here:o018
import Mathlib

/-! # Quantitative estimate for a finite-dimensional elliptic symbol -/

noncomputable section
namespace Submission.Lib.RealEllipticRegularity

open Set Metric Function
open scoped Topology

/-- Uniformity follows by normalizing both variables and using compactness of
the two unit spheres. This also permits a zero-dimensional domain or fiber. -/
theorem norm_product_le_symbol {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (S : V → F → G)
    (hc : Continuous (fun t : V × F ↦ S t.1 t.2))
    (hscale : ∀ (a b : ℝ) (ξ : V) (z : F), S (a • ξ) (b • z) = (a*b) • S ξ z)
    (hell : ∀ ξ z, ξ ≠ 0 → z ≠ 0 → S ξ z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ z, ‖ξ‖ * ‖z‖ ≤ C * ‖S ξ z‖ := by
  let K := sphere (0:V) 1 ×ˢ sphere (0:F) 1
  have hk : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hn (t : V × F) (ht : t ∈ K) : ‖S t.1 t.2‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply hell
    · intro hz
      have h := ht.1
      simp [hz] at h
    · intro hz
      have h := ht.2
      simp [hz] at h
  obtain ⟨C, hC⟩ := hk.bddAbove_image (hc.norm.continuousOn.inv₀ hn)
  refine ⟨max C 0, le_max_right _ _, fun ξ z ↦ ?_⟩
  by_cases hξ : ξ = 0
  · simp [hξ, mul_nonneg (le_max_right C 0) (norm_nonneg _)]
  by_cases hz : z = 0
  · simp [hz, mul_nonneg (le_max_right C 0) (norm_nonneg _)]
  have hξp := norm_pos_iff.mpr hξ
  have hzp := norm_pos_iff.mpr hz
  let t : V × F := (‖ξ‖⁻¹ • ξ, ‖z‖⁻¹ • z)
  have ht : t ∈ K := by
    exact ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hξ),
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hz)⟩
  have hb : (‖S t.1 t.2‖)⁻¹ ≤ max C 0 := (hC (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  have hsp := norm_pos_iff.mpr (hell ξ z hξ hz)
  change (‖S (‖ξ‖⁻¹ • ξ) (‖z‖⁻¹ • z)‖)⁻¹ ≤ _ at hb
  rw [hscale, norm_smul_of_nonneg (by positivity)] at hb
  field_simp [hξp.ne', hzp.ne', hsp.ne'] at hb
  linarith only [hb]

end Submission.Lib.RealEllipticRegularity
