import Submission.Obl.k4_contact_affine_residual_candidate_transfer.AffinePaletteCaps
import Submission.Obl.k4_contact_affine_residual_candidate_transfer.ContactMatrix

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open MeasureTheory Matrix
open Submission.Lib.K4AffineMeshCaps

/-- The contact base-cell cap retains its exact fourth-power volume factor
and the same external palette numerator. The extra condition can be any
native-signal or affine-residual bin. -/
theorem contact_base_cell_cap_with_palette {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → Fin 3 → ℝ) (condition : Ω → Prop)
    (t₀ q₀ Z₀ Y₀ : ℝ) (hq₀ : 0 < q₀)
    {δ σ C : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hC : 0 ≤ C)
    (Γ : ENNReal) (hΓ : Γ ≠ ⊤)
    (hresolve : ∀ i, (∑ j, |contactFrameMatrix t₀ q₀ Z₀ i j| * δ) ≤ σ)
    (hcap : ∀ q : Fin 3 → ℤ,
      μ {p | baseMesh δ (Z p) = q ∧ condition p} ≤ ENNReal.ofReal (C * δ ^ 3) * Γ)
    (q : Fin 3 → ℤ) :
    μ {p | baseMesh σ (contactBaseFrame t₀ q₀ Z₀ Y₀ (Z p)) = q ∧ condition p} ≤
      ENNReal.ofReal (27 * C * q₀ ^ 4 * σ ^ 3) * Γ := by
  have hdet : |(contactFrameMatrix t₀ q₀ Z₀).det|⁻¹ = q₀ ^ 4 := by
    rw [det_contactFrameMatrix, abs_inv, inv_inv, abs_of_nonneg (pow_nonneg hq₀.le 4)]
  have hh := affine_mesh_cell_cap_with_palette μ Z condition (contactFrameMatrix t₀ q₀ Z₀)
    (contactFrameOffset t₀ q₀ Z₀ Y₀) (det_contactFrameMatrix_ne_zero t₀ Z₀ hq₀.ne')
    hδ hσ hC Γ hΓ hresolve hcap q
  simpa only [affineBase, ← contactBaseFrame_eq_affine, hdet] using hh

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
