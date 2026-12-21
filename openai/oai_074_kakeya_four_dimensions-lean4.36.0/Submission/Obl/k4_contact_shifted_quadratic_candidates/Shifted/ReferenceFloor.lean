import Submission.Obl.k4_contact_shifted_quadratic_candidates.Shifted.Interface

namespace Submission.Obl.k4_contact_shifted_quadratic_candidates

open MeasureTheory Set
open Submission.Obl.k4_critical_switching_state_preparation
open Submission.Obl.k4_contact_shifted_quadratic_candidates.Transfer

noncomputable section

/-- The original parent floor pays for the normalized residual-law mass
without replacing its reference by successful incidence mass. -/
theorem GoodFrames.core_reference_floor {α : Type} [MeasurableSpace α]
    {D : Data α} {s₀ U' e₀' : ℝ} (gf : GoodFrames D s₀ U' e₀')
    {k : ℕ} {f : Frame D k s₀ U'} (hf : gf.fr k = some f)
    {K : ℝ} (hK : 1 ≤ K) (hθ : (gf.θ k)⁻¹ ≤ K) :
    ENNReal.ofReal K⁻¹ * f.scale ≤ D.ρ k f.core := by
  have hg := gf.good k f hf
  have hq : 0 < f.q₀ := by unfold Frame.q₀; positivity
  have hqeq : f.q₀ = f.ql 0 := by
    simp only [Frame.q₀, Frame.ql, Frame.T₀, zpow_neg, zpow_natCast]
  have hKi : K⁻¹ ≤ gf.θ k := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hg.θ_pos) hθ
  have hparent : f.parentSet ⊆ D.A k (f.depth 0) f.i₀ := by
    change D.A k (f.depth 0) f.i₀ ∩ f.entry 0 f.i₀ f.u₀ ⊆ _
    exact inter_subset_left
  calc
    ENNReal.ofReal K⁻¹ * f.scale =
        ENNReal.ofReal (K⁻¹ * f.q₀) * D.ν k f.parentSet := by
      rw [Frame.scale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ K⁻¹)]
    _ ≤ ENNReal.ofReal (gf.θ k * f.ql 0) * D.ν k (D.A k (f.depth 0) f.i₀) := by
      apply mul_le_mul' _ (measure_mono hparent)
      apply ENNReal.ofReal_le_ofReal
      rw [← hqeq]
      exact mul_le_mul_of_nonneg_right hKi hq.le
    _ ≤ _ := gf.rho_floor k f hf

end

end Submission.Obl.k4_contact_shifted_quadratic_candidates
