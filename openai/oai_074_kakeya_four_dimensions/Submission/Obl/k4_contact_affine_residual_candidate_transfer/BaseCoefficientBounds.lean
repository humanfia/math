import Submission.Obl.k4_contact_affine_residual_candidate_transfer.MeshCalibration
import Submission.Obl.k4_contact_affine_residual_candidate_transfer.SourceGridCaps
import Submission.Obl.k4_contact_affine_residual_candidate_transfer.BaseCalibrationPower

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open MeasureTheory Set Filter MvPolynomial
open Submission.Obl.k4_critical_switching_state_preparation

/-- A polynomial trace bounded by a fixed power on any fixed-power-mass
original source has uniformly bounded coefficients. The source and polynomial
are chosen after the common eventual sample set. -/
theorem original_base_polynomial_coefficients (hmesh : MeshCalibration)
    {α : Type} [MeasurableSpace α] (D : Data α) (p : Parameters D)
    (h1 : D.Basic) (h2 : D.Caps) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ k in atTop, ∀ (τ : Measure (α × ℝ)), τ ≤ D.μ k →
      ENNReal.ofReal (D.N k ^ (-B)) ≤ τ univ →
      ∀ G : MvPolynomial (Fin 3) ℝ, G.totalDegree ≤ 2 →
      (∀ᵐ x ∂τ, |eval (D.x k x.1 x.2 ∘ Fin.castSucc) G| ≤ D.N k ^ E) →
      ∀ e, |G.coeff e| ≤ D.N k ^ R := by
  obtain ⟨C, hC, hcal⟩ := mesh_calibration_on_original_law hmesh
  exact source_base_polynomial_power_bound D.N D.K D.μ
    (fun k x => D.x k x.1 x.2 ∘ Fin.castSucc) p.scale p.scale_limit
    p.subpower.1 p.subpower.2 (fun k => basic_incidence_finite D h1 k)
    (fun k => by
      have hb : Measurable (D.b k) := (h1 k).1
      unfold Data.x
      fun_prop)
    (basic_base_bound D p.subpower.1 h1)
    (fun r hr => original_base_grid_caps D p h1 h2 hr)
    ⟨C, hC, hcal (α × ℝ)⟩ hB hE

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
