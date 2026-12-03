/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/RelativeLoss.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_critical_endpoint.BootstrapParameters
import Submission.Obl.br3_weighted_projection_of_ren_wang.RWApply

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- A fixed positive lower bound on the suffix length allows one positive
source loss to serve every local chart, including its fixed constants. -/
theorem exists_relative_input_loss {κ ηlocal K : ℝ}
    (hκ : 0 < κ) (hηlocal : 0 < ηlocal) (hK : 0 < K) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ δ R : ℝ, 0 < δ → δ < D → 0 < R → R ≤ δ ^ κ →
        K * δ ^ (-η) ≤ (3 * R / 4) ^ (-ηlocal) := by
  let η := κ * ηlocal / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hreserve : η < κ * ηlocal := by dsimp [η]; nlinarith
  obtain ⟨D, hD, hbudget⟩ :=
    Submission.Obl.br3_rw_critical_endpoint.Boot.exists_coarse_loss_budget
      hK hκ hηlocal hreserve
  refine ⟨η, D, hη, hD, ?_⟩
  intro δ R hδ hδD hR hRδ
  exact (hbudget δ hδ hδD R hR hRδ).trans
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))

/-- The same suffix reserve makes every relative scale small enough for
a fixed local estimate, uniformly in the choice of the localization radius. -/
theorem exists_relative_scale_threshold {κ Dlocal : ℝ}
    (hκ : 0 < κ) (hDlocal : 0 < Dlocal) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ R : ℝ, 0 < δ → δ < D →
      0 < R → R ≤ δ ^ κ → 3 * R / 4 < Dlocal := by
  refine ⟨(Dlocal / 2) ^ κ⁻¹, Real.rpow_pos_of_pos (half_pos hDlocal) _, ?_⟩
  intro δ R hδ hδD hR hRδ
  have hp := Real.rpow_lt_rpow hδ.le hδD hκ
  rw [Real.rpow_inv_rpow (by positivity : 0 ≤ Dlocal / 2) hκ.ne'] at hp
  linarith

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
