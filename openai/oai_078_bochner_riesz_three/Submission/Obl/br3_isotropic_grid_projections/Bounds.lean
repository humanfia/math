import Submission.Obl.br3_isotropic_grid_projections.Geometry

set_option linter.unusedVariables false

noncomputable section

namespace Submission.Obl.br3_isotropic_grid_projections

open Finset

/-- The transformed integer grid retains at least a cubic determinant fraction of the points. -/
theorem card_le_adjugate_image (v : Fin 3 → Fin 2 → ℝ)
    (hv : ∀ j k, |v j k| ≤ 2) {D : ℝ} (hD : 0 < D)
    (hdet : D ≤ |directionDet v|) (E : Finset (Fin 3 → ℤ)) :
    (E.card : ℝ) ≤ (84 / D) ^ 3 * (E.image (adjGrid v)).card := by
  classical
  have hD24 : D ≤ 24 := hdet.trans (directionDet_bound v hv)
  apply card_le_of_fibers E (adjGrid v)
  intro b
  calc
    ((E.filter (fun x => adjGrid v x = b)).card : ℝ) ≤ (2 * (6 / D) + 3) ^ 3 := by
      apply integer_diameter_card _ (by positivity)
      intro x hx y hy i
      apply adjGrid_fiber_diameter v hv hD hdet
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    _ ≤ (84 / D) ^ 3 := by
      apply pow_le_pow_left₀ (by positivity)
      apply (le_div_iff₀ hD).mpr
      have hh : (6 / D) * D = (6 : ℝ) := div_mul_cancel₀ _ hD.ne'
      nlinarith

/-- Each j-intercept cell gives only boundedly many cells in the deleted transformed grid. -/
theorem deletedGrid_image_card (v : Fin 3 → Fin 2 → ℝ)
    (hv : ∀ j k, |v j k| ≤ 2) (j : Fin 3) (E : Finset (Fin 3 → ℤ)) :
    ((E.image (deletedGrid v j)).card : ℝ) ≤
      441 * (E.image (interceptGrid v j)).card := by
  classical
  apply image_card_le_of_fibers E (deletedGrid v j) (interceptGrid v j)
  intro b
  calc
    (((E.filter (fun x => interceptGrid v j x = b)).image (deletedGrid v j)).card : ℝ)
        ≤ (2 * (9 : ℝ) + 3) ^ 2 := by
      apply integer_diameter_card _ (by norm_num)
      intro a ha c hc k
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
      apply deletedGrid_intercept_diameter v hv j
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    _ = 441 := by norm_num

end Submission.Obl.br3_isotropic_grid_projections
