import Mathlib

open MeasureTheory

namespace Submission.Obl.br3_disc_slicing

/-- Append a transverse vector to the distinguished first coordinate. -/
noncomputable def consEquiv :
    (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

theorem consEquiv_apply (z : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    consEquiv (z, y) = WithLp.toLp 2 (Fin.cons z (WithLp.ofLp y)) := by
  simp [consEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    MeasurableEquiv.prodCongr, MeasurableEquiv.refl]

/-- Splitting off the first coordinate preserves Lebesgue measure. -/
theorem measurePreserving_consEquiv : MeasurePreserving consEquiv := by
  apply (PiLp.volume_preserving_toLp (Fin 3)).comp
  apply (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.comp
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))

/-- The squared norm splits into the axial and transverse parts. -/
theorem norm_consEquiv_sq (z : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖consEquiv (z, y)‖ ^ 2 = z ^ 2 + ‖y‖ ^ 2 := by
  rw [consEquiv_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    EuclideanSpace.real_norm_sq_eq]
  simp

/-- Fubini in axial and transverse coordinates of Euclidean three-space. -/
theorem integral_euclidean_three_split (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (hf : Integrable f) :
    (∫ ξ, f ξ) = ∫ z : ℝ, ∫ y : EuclideanSpace ℝ (Fin 2), f (consEquiv (z, y)) := by
  rw [← measurePreserving_consEquiv.integral_comp' f]
  exact integral_prod _ (measurePreserving_consEquiv.integrable_comp_emb
    consEquiv.measurableEmbedding |>.mpr hf)

end Submission.Obl.br3_disc_slicing
