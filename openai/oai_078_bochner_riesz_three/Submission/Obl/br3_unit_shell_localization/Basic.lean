import Mathlib
import Submission.Lib.BR3Convolution

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Submission.Obl.br3_unit_shell_localization

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

def plane (v : E2) : E3 := WithLp.toLp 2 ![v 0, v 1, 0]

def axis (t : ℝ) : E3 := WithLp.toLp 2 ![0, 0, t]

def conv (K f : E3 → ℂ) (z : E3) : ℂ := ∫ y, K (z - y) * f y

def planar (K : E3 → ℂ) (g : E2 → ℂ) (z : E3) : ℂ :=
  ∫ v, K (z - plane v) * g v

theorem continuous_plane : Continuous plane := by
  unfold plane
  fun_prop

theorem continuous_axis : Continuous axis := by
  unfold axis
  fun_prop

/-- Lebesgue coordinates with the final coordinate distinguished. -/
noncomputable def split : (ℝ × E2) ≃ᵐ E3 :=
  (((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

theorem split_apply (t : ℝ) (v : E2) : split (t, v) = plane v + axis t := by
  ext i
  fin_cases i <;>
    simp [split, plane, axis, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.refl,
      Fin.insertNth, Fin.succAboveCases]

theorem measurePreserving_split : MeasurePreserving split := by
  apply (PiLp.volume_preserving_toLp (Fin 3)).comp
  apply (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.comp
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))

theorem norm_split_sq (t : ℝ) (v : E2) :
    ‖split (t, v)‖ ^ 2 = ‖v‖ ^ 2 + t ^ 2 := by
  rw [split_apply, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [plane, axis, Fin.sum_univ_succ]
  ring

theorem norm_le_norm_split (t : ℝ) (v : E2) : ‖v‖ ≤ ‖split (t, v)‖ := by
  have h := norm_split_sq t v
  nlinarith [norm_nonneg v, norm_nonneg (split (t, v)), sq_nonneg t]

theorem abs_le_norm_split (t : ℝ) (v : E2) : |t| ≤ ‖split (t, v)‖ := by
  have h := norm_split_sq t v
  nlinarith [norm_nonneg v, norm_nonneg (split (t, v)), sq_abs t]

theorem eLpNorm_cube {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℂ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 3 μ ^ 3 = ∫⁻ x, ‖u x‖ₑ ^ 3 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 3) (by norm_num) hu

theorem measurable_conv {K f : E3 → ℂ} (hK : Measurable K) (hf : Measurable f) :
    Measurable (conv K f) := by
  exact ((hK.comp (measurable_fst.sub measurable_snd)).mul
    (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable

theorem measurable_planar {K : E3 → ℂ} {g : E2 → ℂ}
    (hK : Measurable K) (hg : Measurable g) : Measurable (planar K g) := by
  exact ((hK.comp (measurable_fst.sub
    (continuous_plane.measurable.comp measurable_snd))).mul
    (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable

end Submission.Obl.br3_unit_shell_localization
