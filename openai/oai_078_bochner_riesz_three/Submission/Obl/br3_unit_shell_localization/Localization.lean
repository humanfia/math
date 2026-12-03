import Submission.Obl.br3_unit_shell_localization.Slicing

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace Submission.Obl.br3_unit_shell_localization

def localInput (f : E3 → ℂ) (c : E3) : E3 → ℂ :=
  (closedBall (0 : E3) 3).indicator (fun y => f (c + y))

theorem measurable_localInput {f : E3 → ℂ} (hf : Measurable f) (c : E3) :
    Measurable (localInput f c) :=
  (hf.comp (measurable_const.add measurable_id)).indicator measurableSet_closedBall

theorem memLp_localInput {f : E3 → ℂ} (hf : MemLp f 3 volume) (c : E3) :
    MemLp (localInput f c) 3 volume := by
  exact (hf.comp_measurePreserving (measurePreserving_add_left volume c)).indicator
    measurableSet_closedBall

theorem localInput_zero {f : E3 → ℂ} (c y : E3) (hy : 3 < ‖y‖) :
    localInput f c y = 0 := by
  apply indicator_of_notMem
  simpa only [mem_closedBall, dist_zero_right, not_le] using hy

/-- The kernel sees only the radius-three input ball on a unit output ball. -/
theorem conv_eq_localInput {K f : E3 → ℂ}
    (hK : ∀ w, 2 < ‖w‖ → K w = 0) (c : E3) {z : E3} (hz : ‖z‖ ≤ 1) :
    conv K f (c + z) = conv K (localInput f c) z := by
  rw [conv, ← integral_add_left_eq_self (fun y => K (c + z - y) * f y) c]
  apply integral_congr_ae
  filter_upwards [] with y
  have heq : c + z - (c + y) = z - y := by abel
  rw [heq]
  by_cases hy : y ∈ closedBall (0 : E3) 3
  · simp only [localInput, indicator_of_mem hy]
  · have hy' : 3 < ‖y‖ := by simpa using hy
    have hw : 2 < ‖z - y‖ := by
      have hn : ‖y‖ ≤ ‖z‖ + ‖z - y‖ := by
        simpa only [sub_sub_cancel, norm_sub_rev] using norm_sub_le z (z - y)
      linarith
    simp only [hK _ hw, zero_mul]

/-- Averaging a localized norm over its centers counts every output equally. -/
theorem lintegral_translated_ball (u : E3 → ℝ≥0∞) (hu : Measurable u) (r : ℝ) :
    (∫⁻ c : E3, ∫⁻ z in closedBall (0 : E3) r, u (c + z)) =
      volume (closedBall (0 : E3) r) * ∫⁻ z, u z := by
  have hm : Measurable (fun q : E3 × E3 => u (q.1 + q.2)) :=
    hu.comp (measurable_fst.add measurable_snd)
  rw [lintegral_lintegral_swap (f := fun c z => u (c + z)) hm.aemeasurable]
  simp_rw [lintegral_add_right_eq_self u]
  simp [mul_comm]

theorem eLpNorm_localInput_cube {f : E3 → ℂ} (hf : Measurable f) (c : E3) :
    eLpNorm (localInput f c) 3 volume ^ 3 =
      ∫⁻ y in closedBall (0 : E3) 3, ‖f (c + y)‖ₑ ^ 3 := by
  rw [localInput, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall]
  have hm : Measurable (fun y : E3 => f (c + y)) :=
    hf.comp (measurable_const.add measurable_id)
  exact eLpNorm_cube hm.aestronglyMeasurable.restrict

/-- A translation-invariant cubic local estimate implies a global one.
The volume ratio of the input and output balls is `27`. -/
theorem global_cube_of_local_cube {K : E3 → ℂ} (hKm : Measurable K)
    (hKs : ∀ w, 2 < ‖w‖ → K w = 0) (B : ℝ≥0∞)
    (hlocal : ∀ g : E3 → ℂ, Measurable g → MemLp g 3 volume →
      (∀ y, 3 < ‖y‖ → g y = 0) →
      eLpNorm (conv K g) 3 volume ^ 3 ≤ B * eLpNorm g 3 volume ^ 3)
    {f : E3 → ℂ} (hf : Measurable f) (hflp : MemLp f 3 volume) :
    eLpNorm (conv K f) 3 volume ^ 3 ≤ 27 * B * eLpNorm f 3 volume ^ 3 := by
  have hTm := measurable_conv hKm hf
  have hpoint (c : E3) :
      (∫⁻ z in closedBall (0 : E3) 1, ‖conv K f (c + z)‖ₑ ^ 3) ≤
        B * eLpNorm (localInput f c) 3 volume ^ 3 := by
    calc
      _ = ∫⁻ z in closedBall (0 : E3) 1, ‖conv K (localInput f c) z‖ₑ ^ 3 := by
        apply setLIntegral_congr_fun measurableSet_closedBall
        intro z hz
        dsimp only
        rw [conv_eq_localInput hKs c (by simpa using hz)]
      _ ≤ ∫⁻ z, ‖conv K (localInput f c) z‖ₑ ^ 3 := setLIntegral_le_lintegral _ _
      _ = eLpNorm (conv K (localInput f c)) 3 volume ^ 3 :=
        (eLpNorm_cube (measurable_conv hKm (measurable_localInput hf c)).aestronglyMeasurable).symm
      _ ≤ _ := hlocal _ (measurable_localInput hf c) (memLp_localInput hflp c)
        (fun y hy => localInput_zero c y hy)
  have havg := lintegral_mono (μ := volume) hpoint
  rw [lintegral_translated_ball _ (hTm.enorm.pow_const 3) 1] at havg
  simp_rw [eLpNorm_localInput_cube hf] at havg
  have hm : Measurable (fun q : E3 × E3 => ‖f (q.1 + q.2)‖ₑ ^ 3) :=
    (hf.enorm.pow_const 3).comp (measurable_fst.add measurable_snd)
  have hinner : Measurable (fun c : E3 =>
      ∫⁻ y in closedBall (0 : E3) 3, ‖f (c + y)‖ₑ ^ 3) := hm.lintegral_prod_right'
  rw [lintegral_const_mul B hinner,
    lintegral_translated_ball _ (hf.enorm.pow_const 3) 3,
    ← eLpNorm_cube hflp.aestronglyMeasurable,
    ← eLpNorm_cube hTm.aestronglyMeasurable] at havg
  let V : ℝ≥0∞ := ENNReal.ofReal (Real.pi * 4 / 3)
  have hV0 : V ≠ 0 := by
    apply ENNReal.ofReal_ne_zero_iff.mpr
    positivity
  have hVtop : V ≠ ∞ := ENNReal.ofReal_ne_top
  have hvol1 : volume (closedBall (0 : E3) 1) = V := by simp [V]
  have hvol3 : volume (closedBall (0 : E3) 3) = 27 * V := by norm_num [V]
  rw [hvol1, hvol3] at havg
  calc
    _ = V⁻¹ * (V * eLpNorm (conv K f) 3 volume ^ 3) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hV0 hVtop, one_mul]
    _ ≤ V⁻¹ * (B * (27 * V * eLpNorm f 3 volume ^ 3)) := mul_le_mul_right havg _
    _ = _ := by
      calc
        _ = (V⁻¹ * V) * (27 * B * eLpNorm f 3 volume ^ 3) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel hV0 hVtop, one_mul]

/-- A compact radius-two kernel inherits a global `L³` bound from planar inputs
in the radius-three ball, with an absolute loss of ten. -/
theorem convolution_bound_of_planar {K : E3 → ℂ} (hKm : Measurable K)
    (hKs : ∀ w, 2 < ‖w‖ → K w = 0)
    (hbound : ∃ B : ℝ, ∀ w, ‖K w‖ ≤ B) (A : ℝ≥0∞)
    (hplanar : ∀ g : E2 → ℂ, MemLp g 3 volume →
      (∀ v, 3 < ‖v‖ → g v = 0) → eLpNorm (planar K g) 3 volume ≤ A * eLpNorm g 3 volume)
    {f : E3 → ℂ} (hf : Measurable f) (hflp : MemLp f 3 volume) :
    eLpNorm (conv K f) 3 volume ≤ 10 * A * eLpNorm f 3 volume := by
  have hc := global_cube_of_local_cube hKm hKs (36 * A ^ 3)
    (fun g hgm hglp hgs => bounded_input_of_planar hKm hbound A hplanar hgm hglp hgs) hf hflp
  apply (ENNReal.pow_le_pow_left_iff (n := 3) (by decide)).mp
  calc
    _ ≤ 27 * (36 * A ^ 3) * eLpNorm f 3 volume ^ 3 := hc
    _ ≤ (10 * A * eLpNorm f 3 volume) ^ 3 := by
      simp only [mul_pow]
      have hnum : (27 : ℝ≥0∞) * 36 ≤ 10 ^ 3 := by norm_num
      simpa only [mul_assoc] using mul_le_mul_left (mul_le_mul_left hnum (A ^ 3))
        (eLpNorm f 3 volume ^ 3)

/-- The same convolution bound for arbitrary almost everywhere measurable inputs. -/
theorem convolution_bound_of_planar_ae {K : E3 → ℂ} (hKm : Measurable K)
    (hKs : ∀ w, 2 < ‖w‖ → K w = 0)
    (hbound : ∃ B : ℝ, ∀ w, ‖K w‖ ≤ B) (A : ℝ≥0∞)
    (hplanar : ∀ g : E2 → ℂ, MemLp g 3 volume →
      (∀ v, 3 < ‖v‖ → g v = 0) → eLpNorm (planar K g) 3 volume ≤ A * eLpNorm g 3 volume)
    {f : E3 → ℂ} (hf : MemLp f 3 volume) :
    eLpNorm (conv K f) 3 volume ≤ 10 * A * eLpNorm f 3 volume := by
  let f' := hf.aestronglyMeasurable.mk f
  have hff' : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hmeas : Measurable f' := hf.aestronglyMeasurable.measurable_mk
  have hflp' : MemLp f' 3 volume := by
    change eLpNorm f' 3 volume < ∞
    rw [← eLpNorm_congr_ae hff']
    exact hf
  have heq : conv K f = conv K f' := by
    funext z
    exact integral_congr_ae (hff'.mono fun y hy => congrArg (fun q => K (z - y) * q) hy)
  rw [heq, eLpNorm_congr_ae hff']
  exact convolution_bound_of_planar hKm hKs hbound A hplanar hmeas hflp'

end Submission.Obl.br3_unit_shell_localization
