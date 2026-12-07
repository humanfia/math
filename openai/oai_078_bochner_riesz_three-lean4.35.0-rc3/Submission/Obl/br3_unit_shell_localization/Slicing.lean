import Submission.Obl.br3_unit_shell_localization.Basic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Submission.Obl.br3_unit_shell_localization

/-- Finiteness of the cubic integral passes to almost every planar section. -/
theorem memLp_slices {F : ℝ × E2 → ℂ} (hF : Measurable F)
    (hFlp : MemLp F 3 volume) :
    ∀ᵐ t : ℝ, MemLp (fun v : E2 => F (t, v)) 3 volume := by
  have hm : Measurable (fun q : ℝ × E2 => ‖F q‖ₑ ^ 3) := hF.enorm.pow_const 3
  have hfin : (∫⁻ t : ℝ, ∫⁻ v : E2, ‖F (t, v)‖ₑ ^ 3) ≠ ∞ := by
    rw [← lintegral_prod _ hm.aemeasurable, ← Measure.volume_eq_prod,
      ← eLpNorm_cube hFlp.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hFlp.ne
  filter_upwards [ae_lt_top hm.lintegral_prod_right' hfin] with t ht
  have htmeas : Measurable (fun v : E2 => F (t, v)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  change eLpNorm (fun v : E2 => F (t, v)) 3 volume < ∞
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    htmeas.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ht.ne

theorem enorm_integral_cube_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℂ} (hh : AEStronglyMeasurable h μ) :
    ‖∫ t, h t ∂μ‖ₑ ^ 3 ≤ μ univ ^ 2 * ∫⁻ t, ‖h t‖ₑ ^ 3 ∂μ := by
  calc
    _ ≤ (∫⁻ t, ‖h t‖ₑ ∂μ) ^ 3 :=
      ENNReal.pow_le_pow_left (enorm_integral_le_lintegral_enorm h)
    _ ≤ _ := by
      simpa using Submission.Lib.BR3Convolution.lintegral_mul_cube_le
        (μ := μ) (k := fun _ => 1) aemeasurable_const hh.enorm

theorem integrable_of_memLp_ball {f : E3 → ℂ} (hf : MemLp f 3 volume)
    (hs : ∀ y, 3 < ‖y‖ → f y = 0) : Integrable f := by
  apply (hf.locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall (0 : E3) 3) |>.integrable_of_forall_notMem_eq_zero
  intro y hy
  apply hs
  simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy

theorem conv_eq_integral_planar {K f : E3 → ℂ} (hK : Measurable K)
    (hf : Integrable f) (hbound : ∃ B : ℝ, ∀ w, ‖K w‖ ≤ B) (z : E3) :
    conv K f z = ∫ t : ℝ, planar K (fun v => f (split (t, v))) (z - axis t) := by
  obtain ⟨B, hB⟩ := hbound
  have hint : Integrable (fun y => K (z - y) * f y) :=
    hf.bdd_mul (hK.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hB (z - y))
  rw [conv, ← measurePreserving_split.integral_comp' (fun y => K (z - y) * f y)]
  calc
    _ = ∫ t : ℝ, ∫ v : E2, K (z - split (t, v)) * f (split (t, v)) :=
      integral_prod _ (measurePreserving_split.integrable_comp_emb
        split.measurableEmbedding |>.mpr hint)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with t
      apply integral_congr_ae
      filter_upwards [] with v
      congr 2
      rw [split_apply]
      abel

theorem measurable_slice_output {K : E3 → ℂ} {F : ℝ × E2 → ℂ}
    (hK : Measurable K) (hF : Measurable F) :
    Measurable (fun q : E3 × ℝ => planar K (fun v => F (q.2, v)) (q.1 - axis q.2)) := by
  have hm : Measurable (fun p : (E3 × ℝ) × E2 =>
      K (p.1.1 - axis p.1.2 - plane p.2) * F (p.1.2, p.2)) := by
    exact (hK.comp ((measurable_fst.fst.sub
      (continuous_axis.measurable.comp measurable_fst.snd)).sub
      (continuous_plane.measurable.comp measurable_snd))).mul
        (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Slicing an input in the radius-three ball loses only a fixed factor. -/
theorem bounded_input_of_planar {K : E3 → ℂ} (hK : Measurable K)
    (hbound : ∃ B : ℝ, ∀ w, ‖K w‖ ≤ B) (A : ℝ≥0∞)
    (hplanar : ∀ g : E2 → ℂ, MemLp g 3 volume →
      (∀ v, 3 < ‖v‖ → g v = 0) → eLpNorm (planar K g) 3 volume ≤ A * eLpNorm g 3 volume)
    {f : E3 → ℂ} (hf : Measurable f) (hflp : MemLp f 3 volume)
    (hs : ∀ y, 3 < ‖y‖ → f y = 0) :
    eLpNorm (conv K f) 3 volume ^ 3 ≤ 36 * A ^ 3 * eLpNorm f 3 volume ^ 3 := by
  let F : ℝ × E2 → ℂ := f ∘ split
  have hF : Measurable F := hf.comp split.measurable
  have hFlp : MemLp F 3 volume := hflp.comp_measurePreserving measurePreserving_split
  have hsF (t : ℝ) (v : E2) (hv : 3 < ‖v‖) : F (t, v) = 0 :=
    hs _ (hv.trans_le (norm_le_norm_split t v))
  have htF (t : ℝ) (ht : t ∉ Icc (-3 : ℝ) 3) (v : E2) : F (t, v) = 0 := by
    apply hs
    have habs : 3 < |t| := by
      exact lt_of_not_ge (fun h => ht (abs_le.mp h))
    exact habs.trans_le (abs_le_norm_split t v)
  let H : E3 × ℝ → ℂ := fun q => planar K (fun v => F (q.2, v)) (q.1 - axis q.2)
  have hH : Measurable H := measurable_slice_output hK hF
  have heq (z : E3) : conv K f z = ∫ t in Icc (-3 : ℝ) 3, H (z, t) := by
    rw [conv_eq_integral_planar hK (integrable_of_memLp_ball hflp hs) hbound]
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro t ht
    change (∫ v : E2, K (z - axis t - plane v) * F (t, v)) = 0
    simp only [htF t ht, mul_zero, integral_zero]
  have hpoint (z : E3) : ‖conv K f z‖ₑ ^ 3 ≤
      36 * ∫⁻ t in Icc (-3 : ℝ) 3, ‖H (z, t)‖ₑ ^ 3 := by
    rw [heq]
    have hmz : Measurable (fun t : ℝ => H (z, t)) :=
      hH.comp (measurable_const.prodMk measurable_id)
    have hh := enorm_integral_cube_le (μ := volume.restrict (Icc (-3 : ℝ) 3))
      hmz.aestronglyMeasurable.restrict
    norm_num at hh
    exact hh
  have hslice : ∀ᵐ t : ℝ, (∫⁻ z : E3, ‖H (z, t)‖ₑ ^ 3) ≤
      A ^ 3 * ∫⁻ v : E2, ‖F (t, v)‖ₑ ^ 3 := by
    filter_upwards [memLp_slices hF hFlp] with t ht
    have hgm : Measurable (fun v : E2 => F (t, v)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have hpm := measurable_planar hK hgm
    have hb := pow_le_pow_left' (hplanar _ ht (hsF t)) 3
    rw [mul_pow, eLpNorm_cube hpm.aestronglyMeasurable,
      eLpNorm_cube ht.aestronglyMeasurable] at hb
    simpa only [H, lintegral_sub_right_eq_self
      (fun z => ‖planar K (fun v => F (t, v)) z‖ₑ ^ 3) (axis t)] using hb
  rw [eLpNorm_cube (measurable_conv hK hf).aestronglyMeasurable,
    eLpNorm_cube hflp.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ z : E3, 36 * ∫⁻ t in Icc (-3 : ℝ) 3, ‖H (z, t)‖ₑ ^ 3 :=
      lintegral_mono hpoint
    _ = 36 * ∫⁻ t in Icc (-3 : ℝ) 3, ∫⁻ z : E3, ‖H (z, t)‖ₑ ^ 3 := by
      rw [lintegral_const_mul _ (hH.enorm.pow_const 3).lintegral_prod_right',
        lintegral_lintegral_swap]
      exact (hH.enorm.pow_const 3).aemeasurable
    _ ≤ 36 * ∫⁻ t in Icc (-3 : ℝ) 3,
        A ^ 3 * ∫⁻ v : E2, ‖F (t, v)‖ₑ ^ 3 := by
      exact mul_le_mul_right (lintegral_mono_ae (ae_restrict_of_ae hslice)) _
    _ ≤ 36 * (A ^ 3 * ∫⁻ t : ℝ, ∫⁻ v : E2, ‖F (t, v)‖ₑ ^ 3) := by
      rw [lintegral_const_mul _ (hF.enorm.pow_const 3).lintegral_prod_right']
      exact mul_le_mul_right (mul_le_mul_right (setLIntegral_le_lintegral _ _) _) _
    _ = _ := by
      rw [← lintegral_prod _ (hF.enorm.pow_const 3).aemeasurable, ← Measure.volume_eq_prod]
      change 36 * (A ^ 3 * ∫⁻ q : ℝ × E2, ‖f (split q)‖ₑ ^ 3) = _
      rw [measurePreserving_split.lintegral_comp_emb split.measurableEmbedding
        (fun x : E3 => ‖f x‖ₑ ^ 3)]
      simp only [mul_assoc]

end Submission.Obl.br3_unit_shell_localization
