import Mathlib

open MeasureTheory Set

namespace Submission.Obl.br3_continuous_normal_strip_l2

set_option backward.isDefEq.respectTransparency false

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Integrable tangential decay used by the strip kernel. -/
noncomputable def tangentDecay (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹

theorem tangentDecay_nonneg (t : ℝ) : 0 ≤ tangentDecay t := by
  unfold tangentDecay
  positivity

theorem integrable_tangentDecay : Integrable tangentDecay := integrable_inv_one_add_sq

theorem integrable_tangentDecay_scaled {s : ℝ} (hs : 0 < s) (a : ℝ) :
    Integrable (fun t : ℝ => tangentDecay ((t - a) / s)) := by
  have hi := (integrable_comp_mul_left_iff tangentDecay (inv_ne_zero hs.ne')).mpr
    integrable_tangentDecay
  simpa only [div_eq_mul_inv, mul_comm] using hi.comp_sub_right a

theorem integral_tangentDecay_scaled {s : ℝ} (hs : 0 < s) (a : ℝ) :
    (∫ t : ℝ, tangentDecay ((t - a) / s)) = s * ∫ t, tangentDecay t := by
  rw [integral_sub_right_eq_self (fun t : ℝ => tangentDecay (t / s)) a]
  rw [Measure.integral_comp_div, abs_of_pos hs, smul_eq_mul]

/-- Coordinates in an arbitrary orthonormal frame, with the product Lebesgue measure. -/
noncomputable def frameCoordinates (U : Plane →ₗᵢ[ℝ] Plane) : Plane ≃ᵐ ℝ × ℝ :=
  ((U.toLinearIsometryEquiv rfl).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans MeasurableEquiv.finTwoArrow

theorem frameCoordinates_apply (U : Plane →ₗᵢ[ℝ] Plane) (v : Plane) :
    frameCoordinates U v = ((U v) 0, (U v) 1) := rfl

theorem measurePreserving_frameCoordinates (U : Plane →ₗᵢ[ℝ] Plane) :
    MeasurePreserving (frameCoordinates U) volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    ((PiLp.volume_preserving_ofLp (Fin 2)).comp
      (LinearIsometryEquiv.measurePreserving (U.toLinearIsometryEquiv rfl)))

/-- The two unit directions of the chosen frame. -/
noncomputable def frameDirection (U : Plane →ₗᵢ[ℝ] Plane) (i : Fin 2) : Plane :=
  (U.toLinearIsometryEquiv rfl).symm (EuclideanSpace.single i 1)

theorem apply_frameDirection (U : Plane →ₗᵢ[ℝ] Plane) (i : Fin 2) :
    U (frameDirection U i) = EuclideanSpace.single i 1 :=
  (U.toLinearIsometryEquiv rfl).apply_symm_apply _

theorem norm_frameDirection (U : Plane →ₗᵢ[ℝ] Plane) (i : Fin 2) :
    ‖frameDirection U i‖ = 1 := by simp [frameDirection]

theorem inner_frameDirection (U : Plane →ₗᵢ[ℝ] Plane) (v : Plane) (i : Fin 2) :
    inner ℝ v (frameDirection U i) = (U v) i := by
  have h := (U.toLinearIsometryEquiv rfl).inner_map_map v (frameDirection U i)
  simpa [frameDirection, EuclideanSpace.inner_single_right] using h.symm

theorem frameDirection_orthogonal (U : Plane →ₗᵢ[ℝ] Plane) :
    inner ℝ (frameDirection U 0) (frameDirection U 1) = 0 := by
  rw [inner_frameDirection]
  simp [frameDirection, ← LinearIsometry.coe_toLinearIsometryEquiv]

theorem frameCoordinates_symm_apply (U : Plane →ₗᵢ[ℝ] Plane) (p : ℝ × ℝ) :
    (frameCoordinates U).symm p = p.1 • frameDirection U 0 + p.2 • frameDirection U 1 := by
  apply (frameCoordinates U).injective
  rw [MeasurableEquiv.apply_symm_apply, frameCoordinates_apply]
  simp [map_add, map_smul, apply_frameDirection, PiLp.add_apply,
    PiLp.smul_apply]

/-- Removing the tangent component leaves precisely the normal component. -/
theorem norm_frame_tangent_residual (U : Plane →ₗᵢ[ℝ] Plane) (v : Plane) :
    ‖v - (U v) 0 • frameDirection U 0‖ = |(U v) 1| := by
  have h := frameCoordinates_symm_apply U (frameCoordinates U v)
  rw [MeasurableEquiv.symm_apply_apply, frameCoordinates_apply] at h
  have he : v - (U v) 0 • frameDirection U 0 = (U v) 1 • frameDirection U 1 := by
    calc
      _ = ((U v) 0 • frameDirection U 0 + (U v) 1 • frameDirection U 1) -
          (U v) 0 • frameDirection U 0 := congrArg (fun z => z - (U v) 0 • frameDirection U 0) h
      _ = _ := add_sub_cancel_left _ _
  rw [he, norm_smul, norm_frameDirection, mul_one, Real.norm_eq_abs]

theorem integrable_tangentDecay_strip {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      tangentDecay ((p.1 - a) / s) * (Icc (b - s) (b + s)).indicator (fun _ => (1 : ℝ)) p.2) := by
  exact (integrable_tangentDecay_scaled hs a).mul_prod
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (C := (1 : ℝ))
        (measure_Icc_lt_top : volume (Icc (b - s) (b + s)) < ⊤).ne))

theorem integral_tangentDecay_strip {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    (∫ p : ℝ × ℝ,
      tangentDecay ((p.1 - a) / s) * (Icc (b - s) (b + s)).indicator (fun _ => (1 : ℝ)) p.2) =
        2 * s ^ 2 * ∫ t, tangentDecay t := by
  have hprod := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun t : ℝ => tangentDecay ((t - a) / s))
    ((Icc (b - s) (b + s)).indicator (fun _ => (1 : ℝ)))
  change (∫ p : ℝ × ℝ,
      tangentDecay ((p.1 - a) / s) * (Icc (b - s) (b + s)).indicator (fun _ => (1 : ℝ)) p.2
      ∂(volume : Measure ℝ).prod volume) = _
  rw [hprod, integral_tangentDecay_scaled hs a,
    integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ b + s - (b - s))]
  simp only [smul_eq_mul, mul_one]
  ring

/-- A velocity strip of prescribed normal half-width. -/
def normalStrip (U : Plane →ₗᵢ[ℝ] Plane) (V : Plane) (s : ℝ) : Set Plane :=
  {v | |(U (v - V)) 1| ≤ s}

theorem measurableSet_normalStrip (U : Plane →ₗᵢ[ℝ] Plane) (V : Plane) (s : ℝ) :
    MeasurableSet (normalStrip U V s) := by
  have hc : Continuous fun v : Plane => |(U (v - V)) 1| :=
    ((PiLp.continuous_apply 2 _ 1).comp (U.continuous.comp
      (continuous_id.sub continuous_const))).abs
  exact (isClosed_le hc continuous_const).measurableSet

theorem tangentDecay_normalStrip (U : Plane →ₗᵢ[ℝ] Plane) (V v : Plane)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun w => tangentDecay ((U (w - v)) 0 / s)) (normalStrip U V s) ∧
      (∫ w in normalStrip U V s, tangentDecay ((U (w - v)) 0 / s)) =
        2 * s ^ 2 * ∫ t, tangentDecay t := by
  let G : ℝ × ℝ → ℝ := fun p =>
    tangentDecay ((p.1 - (U v) 0) / s) *
      (Icc ((U V) 1 - s) ((U V) 1 + s)).indicator (fun _ => (1 : ℝ)) p.2
  have hG : Integrable G := integrable_tangentDecay_strip hs _ _
  have hset (w : Plane) :
      w ∈ normalStrip U V s ↔ (frameCoordinates U w).2 ∈ Icc ((U V) 1 - s) ((U V) 1 + s) := by
    simp only [normalStrip, mem_ofPred_eq, frameCoordinates_apply, mem_Icc,
      map_sub, PiLp.sub_apply, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hfun : (normalStrip U V s).indicator (fun w => tangentDecay ((U (w - v)) 0 / s)) =
      G ∘ frameCoordinates U := by
    funext w
    by_cases hw : w ∈ normalStrip U V s
    · have hw' : (U w) 1 ∈ Icc ((U V) 1 - s) ((U V) 1 + s) := (hset w).mp hw
      simp only [indicator_of_mem hw, Function.comp_apply, G, frameCoordinates_apply,
        indicator_of_mem hw', mul_one, map_sub, PiLp.sub_apply]
    · have hw' : (U w) 1 ∉ Icc ((U V) 1 - s) ((U V) 1 + s) := mt (hset w).mpr hw
      simp only [indicator_of_notMem hw, Function.comp_apply, G, frameCoordinates_apply,
        indicator_of_notMem hw', mul_zero]
  have hGc : Integrable (G ∘ frameCoordinates U) :=
    ((measurePreserving_frameCoordinates U).integrable_comp_emb
      (frameCoordinates U).measurableEmbedding).mpr hG
  constructor
  · exact (integrable_indicator_iff (measurableSet_normalStrip U V s)).mp (hfun.symm ▸ hGc)
  · rw [← integral_indicator (measurableSet_normalStrip U V s), hfun]
    calc
      _ = ∫ p, G p := (measurePreserving_frameCoordinates U).integral_comp
        (frameCoordinates U).measurableEmbedding G
      _ = _ := integral_tangentDecay_strip hs _ _

/-- Integrating a tangentially decaying kernel over any subset of a normal strip
costs two powers of the strip scale. -/
theorem integral_kernel_on_strip_le (U : Plane →ₗᵢ[ℝ] Plane) (V v : Plane)
    {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B) {D : Set Plane}
    (hD : MeasurableSet D) (hDs : D ⊆ normalStrip U V s)
    (K : Plane → ℂ) (hKm : AEStronglyMeasurable K (volume.restrict D))
    (hK : ∀ w ∈ D, ‖K w‖ ≤ B * tangentDecay ((U (w - v)) 0 / s)) :
    (∫ w in D, ‖K w‖) ≤ B * (2 * s ^ 2 * ∫ t, tangentDecay t) := by
  obtain ⟨hgi, hge⟩ := tangentDecay_normalStrip U V v hs
  have hgiD := hgi.mono_set hDs
  have hb : ∀ᵐ w ∂volume.restrict D, ‖K w‖ ≤ B * tangentDecay ((U (w - v)) 0 / s) :=
    (ae_restrict_iff' hD).mpr (Filter.Eventually.of_forall hK)
  have hKi : Integrable (fun w => ‖K w‖) (volume.restrict D) :=
    (hgiD.const_mul B).mono' hKm.norm (by simpa only [norm_norm] using hb)
  calc
    _ ≤ ∫ w in D, B * tangentDecay ((U (w - v)) 0 / s) :=
      integral_mono_ae hKi (hgiD.const_mul B) hb
    _ = B * ∫ w in D, tangentDecay ((U (w - v)) 0 / s) := integral_const_mul _ _
    _ ≤ B * ∫ w in normalStrip U V s, tangentDecay ((U (w - v)) 0 / s) := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact integral_mono_measure (Measure.restrict_mono_set volume hDs)
        (Filter.Eventually.of_forall fun w => tangentDecay_nonneg _) hgi
    _ = _ := by rw [hge]

end Submission.Obl.br3_continuous_normal_strip_l2
