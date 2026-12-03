import Submission.Obl.br3_weak_contact_tangential_trace_identity.Trace
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Interface
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.TimeTrace

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection.TraceTransfer

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal Pointwise

/-- The unit half-ball API is imported from accepted obligation o127. -/
abbrev sideDomain (p : ℝ) (k : Fin 2) : Set (ℝ × ℝ) :=
  Submission.Obl.br3_weak_contact_tangential_trace_identity.sideDomain p k

abbrev HasSideTrace (g : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) (p t : ℝ) (k : Fin 2) : Prop :=
  Submission.Obl.br3_weak_contact_tangential_trace_identity.HasSideTrace g x p t k

theorem sideDomain_finite (p : ℝ) (k : Fin 2) : volume (sideDomain p k) < ∞ :=
  Submission.Obl.br3_weak_contact_tangential_trace_identity.sideDomain_finite p k

theorem integrableOn_error {g : (ℝ × ℝ) → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ q, |g q| ≤ M) (x : ℝ × ℝ) (h t : ℝ)
    {E : Set (ℝ × ℝ)} (hE : volume E < ∞) :
    IntegrableOn (fun q => |g (x + h • q) - t|) E :=
  Submission.Obl.br3_weak_contact_tangential_trace_identity.integrableOn_error hg hM x h t hE

/-- Translation and dilation of a plane set, with the exact area factor. -/
theorem setIntegral_affine_image (f : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ)
    {h : ℝ} (hh : 0 < h) (E : Set (ℝ × ℝ)) :
    (∫ y in (fun q => x + h • q) '' E, f y) =
      h ^ 2 * ∫ q in E, f (x + h • q) := by
  have hset : (fun q => x + h • q) '' E =
      (fun q => x + q) '' (h • E) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨h • q, ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, rfl⟩
  rw [hset, (measurePreserving_add_left volume x).setIntegral_image_emb
    (measurableEmbedding_addLeft x)]
  have hs := Measure.setIntegral_comp_smul_of_pos volume (fun q => f (x + q)) E hh
  simp only [Module.finrank_prod, Module.finrank_self, show 1 + 1 = 2 from rfl,
    smul_eq_mul] at hs
  rw [hs, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh.ne'), one_mul]

/-- The frozen half-ball trace controls physical errors on any shrinking sets
inside a fixed tangent side and a ball of radius proportional to the scale. -/
theorem halfTrace_on_shrinking_sets {g : (ℝ × ℝ) → ℝ}
    {i u p t : ℝ} {k : Fin 2} (ht : HalfTrace g i u p t k)
    (hg : Measurable g) {M : ℝ} (hM : ∀ q, |g q| ≤ M)
    {E : ℝ → Set (ℝ × ℝ)} {R : ℝ} (hR : 0 < R)
    (hE : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ q ∈ E h,
      ‖q - (i, u)‖ < R * h ∧
        (if k = 0 then (q - (i, u)).1 + p * (q - (i, u)).2 < 0
         else 0 < (q - (i, u)).1 + p * (q - (i, u)).2)) :
    Tendsto (fun h : ℝ => (∫ q in E h, |g q - t|) / h ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let T : Set (ℝ × ℝ) := {q | ‖q‖ < R ∧
    (if k = 0 then q.1 + p * q.2 < 0 else 0 < q.1 + p * q.2)}
  have ht' : HasSideTrace g (i, u) p t k := ht
  have hlim : Tendsto (fun h : ℝ => ∫ q in T, |g ((i, u) + h • q) - t|)
      (𝓝[>] 0) (𝓝 0) :=
    Submission.Obl.br3_weak_contact_tangential_trace_identity.HasSideTrace.on_bounded_domain
      ht' hg hM hR (fun _ hq => hq)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with h
    exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg h)
  · filter_upwards [hE, self_mem_nhdsWithin] with h hEh hh
    have hh : 0 < h := hh
    let U : Set (ℝ × ℝ) := (fun q => (i, u) + h • q) '' T
    have hsub : E h ⊆ U := by
      intro q hq
      have hq' := hEh q hq
      refine ⟨h⁻¹ • (q - (i, u)), ⟨?_, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
        exact (inv_mul_lt_iff₀ hh).mpr (by simpa only [mul_comm h] using hq'.1)
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show h⁻¹ * (q - (i, u)).1 + p * (h⁻¹ * (q - (i, u)).2) =
          h⁻¹ * ((q - (i, u)).1 + p * (q - (i, u)).2) by ring]
        split_ifs at hq' ⊢
        · exact mul_neg_of_pos_of_neg (inv_pos.mpr hh) hq'.2
        · exact mul_pos (inv_pos.mpr hh) hq'.2
      · change (i, u) + h • (h⁻¹ • (q - (i, u))) = q
        rw [smul_inv_smul₀ hh.ne']
        abel
    have hfinite : volume U < ∞ := by
      apply lt_of_le_of_lt (measure_mono (t := Metric.ball (i, u) (h * R)) ?_) measure_ball_lt_top
      rintro q ⟨v, hv, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hh]
      exact mul_lt_mul_of_pos_left hv.1 hh
    have hgi : IntegrableOn (fun q => |g q - t|) U := by
      simpa only [one_smul, zero_add] using integrableOn_error hg hM (0 : ℝ × ℝ) 1 t hfinite
    have hle := setIntegral_mono_set hgi (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hsub)
    apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
    have heq := setIntegral_affine_image (fun q => |g q - t|) (i, u) hh T
    dsimp only [U] at hle
    rw [heq] at hle
    simpa only [mul_comm] using hle

/-- Time-rate Lebesgue errors have the same normalized control on arbitrary
shrinking plane regions, without a side restriction. -/
theorem timeMeanTrace_on_shrinking_sets {g : ℝ → ℝ} {i u : ℝ}
    (ht : HasTimeMeanTrace g u) (hg : Measurable g)
    {M : ℝ} (hM : ∀ v, |g v| ≤ M)
    {E : ℝ → Set (ℝ × ℝ)} {R : ℝ} (hR : 0 < R)
    (hE : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ q ∈ E h, ‖q - (i, u)‖ < R * h) :
    Tendsto (fun h : ℝ => (∫ q in E h, |g q.2 - g u|) / h ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let T : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hlim : Tendsto
      (fun h : ℝ => ∫ q in T, |g (((i, u) + h • q).2) - g u|)
      (𝓝[>] 0) (𝓝 0) := by
    have hline := (ht.rescaled_interval hR).const_mul (2 * R)
    simp only [mul_zero] at hline
    convert hline using 1
    funext h
    have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := volume)
      (fun _ : ℝ => (1 : ℝ)) (fun v => |g (u + h * v) - g u|) (Icc (-R) R) (Icc (-R) R)
    simp only [one_mul] at hprod
    change (∫ q in Icc (-R) R ×ˢ Icc (-R) R, |g (u + h * q.2) - g u|
      ∂(volume : Measure ℝ).prod volume) = _
    rw [hprod, setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -R ≤ R),
      smul_eq_mul, mul_one]
    congr 1
    ring
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with h
    exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg h)
  · filter_upwards [hE, self_mem_nhdsWithin] with h hEh hh
    have hh : 0 < h := hh
    let U : Set (ℝ × ℝ) := (fun q => (i, u) + h • q) '' T
    have hsub : E h ⊆ U := by
      intro q hq
      have hn : ‖h⁻¹ • (q - (i, u))‖ < R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
        exact (inv_mul_lt_iff₀ hh).mpr (by simpa only [mul_comm h] using hEh q hq)
      refine ⟨h⁻¹ • (q - (i, u)), ?_, ?_⟩
      · exact ⟨abs_le.mp ((norm_fst_le _).trans hn.le),
          abs_le.mp ((norm_snd_le _).trans hn.le)⟩
      · change (i, u) + h • (h⁻¹ • (q - (i, u))) = q
        rw [smul_inv_smul₀ hh.ne']
        abel
    have hfinite : volume U < ∞ :=
      ((isCompact_Icc.prod isCompact_Icc).image
        (continuous_const.add (continuous_id.const_smul h))).measure_lt_top
    have hgi : IntegrableOn (fun q => |g q.2 - g u|) U := by
      simpa only [one_smul, zero_add, Function.comp_def] using integrableOn_error (hg.comp measurable_snd)
        (fun q => hM q.2) (0 : ℝ × ℝ) 1 (g u) hfinite
    have hle := setIntegral_mono_set hgi (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hsub)
    apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
    have heq := setIntegral_affine_image (fun q => |g q.2 - g u|) (i, u) hh T
    dsimp only [U] at hle
    rw [heq] at hle
    simpa only [mul_comm] using hle


end Submission.Obl.br3_obstacle_inward_rate_tuple_selection.TraceTransfer
