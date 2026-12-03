import Mathlib

namespace Submission.Obl.br3_weak_contact_tangential_trace_identity

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal Pointwise

/-- The fixed tangent half-ball in the statement. -/
def sideDomain (p : ℝ) (k : Fin 2) : Set (ℝ × ℝ) :=
  {q | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p * q.2 < 0 else 0 < q.1 + p * q.2)}

/-- Strong mean trace on a fixed tangent half-ball. -/
def HasSideTrace (g : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) (p t : ℝ) (k : Fin 2) : Prop :=
  Tendsto (fun h : ℝ => ∫ q in sideDomain p k, |g (x + h • q) - t|)
    (𝓝[>] 0) (𝓝 0)

lemma sideDomain_subset_ball (p : ℝ) (k : Fin 2) :
    sideDomain p k ⊆ Metric.ball 0 1 := by
  intro q hq
  simpa only [Metric.mem_ball, dist_zero_right] using hq.1

lemma sideDomain_finite (p : ℝ) (k : Fin 2) :
    volume (sideDomain p k) < ∞ :=
  (measure_mono (sideDomain_subset_ball p k)).trans_lt measure_ball_lt_top

lemma measurableSet_sideDomain (p : ℝ) (k : Fin 2) : MeasurableSet (sideDomain p k) := by
  unfold sideDomain
  split_ifs <;> measurability

lemma integrableOn_error {g : (ℝ × ℝ) → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ q, |g q| ≤ M) (x : ℝ × ℝ) (h t : ℝ)
    {E : Set (ℝ × ℝ)} (hE : volume E < ∞) :
    IntegrableOn (fun q => |g (x + h • q) - t|) E := by
  apply IntegrableOn.of_bound hE
    (((hg.comp (measurable_const.add (measurable_id.const_smul h))).sub_const t).abs.aestronglyMeasurable) (M + |t|)
  filter_upwards with q
  simpa only [Real.norm_eq_abs, abs_abs, Function.comp_apply, Pi.add_apply, Pi.smul_apply, id_eq] using
    (abs_sub (g (x + h • q)) t).trans (add_le_add (hM _) le_rfl)

/-- Changing the fixed radius preserves a strong mean trace. -/
theorem HasSideTrace.on_bounded_domain {g : (ℝ × ℝ) → ℝ}
    {x : ℝ × ℝ} {p t : ℝ} {k : Fin 2} (ht : HasSideTrace g x p t k)
    (hg : Measurable g) {M : ℝ} (hM : ∀ q, |g q| ≤ M)
    {E : Set (ℝ × ℝ)} {R : ℝ} (hR : 0 < R)
    (hE : ∀ q ∈ E, ‖q‖ < R ∧
      (if k = 0 then q.1 + p * q.2 < 0 else 0 < q.1 + p * q.2)) :
    Tendsto (fun h : ℝ => ∫ q in E, |g (x + h • q) - t|)
      (𝓝[>] 0) (𝓝 0) := by
  have hsub : E ⊆ R • sideDomain p k := by
    intro q hq
    refine ⟨R⁻¹ • q, ?_, smul_inv_smul₀ hR.ne' q⟩
    have hq' := hE q hq
    constructor
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact (inv_mul_lt_iff₀ hR).mpr (by simpa using hq'.1)
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show R⁻¹ * q.1 + p * (R⁻¹ * q.2) = R⁻¹ * (q.1 + p * q.2) by ring]
      split_ifs at hq' ⊢
      · exact mul_neg_of_pos_of_neg (inv_pos.mpr hR) hq'.2
      · exact mul_pos (inv_pos.mpr hR) hq'.2
  have hfinite : volume (R • sideDomain p k) < ∞ := by
    apply lt_of_le_of_lt (measure_mono (t := Metric.ball 0 R) ?_) measure_ball_lt_top
    rintro q ⟨v, hv, rfl⟩
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    nlinarith [hv.1]
  have hscale (h : ℝ) :
      (∫ q in R • sideDomain p k, |g (x + h • q) - t|) =
        R ^ 2 * ∫ q in sideDomain p k, |g (x + (h * R) • q) - t| := by
    have hs := Measure.setIntegral_comp_smul_of_pos volume
      (fun q => |g (x + h • q) - t|) (sideDomain p k) hR
    simp only [Module.finrank_prod, Module.finrank_self, show 1 + 1 = 2 from rfl,
      smul_eq_mul] at hs
    have hh : (fun q => |g (x + h • R • q) - t|) =
        (fun q => |g (x + (h * R) • q) - t|) := by
      ext q
      rw [smul_smul]
    rw [hh] at hs
    calc
      (∫ q in R • sideDomain p k, |g (x + h • q) - t|) =
          R ^ 2 * ((R ^ 2)⁻¹ * ∫ q in R • sideDomain p k, |g (x + h • q) - t|) := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
      _ = _ := by rw [← hs]
  have hmul : Tendsto (fun h : ℝ => h * R) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (by fun_prop : ContinuousAt (fun h : ℝ => h * R) 0))
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_pos hh hR
  have hlim := (ht.comp hmul).const_mul (R ^ 2)
  simp only [mul_zero, Function.comp_apply] at hlim
  apply squeeze_zero
    (fun h => integral_nonneg (fun _ => abs_nonneg _))
    (fun h => ?_) hlim
  rw [← hscale]
  exact setIntegral_mono_set (integrableOn_error hg hM x h t hfinite)
    (Eventually.of_forall (fun _ => abs_nonneg _)) (Eventually.of_forall hsub)

/-- Components with zero coefficient require no trace. -/
theorem hasSideTrace_weighted_sum {n : ℕ} {a : Fin n → (ℝ × ℝ) → ℝ}
    {D : (ℝ × ℝ) → ℝ} (ha : ∀ j, Measurable (a j)) (hD : Measurable D)
    (haBound : ∀ j, ∃ M : ℝ, ∀ q, |a j q| ≤ M)
    (hDBound : ∃ M : ℝ, ∀ q, |D q| ≤ M)
    {x : ℝ × ℝ} {p : ℝ} {k : Fin 2} (w A : Fin n → ℝ) (d : ℝ)
    (hat : ∀ j, w j ≠ 0 → HasSideTrace (a j) x p (A j) k)
    (hDt : HasSideTrace D x p d k) :
    HasSideTrace (fun q => (∑ j, w j * a j q) + D q) x p
      ((∑ j, w j * A j) + d) k := by
  classical
  let ea (j : Fin n) (h : ℝ) := ∫ q in sideDomain p k, |a j (x + h • q) - A j|
  let eD (h : ℝ) := ∫ q in sideDomain p k, |D (x + h • q) - d|
  have hta (j : Fin n) : Tendsto (fun h => |w j| * ea j h) (𝓝[>] 0) (𝓝 0) := by
    by_cases hw : w j = 0
    · simp [hw]
    · simpa only [mul_zero] using (hat j hw).const_mul |w j|
  have hlim : Tendsto (fun h => (∑ j, |w j| * ea j h) + eD h)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun j _ => hta j)).add hDt
  have hbound (q : ℝ × ℝ) :
      |((∑ j, w j * a j q) + D q) - ((∑ j, w j * A j) + d)| ≤
        (∑ j, |w j| * |a j q - A j|) + |D q - d| := by
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    calc
      |(∑ j, (w j * a j q - w j * A j)) + (D q - d)| ≤
          |∑ j, (w j * a j q - w j * A j)| + |D q - d| := abs_add_le _ _
      _ ≤ (∑ j, |w j * a j q - w j * A j|) + |D q - d| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
      _ = _ := by simp only [← mul_sub, abs_mul]
  have hmeas : Measurable (fun q => (∑ j, w j * a j q) + D q) := by fun_prop
  unfold HasSideTrace
  apply squeeze_zero (fun h => integral_nonneg (fun _ => abs_nonneg _)) (fun h => ?_) hlim
  have hai (j : Fin n) : IntegrableOn (fun q => |a j (x + h • q) - A j|)
      (sideDomain p k) := by
    obtain ⟨M, hM⟩ := haBound j
    exact integrableOn_error (ha j) hM x h (A j) (sideDomain_finite p k)
  have hDi : IntegrableOn (fun q => |D (x + h • q) - d|) (sideDomain p k) := by
    obtain ⟨M, hM⟩ := hDBound
    exact integrableOn_error hD hM x h d (sideDomain_finite p k)
  have hsi : IntegrableOn (fun q => ∑ j, |w j| * |a j (x + h • q) - A j|)
      (sideDomain p k) := integrable_finsetSum _ (fun j _ => (hai j).const_mul _)
  have hEi := hsi.add hDi
  have hfi : IntegrableOn
      (fun q => |((∑ j, w j * a j (x + h • q)) + D (x + h • q)) -
        ((∑ j, w j * A j) + d)|) (sideDomain p k) := by
    apply hEi.mono'
      (((hmeas.comp (measurable_const.add (measurable_id.const_smul h))).sub_const _).abs.aestronglyMeasurable)
    filter_upwards with q
    simpa only [Real.norm_eq_abs, abs_abs, Function.comp_apply, Pi.add_apply, Pi.smul_apply, id_eq]
      using hbound (x + h • q)
  calc
    _ ≤ ∫ q in sideDomain p k,
        (∑ j, |w j| * |a j (x + h • q) - A j|) + |D (x + h • q) - d| :=
      integral_mono_ae hfi hEi (Eventually.of_forall (fun q => hbound (x + h • q)))
    _ = _ := by
      rw [integral_add hsi hDi, integral_finsetSum _ (fun j _ => (hai j).const_mul _)]
      simp only [integral_const_mul, ea, eD]

end Submission.Obl.br3_weak_contact_tangential_trace_identity
