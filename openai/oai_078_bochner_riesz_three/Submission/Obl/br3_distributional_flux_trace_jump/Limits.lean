import Submission.Obl.br3_plane_mixed_measures_of_smooth_traces.LocalL1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.br3_distributional_flux_trace_jump

open Filter MeasureTheory Set Topology

noncomputable section

abbrev Plane := ℝ × ℝ

def halfBall (p : ℝ) (k : Fin 2) : Set Plane :=
  {q | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p * q.2 < 0 else 0 < q.1 + p * q.2)}

def stepField (p : ℝ) (T : Fin 2 → ℝ) (q : Plane) : ℝ :=
  if q.1 + p * q.2 < 0 then T 0 else T 1

lemma measurableSet_halfBall (p : ℝ) (k : Fin 2) : MeasurableSet (halfBall p k) := by
  unfold halfBall
  split_ifs
  · exact (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt (measurable_fst.add (measurable_const.mul measurable_snd)) measurable_const)
  · exact (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add (measurable_const.mul measurable_snd)))

lemma halfBall_subset_ball (p : ℝ) (k : Fin 2) : halfBall p k ⊆ Metric.ball 0 1 := by
  intro q hq
  simpa only [Metric.mem_ball, dist_zero_right] using hq.1

lemma measurable_stepField (p : ℝ) (T : Fin 2 → ℝ) : Measurable (stepField p T) := by
  exact Measurable.ite
    (measurableSet_lt (measurable_fst.add (measurable_const.mul measurable_snd)) measurable_const)
    measurable_const measurable_const

lemma abs_stepField_le (p : ℝ) (T : Fin 2 → ℝ) (q : Plane) :
    |stepField p T q| ≤ max |T 0| |T 1| := by
  unfold stepField
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma separating_line_null (p : ℝ) : volume {q : Plane | q.1 + p * q.2 = 0} = 0 := by
  let l : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + p • LinearMap.snd ℝ ℝ ℝ
  change volume (l.ker : Set Plane) = 0
  apply Measure.addHaar_submodule
  rw [Ne, LinearMap.ker_eq_top]
  intro h
  have h' := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f (1, 0)) h
  norm_num [l] at h'

lemma integral_ball_split (p : ℝ) {f : Plane → ℝ}
    (hf : IntegrableOn f (Metric.ball 0 1)) :
    (∫ q in Metric.ball 0 1, f q) =
      (∫ q in halfBall p 0, f q) + ∫ q in halfBall p 1, f q := by
  have heq : Metric.ball (0 : Plane) 1 =ᵐ[volume] halfBall p 0 ∪ halfBall p 1 := by
    have hne : ∀ᵐ q : Plane ∂volume, q.1 + p * q.2 ≠ 0 := by
      simpa only [ae_iff, not_not] using separating_line_null p
    filter_upwards [hne] with q hq
    simp only [Metric.mem_ball, dist_zero_right, mem_union, halfBall, mem_ofPred_eq,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    apply propext
    constructor
    · intro hb
      rcases lt_or_gt_of_ne hq with h | h
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, h⟩
    · rintro (h | h) <;> exact h.1
  rw [setIntegral_congr_set heq]
  apply setIntegral_union
  · rw [Set.disjoint_left]
    intro q h0 h1
    have h0' : q.1 + p * q.2 < 0 := by simpa [halfBall] using h0.2
    have h1' : 0 < q.1 + p * q.2 := by simpa [halfBall] using h1.2
    exact (lt_asymm h0' h1')
  · exact measurableSet_halfBall p 1
  · exact hf.mono_set (halfBall_subset_ball p 0)
  · exact hf.mono_set (halfBall_subset_ball p 1)

lemma integrableOn_stepField (p : ℝ) (T : Fin 2 → ℝ) {K : Set Plane} (hK : IsCompact K) :
    IntegrableOn (stepField p T) K :=
  br3_plane_mixed_measures_of_smooth_traces.integrableOn_bounded_measurable
    (measurable_stepField p T) (abs_stepField_le p T) hK

lemma integrableOn_blowup {g : Plane → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ q, |g q| ≤ M) (c : Plane) (h : ℝ) {K : Set Plane} (hK : IsCompact K) :
    IntegrableOn (fun q => g (c + h • q)) K := by
  have hm : Measurable (fun q : Plane => g (c + h • q)) := hg.comp (by fun_prop)
  exact br3_plane_mixed_measures_of_smooth_traces.integrableOn_bounded_measurable
    hm (fun q => hM _) hK

/-- Half-ball mean traces give the strong L1 blow-up limit on the unit ball. -/
lemma tendsto_integral_step_error {g : Plane → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ q, |g q| ≤ M) (c : Plane) (p : ℝ) (T : Fin 2 → ℝ)
    (htrace : ∀ k : Fin 2, Tendsto
      (fun h : ℝ => ∫ q in halfBall p k, |g (c + h • q) - T k|)
      (𝓝[Set.Ioi 0] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => ∫ q in Metric.ball 0 1, |g (c + h • q) - stepField p T q|)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have heq (h : ℝ) :
      (∫ q in Metric.ball 0 1, |g (c + h • q) - stepField p T q|) =
      (∫ q in halfBall p 0, |g (c + h • q) - T 0|) +
      (∫ q in halfBall p 1, |g (c + h • q) - T 1|) := by
    have hf : IntegrableOn (fun q => |g (c + h • q) - stepField p T q|)
        (Metric.closedBall 0 1) := by
      simpa only [IntegrableOn, Real.norm_eq_abs, Pi.sub_apply] using
        ((integrableOn_blowup hg hM c h (isCompact_closedBall 0 1)).sub
          (integrableOn_stepField p T (isCompact_closedBall 0 1))).norm
    rw [integral_ball_split p (hf.mono_set Metric.ball_subset_closedBall)]
    congr 1
    · apply setIntegral_congr_fun (measurableSet_halfBall p 0)
      intro q hq
      have hq' : q.1 + p * q.2 < 0 := by simpa [halfBall] using hq.2
      simp [stepField, hq']
    · apply setIntegral_congr_fun (measurableSet_halfBall p 1)
      intro q hq
      have hq' : 0 < q.1 + p * q.2 := by simpa [halfBall] using hq.2
      simp [stepField, not_lt_of_gt hq']
  simp_rw [heq]
  simpa only [add_zero] using (htrace 0).add (htrace 1)

/-- Strong half-ball traces pass to continuous compactly supported tests in the unit ball. -/
lemma tendsto_integral_blowup_mul_test {g : Plane → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ q, |g q| ≤ M) (c : Plane) (p : ℝ) (T : Fin 2 → ℝ)
    (htrace : ∀ k : Fin 2, Tendsto
      (fun h : ℝ => ∫ q in halfBall p k, |g (c + h • q) - T k|)
      (𝓝[Set.Ioi 0] 0) (𝓝 0))
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ Metric.ball 0 1) :
    Tendsto (fun h : ℝ => ∫ q, g (c + h • q) * ψ q)
      (𝓝[Set.Ioi 0] 0) (𝓝 (∫ q, stepField p T q * ψ q)) := by
  have hlim := tendsto_integral_step_error hg hM c p T htrace
  have hlim' : Tendsto
      (fun h : ℝ => ∫ q in tsupport ψ, |g (c + h • q) - stepField p T q|)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    apply squeeze_zero (fun h => integral_nonneg (fun q => abs_nonneg _)) _ hlim
    intro h
    apply setIntegral_mono_set
    · have hf : IntegrableOn (fun q => |g (c + h • q) - stepField p T q|)
          (Metric.closedBall 0 1) := by
        simpa only [IntegrableOn, Real.norm_eq_abs, Pi.sub_apply] using
          ((integrableOn_blowup hg hM c h (isCompact_closedBall 0 1)).sub
            (integrableOn_stepField p T (isCompact_closedBall 0 1))).norm
      exact hf.mono_set Metric.ball_subset_closedBall
    · exact Eventually.of_forall (fun q => abs_nonneg _)
    · exact Eventually.of_forall hsψ
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro s hs
  exact br3_plane_mixed_measures_of_smooth_traces.tendsto_integral_mul_test hψ hcψ
    (fun n => integrableOn_blowup hg hM c (s n) hcψ)
    (integrableOn_stepField p T hcψ) (hlim'.comp hs)

end

end Submission.Obl.br3_distributional_flux_trace_jump
