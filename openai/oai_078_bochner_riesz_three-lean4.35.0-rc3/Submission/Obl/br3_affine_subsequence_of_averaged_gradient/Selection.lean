import Submission.Obl.br3_affine_subsequence_of_averaged_gradient.Diagonal

open Filter MeasureTheory MeasureTheory.Measure Set Metric
open scoped Topology NNReal ENNReal

namespace Submission.Obl.br3_affine_subsequence_of_averaged_gradient

noncomputable def gradientError {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    (P : (ℝ × ℝ) → Fin m → ℝ) (A : Fin m → (ℝ × ℝ) → ℝ)
    (h : ℝ) (q : ℝ × ℝ) (ξ : Fin m → ℝ) : ℝ :=
  ∑ α : Fin m, |fderiv ℝ f (P q + h • ξ) (Pi.single α 1) - A α q|

theorem gradientError_nonneg {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    (P : (ℝ × ℝ) → Fin m → ℝ) (A : Fin m → (ℝ × ℝ) → ℝ)
    (h : ℝ) (q : ℝ × ℝ) (ξ : Fin m → ℝ) : 0 ≤ gradientError f P A h q ξ :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem gradientError_measurable {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    {P : (ℝ × ℝ) → Fin m → ℝ} (hP : Continuous P)
    {A : Fin m → (ℝ × ℝ) → ℝ} (hA : ∀ α, Measurable (A α)) (h : ℝ) :
    Measurable (Function.uncurry (gradientError f P A h)) := by
  change Measurable (fun z : (ℝ × ℝ) × (Fin m → ℝ) =>
    ∑ α : Fin m, |fderiv ℝ f (P z.1 + h • z.2) (Pi.single α 1) - A α z.1|)
  apply Finset.measurable_fun_sum
  intro α hα
  exact (((measurable_fderiv_apply_const ℝ f (Pi.single α 1)).comp
    ((hP.measurable.comp measurable_fst).add (measurable_snd.const_smul h))).sub
    ((hA α).comp measurable_fst)).abs

theorem gradientError_le {m : ℕ} {K : ℝ≥0} {f : (Fin m → ℝ) → ℝ}
    (hf : LipschitzWith K f) (P : (ℝ × ℝ) → Fin m → ℝ)
    {A : Fin m → (ℝ × ℝ) → ℝ} {d : Fin m → ℝ}
    (hbound : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α)
    (h : ℝ) (q : ℝ × ℝ) (ξ : Fin m → ℝ) :
    gradientError f P A h q ξ ≤ ∑ α : Fin m, ((K : ℝ) + |d α|) := by
  apply Finset.sum_le_sum
  intro α hα
  have hd : |fderiv ℝ f (P q + h • ξ) (Pi.single α 1)| ≤ (K : ℝ) := by
    simpa [Real.norm_eq_abs, Pi.norm_single] using
      (ContinuousLinearMap.le_opNorm (fderiv ℝ f (P q + h • ξ)) (Pi.single α 1)).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  have hAb : |A α q| ≤ |d α| := by
    rw [abs_of_nonneg (hbound α q).1]
    exact (hbound α q).2.trans (le_abs_self _)
  exact (abs_sub _ _).trans (add_le_add hd hAb)

/-- The averaged gradient errors admit a common positive scale sequence with
almost everywhere convergence on every integer radius. -/
theorem select_gradient_scales (m : ℕ) (C : Set (Fin m → ℝ)) (hC : IsClosed C)
    (K : ℝ≥0) (f : (Fin m → ℝ) → ℝ) (hf : LipschitzWith K f)
    (W : Set (ℝ × ℝ)) (hW : IsOpen W)
    (P : (ℝ × ℝ) → Fin m → ℝ) (hP : Continuous P)
    (d : Fin m → ℝ) (A : Fin m → (ℝ × ℝ) → ℝ)
    (hA : ∀ α, Measurable (A α))
    (hbound : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α)
    (hlim : ∀ (Q : Set (ℝ × ℝ)), IsCompact Q → Q ⊆ W → ∀ R : ℝ, 0 < R →
      Tendsto (fun h : ℝ => ∫ q in Q, ∫ ξ in C ∩ closedBall 0 R,
        gradientError f P A h q ξ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ h : ℕ → ℝ, (∀ l, 0 < h l) ∧ Tendsto h atTop (𝓝 0) ∧
      (∀ᵐ q ∂volume.restrict W, ∀ j : ℕ,
        Tendsto (fun l => ∫ ξ in C ∩ closedBall 0 ((j : ℝ) + 1),
          gradientError f P A (h l) q ξ) atTop (𝓝 0)) := by
  letI : LocallyCompactSpace W := hW.locallyCompactSpace
  let κ : CompactExhaustion W := CompactExhaustion.choice W
  let Q : ℕ → Set (ℝ × ℝ) := fun k => Subtype.val '' κ k
  have hQc (k : ℕ) : IsCompact (Q k) := (κ.isCompact k).image continuous_subtype_val
  have hQW (k : ℕ) : Q k ⊆ W := by
    rintro q ⟨x, hx, rfl⟩
    exact x.property
  let D : ℕ → Set (Fin m → ℝ) := fun j => C ∩ closedBall 0 ((j : ℝ) + 1)
  have hDc (j : ℕ) : IsCompact (D j) :=
    (isCompact_closedBall (0 : Fin m → ℝ) ((j : ℝ) + 1)).inter_left hC
  let e : ℝ → ℕ → (ℝ × ℝ) → ℝ := fun h j q =>
    ∫ ξ in D j, gradientError f P A h q ξ
  have he_nonneg (h : ℝ) (j : ℕ) (q : ℝ × ℝ) : 0 ≤ e h j q :=
    integral_nonneg (gradientError_nonneg f P A h q)
  have he_meas (h : ℝ) (j : ℕ) : Measurable (e h j) :=
    (gradientError_measurable f hP hA h).stronglyMeasurable.integral_prod_right.measurable
  have he_bound (h : ℝ) (j : ℕ) (q : ℝ × ℝ) :
      e h j q ≤ (∑ α : Fin m, ((K : ℝ) + |d α|)) * volume.real (D j) := by
    haveI : IsFiniteMeasure (volume.restrict (D j)) := ⟨by simpa using (hDc j).measure_lt_top⟩
    calc
      e h j q ≤ ∫ _ξ in D j, (∑ α : Fin m, ((K : ℝ) + |d α|)) :=
        integral_mono_of_nonneg (Eventually.of_forall (gradientError_nonneg f P A h q))
          (integrable_const _) (Eventually.of_forall (gradientError_le hf P hbound h q))
      _ = _ := by simp [smul_eq_mul, mul_comm]
  let F : ℝ → ℕ → (ℝ × ℝ) → ℝ := fun h n =>
    (Q n.unpair.1).indicator (e h n.unpair.2)
  have hFint (h : ℝ) (n : ℕ) : Integrable (F h n) := by
    rw [integrable_indicator_iff (hQc n.unpair.1).measurableSet]
    haveI : IsFiniteMeasure (volume.restrict (Q n.unpair.1)) :=
      ⟨by simpa using (hQc n.unpair.1).measure_lt_top⟩
    apply (integrable_const ((∑ α : Fin m, ((K : ℝ) + |d α|)) * volume.real (D n.unpair.2))).mono'
      (he_meas h n.unpair.2).aestronglyMeasurable
    exact Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (he_nonneg h n.unpair.2 q)]
      exact he_bound h n.unpair.2 q
  have hFlim (n : ℕ) : Tendsto (fun h => ∫ q, ‖F h n q‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have heq (h : ℝ) : (∫ q, ‖F h n q‖) = ∫ q in Q n.unpair.1, e h n.unpair.2 q := by
      simp only [F, norm_indicator_eq_indicator_norm]
      rw [integral_indicator (hQc n.unpair.1).measurableSet]
      apply integral_congr_ae
      exact Eventually.of_forall fun q => Real.norm_of_nonneg (he_nonneg h n.unpair.2 q)
    simp_rw [heq]
    exact hlim _ (hQc _) (hQW _) _ (by positivity)
  obtain ⟨h, hpos, hzero, hae⟩ := diagonal_ae_scales volume F
    (fun h hh n => hFint h n) hFlim
  refine ⟨h, hpos, hzero, ?_⟩
  rw [ae_restrict_iff' hW.measurableSet]
  filter_upwards [hae] with q hq hqW
  obtain ⟨k, hk⟩ := κ.exists_mem (⟨q, hqW⟩ : W)
  have hqQ : q ∈ Q k := ⟨⟨q, hqW⟩, hk, rfl⟩
  intro j
  have ht := hq (Nat.pair k j)
  simpa [F, Nat.unpair_pair, indicator_of_mem hqQ, e, D] using ht

end Submission.Obl.br3_affine_subsequence_of_averaged_gradient
