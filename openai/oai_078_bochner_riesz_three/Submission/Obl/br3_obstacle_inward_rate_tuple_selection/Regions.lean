import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Interface

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter Set MeasureTheory
open scoped Topology ENNReal

/-- A shrinking family with comparable area, asymptotically nonpositive score,
and vanishing normalized error supplies the local mean-region interface. -/
theorem ApproxRegions.of_normalized_limits
    {Dom : Set (ℝ × ℝ)} {f e : (ℝ × ℝ) → ℝ}
    (E : ℝ → Set (ℝ × ℝ)) {κ : ℝ} (hκ : 0 < κ)
    (hgood : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      MeasurableSet (E h) ∧ volume (E h) < ∞ ∧ E h ⊆ Dom ∧
        IntegrableOn f (E h) ∧ IntegrableOn e (E h))
    (harea : ∀ᶠ h in 𝓝[>] (0 : ℝ), κ * h ^ 2 ≤ volume.real (E h))
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ), (∫ q in E h, f q) / h ^ 2 ≤ ε)
    (he : Tendsto (fun h : ℝ => (∫ q in E h, e q) / h ^ 2) (𝓝[>] 0) (𝓝 0)) :
    ApproxRegions Dom f e := by
  intro ε hε
  have he' : ∀ᶠ h in 𝓝[>] (0 : ℝ), (∫ q in E h, e q) / h ^ 2 ≤ ε * κ :=
    ((tendsto_order.mp he).2 (ε * κ) (mul_pos hε hκ)).mono fun _ h => h.le
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hh, hG, hA, hF, hE⟩ :=
    (hpos.and (hgood.and (harea.and ((hf (ε * κ) (mul_pos hε hκ)).and he')))).exists
  have hh : 0 < h := hh
  have hV : 0 < volume.real (E h) := (mul_pos hκ (sq_pos_of_pos hh)).trans_le hA
  have hV' : 0 < volume (E h) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    simp only [measureReal_def, hz, ENNReal.toReal_zero] at hV
    exact lt_irrefl _ hV
  refine ⟨E h, hG.1, hV', hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2, ?_, ?_⟩
  · have hF' := (div_le_iff₀ (sq_pos_of_pos hh)).mp hF
    calc
      _ ≤ (ε * κ) * h ^ 2 := hF'
      _ = ε * (κ * h ^ 2) := by ring
      _ ≤ ε * volume.real (E h) := mul_le_mul_of_nonneg_left hA hε.le
  · have hE' := (div_le_iff₀ (sq_pos_of_pos hh)).mp hE
    calc
      _ ≤ (ε * κ) * h ^ 2 := hE'
      _ = ε * (κ * h ^ 2) := by ring
      _ ≤ ε * volume.real (E h) := mul_le_mul_of_nonneg_left hA hε.le

/-- A sharp lower moment bound passes to a strong mean trace. Only area
comparability is needed once the moment uses the actual area. -/
theorem le_trace_of_normalized_moments
    {X : (ℝ × ℝ) → ℝ} (E : ℝ → Set (ℝ × ℝ)) {κ γ t : ℝ} (hκ : 0 < κ)
    (hgood : ∀ᶠ h in 𝓝[>] (0 : ℝ), volume (E h) < ∞ ∧ IntegrableOn X (E h) ∧
      κ * h ^ 2 ≤ volume.real (E h) ∧ γ * volume.real (E h) ≤ ∫ q in E h, X q)
    (herror : Tendsto (fun h : ℝ => (∫ q in E h, |X q - t|) / h ^ 2)
      (𝓝[>] 0) (𝓝 0)) : γ ≤ t := by
  by_contra hnot
  have hgt : t < γ := lt_of_not_ge hnot
  have hcomparison : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (γ - t) * κ ≤ (∫ q in E h, |X q - t|) / h ^ 2 := by
    filter_upwards [hgood, self_mem_nhdsWithin] with h hh hpos
    have hpos : 0 < h := hpos
    have hci : IntegrableOn (fun _ : ℝ × ℝ => t) (E h) := integrableOn_const hh.1.ne
    have hint : (∫ q in E h, X q - t) = (∫ q in E h, X q) - volume.real (E h) * t := by
      rw [integral_sub hh.2.1 hci, setIntegral_const, smul_eq_mul]
    have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (E h)) (fun q => X q - t)
    simp only [Real.norm_eq_abs, hint] at hnorm
    have hbound : (γ - t) * volume.real (E h) ≤ ∫ q in E h, |X q - t| := by
      linarith [le_abs_self ((∫ q in E h, X q) - volume.real (E h) * t), hh.2.2.2]
    have harea := mul_le_mul_of_nonneg_left hh.2.2.1 (sub_pos.mpr hgt).le
    apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
    nlinarith
  have hzero : (γ - t) * κ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds herror hcomparison
  exact (not_le_of_gt (mul_pos (sub_pos.mpr hgt) hκ)) hzero

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
