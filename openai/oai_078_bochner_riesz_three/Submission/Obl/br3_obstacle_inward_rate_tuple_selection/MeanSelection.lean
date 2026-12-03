import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Core

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter Set MeasureTheory
open scoped Topology

/-- The good-sample argument with unnormalized finite measures. -/
theorem exists_good_sample_of_finite_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {f e : α → ℝ} {P : α → Prop} {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf : Integrable f μ) (he : Integrable e μ)
    (hgood : ∀ᵐ x ∂μ, P x ∧ -M ≤ f x ∧ 0 ≤ e x)
    (hfmean : (∫ x, f x ∂μ) ≤ (ε / 2) * μ.real univ)
    (hemean : (∫ x, e x ∂μ) ≤ (ε ^ 2 / (2 * (M + 1))) * μ.real univ) :
    ∃ x, P x ∧ f x ≤ ε ∧ e x ≤ ε := by
  let c : ℝ := (M + 1) / ε
  have hc : 0 < c := div_pos (by linarith) hε
  have hcε : c * ε = M + 1 := div_mul_cancel₀ _ hε.ne'
  have hV : 0 < μ.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top _ _)
  have hint : (∫ x, (f x + c * e x) ∂μ) ≤ ε * μ.real univ := by
    rw [integral_add hf (he.const_mul c), integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hemean hc.le
    have heq : c * ((ε ^ 2 / (2 * (M + 1))) * μ.real univ) =
        (ε / 2) * μ.real univ := by
      dsimp [c]
      field_simp
    rw [heq] at hmul
    linarith
  have havg : (⨍ x, (f x + c * e x) ∂μ) ≤ ε := by
    rw [average_eq, smul_eq_mul, ← div_eq_inv_mul]
    exact (div_le_iff₀ hV).mpr (by simpa only [mul_comm ε] using hint)
  obtain ⟨x, hx, hxf⟩ := exists_notMem_null_le_average hμ
    (hf.add (he.const_mul c)) (ae_iff.mp hgood)
  have hgoodx : P x ∧ -M ≤ f x ∧ 0 ≤ e x := by simpa using hx
  have hfx : f x + c * e x ≤ ε := hxf.trans havg
  refine ⟨x, hgoodx.1, ?_, ?_⟩
  · linarith [mul_nonneg hc.le hgoodx.2.2]
  · have hcx : c * e x ≤ M + ε := by linarith [hgoodx.2.1]
    have : c * e x ≤ c * ε := by linarith
    exact (mul_le_mul_iff_right₀ hc).mp this

/-- Approximate mean regions give samples satisfying all almost-everywhere
constraints and both small errors at the same point. -/
theorem ApproxRegions.exists_good_sample
    {Dom : Set (ℝ × ℝ)} {f e : (ℝ × ℝ) → ℝ} {P : (ℝ × ℝ) → Prop} {M : ℝ}
    (hregions : ApproxRegions Dom f e) (hM : 0 ≤ M)
    (hfbound : ∀ q ∈ Dom, -M ≤ f q) (henonneg : ∀ q, 0 ≤ e q)
    (hP : ∀ᵐ q ∂volume.restrict Dom, P q) :
    ∀ ε : ℝ, 0 < ε → ∃ q ∈ Dom, P q ∧ f q ≤ ε ∧ e q ≤ ε := by
  intro ε hε
  let ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  let η := min (ε' / 2) (ε' ^ 2 / (2 * (M + 1)))
  have hη : 0 < η := lt_min (half_pos hε') (by positivity)
  obtain ⟨R, hR, hRpos, hRfin, hRDom, hfi, hei, hfmean, hemean⟩ := hregions η hη
  letI : IsFiniteMeasure (volume.restrict R) := ⟨by simpa using hRfin⟩
  have hμ : volume.restrict R ≠ 0 := by
    intro hz
    have : volume R = 0 := by simpa using congrArg (fun μ : Measure (ℝ × ℝ) => μ univ) hz
    exact hRpos.ne' this
  have hgood : ∀ᵐ q ∂volume.restrict R,
      (q ∈ Dom ∧ P q) ∧ -M ≤ f q ∧ 0 ≤ e q := by
    filter_upwards [ae_restrict_mem hR, ae_restrict_of_ae_restrict_of_subset hRDom hP] with q hq hqP
    exact ⟨⟨hRDom hq, hqP⟩, hfbound q (hRDom hq), henonneg q⟩
  have hfmean' : (∫ q in R, f q) ≤ (ε' / 2) * (volume.restrict R).real univ := by
    rw [measureReal_restrict_apply_univ]
    exact hfmean.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg)
  have hemean' : (∫ q in R, e q) ≤
      (ε' ^ 2 / (2 * (M + 1))) * (volume.restrict R).real univ := by
    rw [measureReal_restrict_apply_univ]
    exact hemean.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg)
  obtain ⟨q, hq, hqf, hqe⟩ := exists_good_sample_of_finite_measure (volume.restrict R) hμ
    hM hε' (min_le_right _ _) hfi hei hgood hfmean' hemean'
  exact ⟨q, hq.1, hq.2, hqf.trans (min_le_left _ _), hqe.trans (min_le_left _ _)⟩

/-- Rate laws and mean regions select one exact tuple at the prescribed time
and all transverse traces. The deficit is already a nonnegative trace value. -/
theorem exists_rate_tuple_of_approxRegions
    (c : Fin 4 → ℝ) (m L p : ℝ) (a : Fin 4 → (ℝ × ℝ) → ℝ)
    (A : Fin 4 → ℝ) (S : ℝ → ℝ) (u d : ℝ)
    (f : (Fin 4 → ℝ) → ℝ) (hf : Continuous f)
    {B : ℝ} (hB : 0 ≤ B)
    (hfbound : ∀ r, (∀ j, 0 ≤ r j ∧ r j ≤ 1) → -B ≤ f r)
    (hcap : ∀ q j, 0 ≤ a j q ∧ a j q ≤ 1) (hd : 0 ≤ d)
    (hlaw : ∀ᵐ q ∂volume.restrict (lawDomain L),
      RateLaw c m L (deriv S q.2) (fun j => a j q))
    (hregions : ApproxRegions (lawDomain L) (fun q => f (fun j => a j q))
      (traceError c p a A S u)) :
    ∃ (r : Fin 4 → ℝ) (δ : ℝ), RateLaw c m L (deriv S u) r ∧ 0 ≤ δ ∧ f r ≤ 0 ∧
      δ = d ∧ ∀ j, c j ≠ p → r j = A j := by
  apply exists_rate_tuple_of_approx_samples c m L d p A d (deriv S u) f hf
  intro ε hε
  obtain ⟨q, hqDom, hqLaw, hqf, hqe⟩ := hregions.exists_good_sample hB
    (fun q _ => hfbound (fun j => a j q) (hcap q))
    (fun q => by unfold traceError; positivity) hlaw ε hε
  refine ⟨((fun j => a j q), d, deriv S q.2), hqLaw, ⟨hd, le_rfl⟩, hqf, ?_⟩
  simpa [tupleTraceError, traceError, add_comm] using hqe

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
