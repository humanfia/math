import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.SmoothingDerivative
import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.Geometry

namespace Submission.Obl.br3_inward_smooth_realization_of_averaged_trace

open MeasureTheory Set Filter Topology

/-- Total coordinate error of the ambient gradient relative to the proposed plane trace. -/
noncomputable def gradientError {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    (A : Fin m → (ℝ × ℝ) → ℝ) (P : (ℝ × ℝ) → Fin m → ℝ)
    (h : ℝ) (q : ℝ × ℝ) (ξ : Fin m → ℝ) : ℝ :=
  ∑ α : Fin m, |fderiv ℝ f (P q + h • ξ) (Pi.single α 1) - A α q|

theorem componentError_bound {m : ℕ} {f : (Fin m → ℝ) → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) {A : Fin m → (ℝ × ℝ) → ℝ} {d : Fin m → ℝ}
    (hA : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α) (x : Fin m → ℝ) (q : ℝ × ℝ) (α : Fin m) :
    |fderiv ℝ f x (Pi.single α 1) - A α q| ≤ (K : ℝ) + d α := by
  have hder : ‖fderiv ℝ f x (Pi.single α 1)‖ ≤ (K : ℝ) := by
    simpa only [Pi.norm_single, norm_one, mul_one] using
      ((fderiv ℝ f x).le_opNorm (Pi.single α 1)).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  calc
    _ ≤ |fderiv ℝ f x (Pi.single α 1)| + |A α q| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (fderiv ℝ f x (Pi.single α 1)) (A α q)
    _ ≤ (K : ℝ) + d α := by
      rw [abs_of_nonneg (hA α q).1]
      exact add_le_add hder (hA α q).2

theorem gradientError_nonneg {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    (A : Fin m → (ℝ × ℝ) → ℝ) (P : (ℝ × ℝ) → Fin m → ℝ)
    (h : ℝ) (q : ℝ × ℝ) (ξ : Fin m → ℝ) : 0 ≤ gradientError f A P h q ξ := by
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem gradientError_bound {m : ℕ} {f : (Fin m → ℝ) → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) {A : Fin m → (ℝ × ℝ) → ℝ} {d : Fin m → ℝ}
    (hA : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α) (P : (ℝ × ℝ) → Fin m → ℝ)
    (h : ℝ) (q : ℝ × ℝ) (ξ : Fin m → ℝ) :
    ‖gradientError f A P h q ξ‖ ≤ ∑ α : Fin m, ((K : ℝ) + d α) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (gradientError_nonneg f A P h q ξ)]
  exact Finset.sum_le_sum fun α _ => componentError_bound hf hA _ q α

theorem measurable_gradientError {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    {A : Fin m → (ℝ × ℝ) → ℝ} (hA : ∀ α, Measurable (A α))
    {P : (ℝ × ℝ) → Fin m → ℝ} (hP : Measurable P) (h : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × (Fin m → ℝ) => gradientError f A P h p.1 p.2) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × (Fin m → ℝ) => P p.1 + h • p.2) := by
    fun_prop
  apply Finset.measurable_sum
  intro α _
  exact (((measurable_fderiv_apply_const ℝ f (Pi.single α 1)).comp
    hm).sub
      ((hA α).comp measurable_fst)).abs

theorem integrableOn_gradientError {m : ℕ} {f : (Fin m → ℝ) → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) {A : Fin m → (ℝ × ℝ) → ℝ} {d : Fin m → ℝ}
    (hAm : ∀ α, Measurable (A α)) (hA : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α)
    {P : (ℝ × ℝ) → Fin m → ℝ} (hP : Measurable P)
    {S : Set (Fin m → ℝ)} (hS : volume S < ⊤) (h : ℝ) (q : ℝ × ℝ) :
    IntegrableOn (gradientError f A P h q) S := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.ne
  apply (integrable_const (∑ α : Fin m, ((K : ℝ) + d α))).mono'
  · exact ((measurable_gradientError f hAm hP h).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => gradientError_bound hf hA P h q ξ

theorem measurable_integral_gradientError {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    {A : Fin m → (ℝ × ℝ) → ℝ} (hA : ∀ α, Measurable (A α))
    {P : (ℝ × ℝ) → Fin m → ℝ} (hP : Measurable P)
    (S : Set (Fin m → ℝ)) (h : ℝ) :
    Measurable (fun q => ∫ ξ in S, gradientError f A P h q ξ) := by
  exact (measurable_gradientError f hA hP h).stronglyMeasurable.integral_prod_right'.measurable

theorem integrableOn_integral_gradientError {m : ℕ} {f : (Fin m → ℝ) → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) {A : Fin m → (ℝ × ℝ) → ℝ} {d : Fin m → ℝ}
    (hAm : ∀ α, Measurable (A α)) (hA : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α)
    {P : (ℝ × ℝ) → Fin m → ℝ} (hP : Measurable P)
    {S : Set (Fin m → ℝ)} (hS : volume S < ⊤) {Q : Set (ℝ × ℝ)} (hQ : volume Q < ⊤)
    (h : ℝ) : IntegrableOn (fun q => ∫ ξ in S, gradientError f A P h q ξ) Q := by
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQ.ne
  apply (integrable_const ((∑ α : Fin m, ((K : ℝ) + d α)) * volume.real S)).mono'
  · exact (measurable_integral_gradientError f hAm hP S h).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro q
    exact norm_setIntegral_le_of_norm_le_const hS (fun ξ _ => gradientError_bound hf hA P h q ξ)

end Submission.Obl.br3_inward_smooth_realization_of_averaged_trace
