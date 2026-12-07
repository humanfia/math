import Submission.Obl.Root.MeasuredSpectralExpectation
import Submission.Obl.Root.MatrixSpectralNorm

/-! Integrability of log determinants and inverse matrices under a.e. common
positive spectral bounds. -/

open MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.MeasuredSpectralBounds

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

lemma abs_log_det_le {A : Mat} (hA : A.PosDef) {a b : ℝ} (ha : 0<a) (hb : 0≤b)
    (hs : spectrum ℝ A ⊆ Set.Icc a b) :
    |Real.log A.det| ≤ (b+a⁻¹)*Fintype.card ι := by
  obtain ⟨hlo,hhi⟩ := matrix_order_bounds_of_spectrum hA.isHermitian hs
  have htr : A.trace ≤ b*Fintype.card ι := by
    simpa only [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] using matrix_trace_mono hhi
  have hinv : A⁻¹.trace ≤ a⁻¹*Fintype.card ι := by
    simpa only [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] using
      matrix_trace_mono (matrix_inv_le_of_scalar_lower hA ha hlo)
  have hu := Submission.Lib.MatrixEntropy.log_det_le_trace_sub_card hA
  have hl := Submission.Lib.MatrixEntropy.log_det_le_trace_sub_card hA.inv
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,Real.log_inv] at hl
  have hc : 0 ≤ (Fintype.card ι:ℝ) := Nat.cast_nonneg _
  have hi : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

lemma cfc_inv_eq {A : Mat} (hA : A.PosDef) :
    cfc (fun t : ℝ => t⁻¹) A=A⁻¹ := by
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using
    cfc_ringInverse_id A hA.isUnit hA.isHermitian.isSelfAdjoint

lemma inv_norm_le {A : Mat} (hA : A.PosDef) {a b : ℝ} (ha : 0<a)
    (hs : spectrum ℝ A ⊆ Set.Icc a b) : ‖A⁻¹‖ ≤ a⁻¹ := by
  rw [← cfc_inv_eq hA]
  apply norm_cfc_le (inv_nonneg.mpr ha.le)
  intro t ht
  have hpos : 0<t := ha.trans_le (hs ht).1
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
  exact inv_anti₀ ha (hs ht).1

lemma integrable_log_det {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Mat}
    {a b : ℝ} (ha : 0<a) (hb : 0≤b) (hAm : AEStronglyMeasurable A μ)
    (hA : ∀ᵐ x ∂μ, (A x).PosDef ∧ spectrum ℝ (A x) ⊆ Set.Icc a b) :
    Integrable (fun x => Real.log (A x).det) μ := by
  have hm : AEStronglyMeasurable (fun x => Real.log (A x).det) μ :=
    (Real.measurable_log.comp_aemeasurable
      ((show Continuous (Matrix.det : Mat → ℝ) from by fun_prop).comp_aestronglyMeasurable hAm).aemeasurable).aestronglyMeasurable
  apply Integrable.of_bound hm ((b+a⁻¹)*Fintype.card ι)
  filter_upwards [hA] with x hx
  simpa only [Real.norm_eq_abs] using abs_log_det_le hx.1 ha hb hx.2

lemma memLp_inverse_entry {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Mat}
    {a b : ℝ} (ha : 0<a) (hAm : AEStronglyMeasurable A μ)
    (hA : ∀ᵐ x ∂μ, (A x).PosDef ∧ spectrum ℝ (A x) ⊆ Set.Icc a b)
    (i j : ι) : MemLp (fun x => (A x)⁻¹ i j) 2 μ := by
  have hf : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc a b) :=
    continuousOn_id.inv₀ (fun t ht => (ha.trans_le ht.1).ne')
  have hm : AEStronglyMeasurable (fun x => (A x)⁻¹) μ := by
    apply (MeasuredSpectralExpectation.aestronglyMeasurable_cfc hAm hf
      (hA.mono fun x hx => ⟨hx.1.isHermitian,hx.2⟩)).congr
    filter_upwards [hA] with x hx
    exact cfc_inv_eq hx.1
  apply MemLp.of_bound
    ((continuous_apply j).comp_aestronglyMeasurable
      ((continuous_apply i).comp_aestronglyMeasurable hm)) a⁻¹
  filter_upwards [hA] with x hx
  simpa only [Real.norm_eq_abs] using
    (matrix_entry_le_opNorm (A x)⁻¹ i j).trans (inv_norm_le hx.1 ha hx.2)

end Submission.Obl.Root.MeasuredSpectralBounds
