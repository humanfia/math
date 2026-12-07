import Submission.Obl.Root.StrictLogDet

open scoped BigOperators MatrixOrder
open Submission.Lib.MatrixEntropy

namespace Submission.Obl.Root

lemma matrix_trace_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hAB : A ≤ B) : A.trace ≤ B.trace := by
  have h := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.2 hAB)).trace_nonneg
  rwa [Matrix.trace_sub, sub_nonneg] at h

lemma matrix_trace_mul_mono_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℝ} (hA : A.PosSemidef) (hBC : B ≤ C) :
    (A * B).trace ≤ (A * C).trace := by
  have h := trace_mul_nonneg_of_posSemidef hA
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.2 hBC))
  rwa [Matrix.mul_sub, Matrix.trace_sub, sub_nonneg] at h

lemma matrix_inv_le_of_scalar_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hpos : A.PosDef) {a : ℝ} (ha : 0 < a)
    (hA : a • (1 : Matrix ι ι ℝ) ≤ A) :
    A⁻¹ ≤ a⁻¹ • (1 : Matrix ι ι ℝ) := by
  have hs : ∀ t ∈ spectrum ℝ A, a ≤ t := by
    apply (algebraMap_le_cfc_iff (fun t : ℝ => t) a A
      continuous_id.continuousOn hpos.isHermitian.isSelfAdjoint).mp
    simpa only [cfc_id' ℝ A hpos.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one] using hA
  have hi : ContinuousOn (fun t : ℝ => t⁻¹) (spectrum ℝ A) :=
    continuousOn_id.inv₀ (fun t ht => (ha.trans_le (hs t ht)).ne')
  have h := (cfc_le_iff (fun t : ℝ => t⁻¹) (fun _ => a⁻¹) A hi
    continuous_const.continuousOn hpos.isHermitian.isSelfAdjoint).mpr
    (fun t ht => by simpa only [one_div] using one_div_le_one_div_of_le ha (hs t ht))
  simpa only [cfc_ringInverse_id A hpos.isUnit hpos.isHermitian.isSelfAdjoint,
    ← Matrix.nonsing_inv_eq_ringInverse,
    cfc_const a⁻¹ A hpos.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one] using h

lemma matrix_order_bounds_of_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {a b : ℝ}
    (hs : spectrum ℝ A ⊆ Set.Icc a b) :
    a • (1 : Matrix ι ι ℝ) ≤ A ∧ A ≤ b • (1 : Matrix ι ι ℝ) := by
  have hlo := (algebraMap_le_cfc_iff (fun t : ℝ => t) a A
    continuous_id.continuousOn hA.isSelfAdjoint).2 (fun t ht => (hs ht).1)
  have hhi := (cfc_le_algebraMap_iff (fun t : ℝ => t) b A
    continuous_id.continuousOn hA.isSelfAdjoint).2 (fun t ht => (hs ht).2)
  simpa only [cfc_id' ℝ A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one] using And.intro hlo hhi

/-- Common positive spectral bounds supply the two trace bounds needed above. -/
lemma trace_bounds_of_spectral_interval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hlo : a • (1 : Matrix ι ι ℝ) ≤ A)
    (hhi : A ≤ b • (1 : Matrix ι ι ℝ))
    (hC : C ≤ b • (1 : Matrix ι ι ℝ)) :
    A.trace ≤ b * Fintype.card ι ∧
      (A⁻¹ * C).trace ≤ (b / a) * Fintype.card ι := by
  have htrace : A.trace ≤ b * Fintype.card ι := by
    simpa only [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] using matrix_trace_mono hhi
  have hinv : A⁻¹.trace ≤ a⁻¹ * Fintype.card ι := by
    simpa only [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] using
      matrix_trace_mono (matrix_inv_le_of_scalar_lower hA ha hlo)
  refine ⟨htrace, ?_⟩
  calc
    _ ≤ (A⁻¹ * (b • (1 : Matrix ι ι ℝ))).trace :=
      matrix_trace_mul_mono_right hA.inv.posSemidef hC
    _ = b * A⁻¹.trace := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    _ ≤ b * (a⁻¹ * Fintype.card ι) := mul_le_mul_of_nonneg_left hinv hb
    _ = _ := by ring

/-- Uniform quadratic strict concavity on any positive matrix spectral interval. -/
theorem log_det_tangent_gap_controls_frob_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hlo : a • (1 : Matrix ι ι ℝ) ≤ A)
    (hhi : A ≤ b • (1 : Matrix ι ι ℝ)) (hChi : C ≤ b • (1 : Matrix ι ι ℝ)) :
    frobSq (C - A) ≤
      4 * (1 + (b / a) * Fintype.card ι) * (b * Fintype.card ι) ^ 2 *
        ((A⁻¹ * (C - A)).trace - Real.log C.det + Real.log A.det) := by
  obtain ⟨htrace, hrelative⟩ := trace_bounds_of_spectral_interval hA ha hb hlo hhi hChi
  exact log_det_tangent_gap_controls_frob_uniform hA hC htrace hrelative

end Submission.Obl.Root
