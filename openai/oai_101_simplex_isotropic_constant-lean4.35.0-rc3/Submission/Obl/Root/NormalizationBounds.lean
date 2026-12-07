import Submission.Lib.GaussianTransport.GaussianMatrixMean

/-! Spectral bounds on zeros of the affine normalization map in Proposition 2.3. -/

open MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.NormalizationBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Congruence by a symmetric matrix preserves the Loewner order. -/
lemma congruence_mono {A B P : Matrix ι ι ℝ} (hP : P.IsHermitian) (h : A ≤ B) :
    P * A * P ≤ P * B * P := by
  simpa only [hP.isSelfAdjoint.star_eq] using star_right_conjugate_le_conjugate h P

/-- Covariance upper bounds give an upper bound by the square of the affine map. -/
lemma covariance_le_scalar_sq {C P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    {c : ℝ} (hC : C ≤ c • (1 : Matrix ι ι ℝ)) :
    P * C * P ≤ c • P ^ 2 := by
  simpa only [mul_smul_comm, mul_one, smul_mul_assoc, pow_two] using congruence_mono hP hC

/-- A scalar lower bound on the square of a positive matrix can be square-rooted. -/
lemma scalar_le_of_scalar_sq_le {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    {c : ℝ} (_hc : 0 ≤ c) (h : c ^ 2 • (1 : Matrix ι ι ℝ) ≤ P ^ 2) :
    c • (1 : Matrix ι ι ℝ) ≤ P := by
  rw [← Algebra.algebraMap_eq_smul_one]
  refine algebraMap_le_of_le_spectrum ?_ hP.isHermitian.isSelfAdjoint
  intro a ha
  have hsq : c ^ 2 ≤ a ^ 2 := by
    apply (algebraMap_le_cfc_iff (fun x : ℝ => x ^ 2) (c ^ 2) P
      (by fun_prop) hP.isHermitian.isSelfAdjoint).mp _ a ha
    simpa only [cfc_pow_id P 2 hP.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one] using h
  have ha0 : 0 ≤ a := by
    rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at ha
    obtain ⟨i, rfl⟩ := ha
    exact hP.eigenvalues_nonneg i
  nlinarith

/-- A positive covariance floor prevents the affine map from approaching singularity. -/
theorem covariance_floor {C P : Matrix ι ι ℝ} (hP : P.PosDef)
    {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q)
    (hC : C ≤ c • (1 : Matrix ι ι ℝ))
    (hfloor : q ^ 2 • (1 : Matrix ι ι ℝ) ≤ P * C * P) :
    (q / Real.sqrt c) • (1 : Matrix ι ι ℝ) ≤ P := by
  have hs := Real.sqrt_pos.mpr hc
  apply scalar_le_of_scalar_sq_le hP.posSemidef (div_nonneg hq hs.le)
  have h := hfloor.trans (covariance_le_scalar_sq hP.isHermitian hC)
  have hi := smul_le_smul_of_nonneg_left h (inv_nonneg.mpr hc.le)
  convert hi using 1
  · rw [smul_smul, div_pow, Real.sq_sqrt hc.le]
    congr 1
    ring
  · rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- The operator norm of a positive matrix is bounded by its trace. -/
lemma norm_le_trace {P : Matrix ι ι ℝ} (hP : P.PosSemidef) : ‖P‖ ≤ P.trace := by
  have h : ‖cfc (fun a : ℝ => a) P‖ ≤ P.trace := by
    apply norm_cfc_le hP.trace_nonneg
    intro a ha
    rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at ha
    obtain ⟨i, rfl⟩ := ha
    rw [Real.norm_eq_abs, abs_of_nonneg (hP.eigenvalues_nonneg i),
      hP.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.single_le_sum (fun j _ => hP.eigenvalues_nonneg j) (Finset.mem_univ i)
  simpa only [cfc_id' ℝ P hP.isHermitian.isSelfAdjoint] using h

/-- Covariance coercivity controls the squared operator norm of an affine map. -/
lemma covariance_trace_ge_norm_sq {C P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) (hC : c • (1 : Matrix ι ι ℝ) ≤ C) :
    c * ‖P‖ ^ 2 ≤ (P * C * P).trace := by
  have hsq : (P ^ 2).PosSemidef := by
    simpa only [pow_two, hP.eq] using Matrix.posSemidef_conjTranspose_mul_self P
  have hnorm : ‖P ^ 2‖ = ‖P‖ ^ 2 := by
    simpa only [pow_two, hP.isSelfAdjoint.star_eq] using (CStarRing.norm_star_mul_self (x := P))
  have h := congruence_mono hP hC
  have ht := (Matrix.tracePositiveLinearMap ι ℝ ℝ).monotone h
  change (P * (c • 1) * P).trace ≤ (P * C * P).trace at ht
  simp only [mul_smul_comm, mul_one,
    smul_mul_assoc, ← pow_two, Matrix.trace_smul, smul_eq_mul] at ht
  exact (mul_le_mul_of_nonneg_left (by simpa only [hnorm] using norm_le_trace hsq) hc).trans ht

/-- A linear trace bound closes the upper bound on normalization zeros. -/
theorem covariance_ceiling {C P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hC : c • (1 : Matrix ι ι ℝ) ≤ C)
    (htrace : (P * C * P).trace ≤ K * ‖P‖) :
    ‖P‖ ≤ K / c := by
  have h := (covariance_trace_ge_norm_sq hP hc.le hC).trans htrace
  by_cases hz : ‖P‖ = 0
  · rw [hz]
    exact div_nonneg hK hc.le
  · have hp : 0 < ‖P‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (le_div_iff₀ hc).mpr
    nlinarith

/-- A spectral floor gives an explicit bound on the inverse operator norm. -/
theorem norm_inv_le_of_scalar_le {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {l : ℝ} (hl : 0 < l) (hfloor : l • (1 : Matrix ι ι ℝ) ≤ P) :
    ‖P⁻¹‖ ≤ l⁻¹ := by
  have he : P⁻¹ = cfc (fun a : ℝ => a⁻¹) P := by
    rw [cfc_ringInverse_id (R := ℝ) P hP.isUnit hP.isHermitian.isSelfAdjoint,
      Matrix.nonsing_inv_eq_ringInverse]
  rw [he]
  apply norm_cfc_le (inv_nonneg.mpr hl.le)
  intro a ha
  have hla : l ≤ a := (algebraMap_le_iff_le_spectrum hP.isHermitian.isSelfAdjoint).mp
    (by simpa only [Algebra.algebraMap_eq_smul_one] using hfloor) a ha
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hl.le.trans hla))]
  exact inv_anti₀ hl hla

/-- Positive spectral intervals are bounded in operator norm. -/
lemma norm_le_of_spectral_interval {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hlo : l • (1 : Matrix ι ι ℝ) ≤ P) (hhi : P ≤ u • (1 : Matrix ι ι ℝ)) :
    ‖P‖ ≤ u := by
  have h : ‖cfc (fun a : ℝ => a) P‖ ≤ u := by
    apply norm_cfc_le hu
    intro a ha
    have hla := (algebraMap_le_iff_le_spectrum hP.isSelfAdjoint).mp
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hlo) a ha
    have hau := (le_algebraMap_iff_spectrum_le hP.isSelfAdjoint).mp
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hhi) a ha
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hl.trans hla)] using hau
  simpa only [cfc_id' ℝ P hP.isSelfAdjoint] using h

/-- A positive floor and finite ceiling define a compact set of positive definite matrices. -/
theorem isCompact_spectral_interval {l u : ℝ} (hl : 0 < l) (hu : 0 ≤ u) :
    IsCompact (Icc (l • (1 : Matrix ι ι ℝ)) (u • (1 : Matrix ι ι ℝ))) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_Icc, (Metric.isBounded_iff_subset_closedBall (0 : Matrix ι ι ℝ)).mpr ?_⟩
  refine ⟨u, fun P hP => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_spectral_interval
    (Submission.Lib.GaussianTransport.posDef_of_pos_scalar_le hl hP.1).isHermitian
    hl.le hu hP.1 hP.2

omit [Fintype ι] in
/-- The spectral interval used for continuation lies wholly in the positive definite cone. -/
theorem spectral_interval_subset_posDef {l u : ℝ} (hl : 0 < l) :
    Icc (l • (1 : Matrix ι ι ℝ)) (u • (1 : Matrix ι ι ℝ)) ⊆ {P | P.PosDef} :=
  fun _ hP => Submission.Lib.GaussianTransport.posDef_of_pos_scalar_le hl hP.1

end Submission.Obl.Root.NormalizationBounds
