import Submission.Lib.MatrixEntropy
import Submission.Obl.Root.SpectralConvergence

/-!
# Quantitative concavity of the log determinant

The estimate supplies the strong-convergence step in the transport normalization
argument. Its proof uses the scalar logarithm supporting line at the square root.
-/

open scoped BigOperators MatrixOrder
open Submission.Lib.MatrixEntropy

namespace Submission.Obl.Root

/-- A quantitative scalar supporting-line gap on a bounded positive interval. -/
lemma log_gap_controls_square {x R : ℝ} (hx : 0 < x) (hR : 1 ≤ R) (hbound : x ≤ R) :
    (x - 1) ^ 2 ≤ 4 * R * (x - 1 - Real.log x) := by
  have hs := Real.sq_sqrt hx.le
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at hl
  have hgap : (Real.sqrt x - 1) ^ 2 ≤ x - 1 - Real.log x := by nlinarith
  have hg : 0 ≤ x - 1 - Real.log x :=
    sub_nonneg.2 (Real.log_le_sub_one_of_pos hx)
  have hfac : (Real.sqrt x + 1) ^ 2 ≤ 4 * R := by
    nlinarith [sq_nonneg (Real.sqrt x - 1)]
  calc
    (x - 1) ^ 2 = (Real.sqrt x - 1) ^ 2 * (Real.sqrt x + 1) ^ 2 := by
      rw [← mul_pow]; congr 1; nlinarith
    _ ≤ (x - 1 - Real.log x) * (4 * R) :=
      mul_le_mul hgap hfac (sq_nonneg _) hg
    _ = _ := by ring

noncomputable def frobSq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

lemma frobSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_eq_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : frobSq A = (A.transpose * A).trace := by
  simp only [frobSq, trace_transpose_mul, pow_two]

section Frobenius
open scoped Matrix.Norms.Frobenius

lemma frobenius_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ‖A‖ ^ 2 = frobSq A := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (frobSq_nonneg A)

lemma frobSq_mul_le {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  rw [← frobenius_norm_sq, ← frobenius_norm_sq, ← frobenius_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul A B) 2

end Frobenius

/-- The scalar gap summed over the eigenvalues of a positive matrix. -/
theorem log_det_gap_controls_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {R : ℝ} (hR : 1 ≤ R)
    (hbound : ∀ i, hA.isHermitian.eigenvalues i ≤ R) :
    frobSq (A - 1) ≤ 4 * R * (A.trace - Fintype.card ι - Real.log A.det) := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => log_gap_controls_square (hA.eigenvalues_pos i) hR (hbound i))
  rw [show frobSq (A - 1) = ∑ i, (hA.isHermitian.eigenvalues i - 1) ^ 2 from
    sum_sq_sub_one_eq_eigenvalues hA.isHermitian,
    hA.isHermitian.trace_eq_sum_eigenvalues, hA.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne')]
  simpa only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, RCLike.ofReal_real_eq_id, id_eq] using hs

/-- A positive matrix needs no separately supplied spectral bound. -/
theorem log_det_gap_controls_square_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    frobSq (A - 1) ≤ 4 * (1 + A.trace) *
      (A.trace - Fintype.card ι - Real.log A.det) := by
  apply log_det_gap_controls_square hA
  · linarith [hA.posSemidef.trace_nonneg]
  intro i
  have hi : hA.isHermitian.eigenvalues i ≤ A.trace := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.single_le_sum (fun j _ => (hA.eigenvalues_pos j).le) (Finset.mem_univ i)
  linarith

/-- Quantitative supporting-plane estimate, valid without commutation of `C` and `S`. -/
theorem log_det_supporting_gap_controls_frob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C S : Matrix ι ι ℝ} (hC : C.PosDef) (hS : S.PosDef) :
    frobSq (C - S⁻¹) ≤ 4 * (1 + (S * C).trace) * (S⁻¹.trace) ^ 2 *
      ((S * C).trace - Fintype.card ι - Real.log S.det - Real.log C.det) := by
  let R := CFC.sqrt S
  let P := R⁻¹
  let B := R * C * R
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hu : IsUnit R := (CFC.isUnit_sqrt_iff S hS.posSemidef.nonneg).2 hS.isUnit
  have hud : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hu
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hPR : P * R = 1 := Matrix.nonsing_inv_mul R hud
  have hRP : R * P = 1 := Matrix.mul_nonsing_inv R hud
  have hPP : P * P = S⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
  have hPtrans : P.transpose = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.inv.eq
  have hPf : frobSq P = S⁻¹.trace := by rw [frobSq_eq_trace, hPtrans, hPP]
  have hB : B.PosDef := by
    simpa only [B, Matrix.star_eq_conjTranspose, hR.isHermitian.eq] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).2 hC
  have ht : B.trace = (S * C).trace := by
    dsimp [B]
    rw [Matrix.trace_mul_cycle, hRR]
  have hd : B.det = S.det * C.det := by
    rw [← hRR]
    simp only [B, Matrix.det_mul]
    ring
  have hreconstruct : P * (B - 1) * P = C - S⁻¹ := by
    calc
      _ = (P * R) * C * (R * P) - P * P := by dsimp [B]; noncomm_ring
      _ = _ := by rw [hPR, hRP, hPP, Matrix.one_mul, Matrix.mul_one]
  have hdist : frobSq (C - S⁻¹) ≤ (S⁻¹.trace) ^ 2 * frobSq (B - 1) := by
    rw [← hreconstruct]
    calc
      _ ≤ frobSq (P * (B - 1)) * frobSq P := frobSq_mul_le _ _
      _ ≤ (frobSq P * frobSq (B - 1)) * frobSq P :=
        mul_le_mul_of_nonneg_right (frobSq_mul_le _ _) (frobSq_nonneg _)
      _ = _ := by rw [hPf]; ring
  calc
    _ ≤ (S⁻¹.trace) ^ 2 * frobSq (B - 1) := hdist
    _ ≤ (S⁻¹.trace) ^ 2 * (4 * (1 + B.trace) *
        (B.trace - Fintype.card ι - Real.log B.det)) :=
      mul_le_mul_of_nonneg_left (log_det_gap_controls_square_trace hB) (sq_nonneg _)
    _ = _ := by
      rw [ht, hd, Real.log_mul hS.det_pos.ne' hC.det_pos.ne']
      ring

/-- The quantitative concavity estimate at a positive supporting matrix `A`. -/
theorem log_det_tangent_gap_controls_frob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    frobSq (C - A) ≤ 4 * (1 + (A⁻¹ * C).trace) * A.trace ^ 2 *
      ((A⁻¹ * (C - A)).trace - Real.log C.det + Real.log A.det) := by
  have h := log_det_supporting_gap_controls_frob hC hA.inv
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  rw [Matrix.nonsing_inv_nonsing_inv A hd, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, Real.log_inv] at h
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Matrix.nonsing_inv_mul A hd,
    Matrix.trace_one, sub_neg_eq_add, add_sub_right_comm] using h

/-- Trace bounds give a uniform strong-concavity constant on a spectral compact set. -/
theorem log_det_tangent_gap_controls_frob_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) {M N : ℝ}
    (htrace : A.trace ≤ N)
    (hrelative : (A⁻¹ * C).trace ≤ M) :
    frobSq (C - A) ≤ 4 * (1 + M) * N ^ 2 *
      ((A⁻¹ * (C - A)).trace - Real.log C.det + Real.log A.det) := by
  have hM : 0 ≤ M :=
    (trace_mul_nonneg_of_posSemidef hA.inv.posSemidef hC.posSemidef).trans hrelative
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  have hgap := log_det_supporting_plane hC hA.inv
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv] at hgap
  have hg : 0 ≤ (A⁻¹ * (C - A)).trace - Real.log C.det + Real.log A.det := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.nonsing_inv_mul A hd, Matrix.trace_one]
    linarith
  have hfactor : 4 * (1 + (A⁻¹ * C).trace) * A.trace ^ 2 ≤ 4 * (1 + M) * N ^ 2 := by
    have hs : A.trace ^ 2 ≤ N ^ 2 :=
      pow_le_pow_left₀ hA.posSemidef.trace_nonneg htrace 2
    exact mul_le_mul (by linarith) hs (sq_nonneg _) (by positivity)
  exact (log_det_tangent_gap_controls_frob hA hC).trans
    (mul_le_mul_of_nonneg_right hfactor hg)

end Submission.Obl.Root
