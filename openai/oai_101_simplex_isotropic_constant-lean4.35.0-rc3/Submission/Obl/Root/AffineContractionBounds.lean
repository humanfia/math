import Submission.Obl.Root.AffinePotential
import Submission.Obl.Root.PositiveMatrixLinear
import Submission.Obl.Root.NormalizationBounds

open Set MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

lemma positiveMatrixEquiv_symm_clm (P : PositiveMatrix (Fin m)) :
    ((positiveMatrixEquiv P).symm : E →L[ℝ] E) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (P.val : Matrix (Fin m) (Fin m) ℝ)⁻¹ := by
  apply ContinuousLinearMap.ext
  intro x
  apply (positiveMatrixEquiv P).injective
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]
  have hh := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ =>
      Matrix.toEuclideanCLM (𝕜 := ℝ) M x)
    (Matrix.mul_nonsing_inv (P.val : Matrix (Fin m) (Fin m) ℝ)
      (isUnit_iff_ne_zero.mpr P.property.det_pos.ne'))
  simp only [map_mul,map_one,ContinuousLinearMap.mul_apply,ContinuousLinearMap.one_apply] at hh
  simpa only [← positiveMatrixEquiv_clm,ContinuousLinearEquiv.coe_coe] using hh.symm

lemma positiveMatrixEquiv_norm (P : PositiveMatrix (Fin m)) :
    ‖(positiveMatrixEquiv P : E →L[ℝ] E)‖ = ‖(P.val : Matrix (Fin m) (Fin m) ℝ)‖ := by
  rw [positiveMatrixEquiv_clm,Matrix.l2_opNorm_toEuclideanCLM]

lemma positiveMatrixEquiv_symm_norm_le (P : PositiveMatrix (Fin m))
    {r : ℝ} (hr : 0 < r) (hP : r • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ P.val) :
    ‖((positiveMatrixEquiv P).symm : E →L[ℝ] E)‖ ≤ r⁻¹ := by
  rw [positiveMatrixEquiv_symm_clm,Matrix.l2_opNorm_toEuclideanCLM]
  exact NormalizationBounds.norm_inv_le_of_scalar_le P.property hr hP

/-- Exact scaling of the Hessian bounds under a linear change of variables. -/
theorem hessian_bounds_transform {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    {c C M N : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 < M)
    (hbounds : ∀ x v : E,
      c*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ V) x v v ∧
      fderiv ℝ (fderiv ℝ V) x v v ≤ C*‖v‖^2)
    (L : E ≃L[ℝ] E) (hL : ‖(L : E →L[ℝ] E)‖ ≤ M)
    (hLi : ‖(L.symm : E →L[ℝ] E)‖ ≤ N) (b x v : E) :
    c/M^2*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ (AffinePotential.transform V L b)) x v v ∧
      fderiv ℝ (fderiv ℝ (AffinePotential.transform V L b)) x v v ≤ C*N^2*‖v‖^2 := by
  rw [AffinePotential.hessian_transform hV]
  have hn : ‖v‖ ≤ M*‖L.symm v‖ := by
    have hh := (L : E →L[ℝ] E).le_opNorm (L.symm v)
    simp only [ContinuousLinearEquiv.coe_coe,L.apply_symm_apply] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hnsq := pow_le_pow_left₀ (norm_nonneg v) hn 2
  have hlo : c/M^2*‖v‖^2 ≤ c*‖L.symm v‖^2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hnsq hc.le]
  have hin : ‖L.symm v‖ ≤ N*‖v‖ :=
    ((L.symm : E →L[ℝ] E).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hLi (norm_nonneg _))
  have hisq := pow_le_pow_left₀ (norm_nonneg (L.symm v)) hin 2
  have hhi : C*‖L.symm v‖^2 ≤ C*N^2*‖v‖^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hisq hC]
  exact ⟨hlo.trans (hbounds _ _).1,(hbounds _ _).2.trans hhi⟩

end Submission.Obl.Root
