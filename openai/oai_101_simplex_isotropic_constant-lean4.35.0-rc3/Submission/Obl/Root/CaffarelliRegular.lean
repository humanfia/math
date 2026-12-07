import Submission.Obl.Root.CaffarelliPenalized
import Submission.Obl.Root.HessianGradient

open Set
open scoped Matrix MatrixOrder NNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.CaffarelliRegular

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- A quadratic lower bound is exactly a scalar matrix lower bound. -/
theorem matrix_lower_of_hessian {φ : E → ℝ} {J : E → Mat}
    (hJ : ∀ x, (J x).IsHermitian)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    {c : ℝ} (hc : ∀ x v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v) (x : E) :
    c • (1 : Mat) ≤ J x := by
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((hJ x).sub (Matrix.isHermitian_one.smul (by simp [isSelfAdjoint_iff] : IsSelfAdjoint c)))
  intro v
  have hb := hc x (WithLp.toLp 2 v)
  rw [← hquad] at hb
  have hnorm : v ⬝ᵥ v = ‖(WithLp.toLp 2 v : E)‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      (real_inner_self_eq_norm_sq (WithLp.toLp 2 v : E))
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, star_trivial, WithLp.ofLp_toLp, smul_eq_mul, hnorm, sub_nonneg] using hb

/-- Uniform ellipticity bounds the trace of the inverse without a spectral decomposition. -/
theorem trace_inverse_le {J : Mat} (hJ : J.PosDef) {c : ℝ} (hc : 0 < c)
    (hfloor : c • (1 : Mat) ≤ J) : J⁻¹.trace ≤ (m : ℝ) / c := by
  have ht := Submission.Lib.MatrixEntropy.trace_mul_nonneg_of_posSemidef
    hJ.inv.posSemidef (Matrix.le_iff.mp hfloor)
  have hi : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ.det_pos.ne')
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_smul, hi, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
  apply (le_div_iff₀ hc).mpr
  nlinarith

/-- Coarse regularity is enough to improve the Hessian bound to a constant depending
only on the source upper and target lower Hessian bounds. No maximum is assumed attained. -/
theorem hessian_bound {φ U V : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a b c L B : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVb : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (hVB : ∀ x v, fderiv ℝ (fderiv ℝ V) x v v ≤ B * ‖v‖ ^ 2)
    (hφc : ∀ x v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (hφL : ∀ x v, fderiv ℝ (fderiv ℝ φ) x v v ≤ L * ‖v‖ ^ 2)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hquad : ∀ x (v : E), v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v)
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x) (x v : E) :
    fderiv ℝ (fderiv ℝ φ) x v v ≤ 2 * Real.sqrt (a / b) * ‖v‖ ^ 2 := by
  have hφlip : LipschitzWith ⟨L, hL⟩ (gradient φ) := HessianGradient.lipschitz_gradient hφ
    (fun y w => (mul_nonneg hc.le (sq_nonneg _)).trans (hφc y w)) hφL
  have hVlip : LipschitzWith ⟨B, hB⟩ (gradient V) := HessianGradient.lipschitz_gradient hV
    (fun y w => (mul_nonneg hb.le (sq_nonneg _)).trans (hVb y w)) hVB
  let C := B * L + B * ‖gradient φ 0‖ + ‖gradient V 0‖
  have hgrowth (y : E) : ‖gradient V (gradient φ y)‖ ≤ C * (1 + ‖y‖) := by
    have h₁ := HessianGradient.norm_gradient_le hVlip (gradient φ y)
    have h₂ := HessianGradient.norm_gradient_le hφlip y
    change ‖gradient V (gradient φ y)‖ ≤ B * ‖gradient φ y‖ + ‖gradient V 0‖ at h₁
    change ‖gradient φ y‖ ≤ L * ‖y‖ + ‖gradient φ 0‖ at h₂
    have hh := mul_le_mul_of_nonneg_left h₂ hB
    dsimp [C]
    nlinarith [mul_nonneg hB hL, mul_nonneg (norm_nonneg (gradient V 0)) (norm_nonneg y),
      mul_nonneg (mul_nonneg hB (norm_nonneg (gradient φ 0))) (norm_nonneg y)]
  have htrace (y : E) : (J y)⁻¹.trace ≤ (m : ℝ) / c :=
    trace_inverse_le (hJ y) hc (matrix_lower_of_hessian (fun z => (hJ z).isHermitian) hquad hφc y)
  have hbounded (h : E) : BddAbove (range (CentralDifference.value φ h)) := by
    refine ⟨L * ‖h‖ ^ 2, ?_⟩
    rintro z ⟨y, rfl⟩
    exact HessianTaylor.central_upper hφ hφL y h
  exact CaffarelliPenalized.hessian_bound hφ hcφ hU hV ha hb hUb hVb hJ hquad hMA
    htrace hgrowth hbounded x v

end Submission.Obl.Root.CaffarelliRegular
