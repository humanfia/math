import Submission.Obl.Root.CaffarelliTwoSided
import Submission.Obl.Root.AffinePotential

open Set
open scoped ContDiff Matrix MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.CaffarelliRegular

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- Gaussian-to-affine transport bounds scale linearly in the affine norm bounds. -/
theorem affine_hessian_bounds {φ U V : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hUq : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v = ‖v‖ ^ 2)
    {a b c K M N : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hK : 0 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hVbounds : ∀ x v, a * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v ∧
      fderiv ℝ (fderiv ℝ V) x v v ≤ b * ‖v‖ ^ 2)
    (L : E ≃L[ℝ] E) (hL : ‖(L : E →L[ℝ] E)‖ ≤ M)
    (hLi : ‖(L.symm : E →L[ℝ] E)‖ ≤ N) (z : E)
    (hφlo : ∀ x v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (hφhi : ∀ x v, fderiv ℝ (fderiv ℝ φ) x v v ≤ K * ‖v‖ ^ 2)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hD : ∀ x, fderiv ℝ (gradient φ) x = Matrix.toEuclideanCLM (𝕜 := ℝ) (J x))
    (hMA : ∀ x, Real.log (J x).det = AffinePotential.transform V L z (gradient φ x) - U x)
    (x v : E) :
    ((2 * Real.sqrt b)⁻¹ / N) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v ∧
      fderiv ℝ (fderiv ℝ φ) x v v ≤ (2 / Real.sqrt a * M) * ‖v‖ ^ 2 := by
  have hb : 0 < b := ha.trans_le hab
  have hW : ContDiff ℝ 2 (AffinePotential.transform V L z) :=
    (hV.comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))).add contDiff_const
  have hWbounds := AffinePotential.hessian_bounds_transform_exact hV ha hab hM hVbounds L hL hLi z
  have hh := hessian_two_sided hφ hcφ hU hW
    (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    (show 0 < a / M ^ 2 by positivity) (show 0 < b * N ^ 2 by positivity)
    hc hK (fun y w => by simp only [hUq, one_mul, le_refl])
    (fun y w => by simp only [hUq, one_mul, le_refl])
    (fun y w => (hWbounds y w).1) (fun y w => (hWbounds y w).2)
    hφlo hφhi hJ hD hMA x v
  have hlo : (2 * Real.sqrt (b * N ^ 2 / 1))⁻¹ = (2 * Real.sqrt b)⁻¹ / N := by
    rw [div_one, Real.sqrt_mul hb.le, Real.sqrt_sq hN.le]
    simp only [mul_inv_rev, div_eq_mul_inv]
    ring
  have hhi : 2 * Real.sqrt (1 / (a / M ^ 2)) = 2 / Real.sqrt a * M := by
    rw [one_div_div, Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM.le]
    ring
  simpa only [hlo, hhi] using hh

/-- The affine estimates in the matrix order used by normalization. -/
theorem affine_matrix_bounds {φ U V : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hUq : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v = ‖v‖ ^ 2)
    {a b c K M N : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hK : 0 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (hVbounds : ∀ x v, a * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v ∧
      fderiv ℝ (fderiv ℝ V) x v v ≤ b * ‖v‖ ^ 2)
    (L : E ≃L[ℝ] E) (hL : ‖(L : E →L[ℝ] E)‖ ≤ M)
    (hLi : ‖(L.symm : E →L[ℝ] E)‖ ≤ N) (z : E)
    (hφlo : ∀ x v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (hφhi : ∀ x v, fderiv ℝ (fderiv ℝ φ) x v v ≤ K * ‖v‖ ^ 2)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hD : ∀ x, fderiv ℝ (gradient φ) x = Matrix.toEuclideanCLM (𝕜 := ℝ) (J x))
    (hMA : ∀ x, Real.log (J x).det = AffinePotential.transform V L z (gradient φ x) - U x)
    (x : E) :
    ((2 * Real.sqrt b)⁻¹ / N) • (1 : Mat) ≤ J x ∧
      J x ≤ (2 / Real.sqrt a * M) • (1 : Mat) := by
  have hh := affine_hessian_bounds hφ hcφ hU hV hUq ha hab hc hK hM hN
    hVbounds L hL hLi z hφlo hφhi hJ hD hMA
  have hq := quadratic_of_derivative
    (hφ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))) hD
  refine ⟨matrix_lower_of_hessian (fun y => (hJ y).isHermitian) hq
    (fun y w => (hh y w).1) x, ?_⟩
  apply MatrixQuadraticOrder.upper_of_quadratic (hJ x).isHermitian
  intro v
  rw [hq]
  exact (hh x v).2

end Submission.Obl.Root.CaffarelliRegular
