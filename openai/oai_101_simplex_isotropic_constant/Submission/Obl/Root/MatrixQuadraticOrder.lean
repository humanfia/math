import Mathlib

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.MatrixQuadraticOrder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- A Euclidean quadratic bound is a matrix upper bound. -/
theorem upper_of_quadratic {A : Mat} (hA : A.IsHermitian) {M : ℝ}
    (hupper : ∀ v : E, v ⬝ᵥ (A *ᵥ v) ≤ M * ‖v‖ ^ 2) : A ≤ M • (1 : Mat) := by
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_one.smul (by simp [isSelfAdjoint_iff] : IsSelfAdjoint M)).sub hA)
  intro v
  have hb := hupper (WithLp.toLp 2 v)
  have hnorm : v ⬝ᵥ v = ‖(WithLp.toLp 2 v : E)‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      (real_inner_self_eq_norm_sq (WithLp.toLp 2 v : E))
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, star_trivial, WithLp.ofLp_toLp, smul_eq_mul, hnorm, sub_nonneg] using hb

/-- A matrix lower bound implies its Euclidean quadratic bound. -/
theorem quadratic_of_lower {A : Mat} {c : ℝ} (hfloor : c • (1 : Mat) ≤ A) (v : E) :
    c * ‖v‖ ^ 2 ≤ v ⬝ᵥ (A *ᵥ v) := by
  have hh := (Matrix.le_iff.mp hfloor).dotProduct_mulVec_nonneg v
  have hnorm : v ⬝ᵥ v = ‖v‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      (real_inner_self_eq_norm_sq v)
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, star_trivial, smul_eq_mul, hnorm, sub_nonneg] using hh

/-- An upper bound on an inverse positive matrix gives a lower bound on the matrix. -/
theorem lower_of_inverse_upper {A : Mat} (hA : A.PosDef) {M : ℝ} (hM : 0 < M)
    (hupper : A⁻¹ ≤ M • (1 : Mat)) : M⁻¹ • (1 : Mat) ≤ A := by
  let S : Mat := CFC.sqrt A
  have hs : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hsd : IsUnit S.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hh := congrArg Matrix.det hs
    rw [Matrix.det_mul, hz, zero_mul] at hh
    exact hA.det_pos.ne' hh.symm
  have hS : S.conjTranspose = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hi : S * A⁻¹ * S = 1 := by
    rw [← hs, Matrix.mul_inv_rev, ← mul_assoc,
      Matrix.mul_nonsing_inv S hsd, one_mul, Matrix.nonsing_inv_mul S hsd]
  have hh := (Matrix.le_iff.mp hupper).conjTranspose_mul_mul_same S
  rw [hS, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hs, hi] at hh
  apply Matrix.le_iff.mpr
  convert! hh.smul (inv_nonneg.mpr hM.le) using 1
  simp only [smul_sub, smul_smul, inv_mul_cancel₀ hM.ne', one_smul]

end Submission.Obl.Root.MatrixQuadraticOrder
