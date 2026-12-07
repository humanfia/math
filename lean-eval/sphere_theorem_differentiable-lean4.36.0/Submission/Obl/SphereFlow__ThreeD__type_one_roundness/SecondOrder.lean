import Mathlib

/-! Product rules for the scalar diffusion operator in a smooth orthonormal frame. -/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Finset

variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

/-- The scalar Hessian trace written in a frame: the correction `z i` is differentiation
along `∇_{e_i} e_i`. No commuting-frame assumption is needed for its product rules. -/
def frameLaplacian (d z : Fin n → Derivation ℝ A A) : A →ₗ[ℝ] A :=
  ∑ i, ((d i).toLinearMap.comp (d i).toLinearMap - (z i).toLinearMap)

/-- The metric pairing of scalar differentials in an orthonormal frame. -/
def frameGradientProduct (d : Fin n → Derivation ℝ A A) (f h : A) : A :=
  ∑ i, d i f * d i h

theorem frameLaplacian_apply (d z : Fin n → Derivation ℝ A A) (f : A) :
    frameLaplacian d z f = ∑ i, (d i (d i f) - z i f) := by
  simp only [frameLaplacian, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, Derivation.coeFn_coe]

theorem frameLaplacian_const (d z : Fin n → Derivation ℝ A A) (r : ℝ) :
    frameLaplacian d z (algebraMap ℝ A r) = 0 := by
  simp [frameLaplacian_apply]

theorem frameGradientProduct_symm (d : Fin n → Derivation ℝ A A) (f h : A) :
    frameGradientProduct d f h = frameGradientProduct d h f := by
  simp only [frameGradientProduct, mul_comm]

theorem frameLaplacian_mul (d z : Fin n → Derivation ℝ A A) (f h : A) :
    frameLaplacian d z (f * h) = f * frameLaplacian d z h +
      h * frameLaplacian d z f + 2 * frameGradientProduct d f h := by
  simp only [frameLaplacian_apply, frameGradientProduct, Derivation.leibniz,
    smul_eq_mul, map_add, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem frameGradientProduct_sq (d : Fin n → Derivation ℝ A A) (f : A) :
    frameGradientProduct d (f ^ 2) f = 2 * f * frameGradientProduct d f f := by
  simp only [frameGradientProduct, pow_two, Derivation.leibniz, smul_eq_mul,
    mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem frameLaplacian_sq (d z : Fin n → Derivation ℝ A A) (f : A) :
    frameLaplacian d z (f ^ 2) = 2 * f * frameLaplacian d z f +
      2 * frameGradientProduct d f f := by
  rw [pow_two, frameLaplacian_mul]
  ring

theorem frameLaplacian_cube (d z : Fin n → Derivation ℝ A A) (f : A) :
    frameLaplacian d z (f ^ 3) = 3 * f ^ 2 * frameLaplacian d z f +
      6 * f * frameGradientProduct d f f := by
  rw [show f ^ 3 = f ^ 2 * f by ring, frameLaplacian_mul,
    frameLaplacian_sq, frameGradientProduct_sq]
  ring

theorem frameGradientProduct_add_const (d : Fin n → Derivation ℝ A A)
    (f h : A) (r : ℝ) :
    frameGradientProduct d (f + algebraMap ℝ A r) h = frameGradientProduct d f h := by
  simp [frameGradientProduct]

/-- Exact diffusion formula for the shifted Hamilton quantity. -/
theorem frameLaplacian_hamilton (d z : Fin n → Derivation ℝ A A) (S U G : A) (K η : ℝ) :
    frameLaplacian d z (G + (1240 : ℝ) • ((S + algebraMap ℝ A K) * U) - η • S ^ 3) =
      frameLaplacian d z G + (1240 : ℝ) •
        ((S + algebraMap ℝ A K) * frameLaplacian d z U + U * frameLaplacian d z S +
          2 * frameGradientProduct d S U) -
      η • (3 * S ^ 2 * frameLaplacian d z S + 6 * S * frameGradientProduct d S S) := by
  rw [map_sub, map_add, map_smul, map_smul, frameLaplacian_mul, map_add,
    frameLaplacian_const, add_zero, frameGradientProduct_add_const, frameLaplacian_cube]

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
