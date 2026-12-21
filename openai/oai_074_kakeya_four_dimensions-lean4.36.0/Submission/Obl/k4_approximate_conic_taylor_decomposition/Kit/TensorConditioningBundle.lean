/-
Copied with the namespace renamed from o144 (k4_seven_direction_local_degree_restoration),
branch x0492, commit 9cac1f6, file Submission/Obl/k4_seven_direction_local_degree_restoration/Kit/TensorConditioningBundle.lean.
That file's own header follows.
-/
/-
Copied with the namespace renamed from root session x0001's library bundle
K4CubicTests (root.git branch x0001-cubiclib, commit d9813f5,
Submission/Lib/K4CubicTests/TensorConditioningBundle.lean), not yet admitted to lib.
That file's own header follows.
-/
/-
Adapted from: here:root
Original proofs by session x0001.
-/
import Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.TensorConditioningType
import Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.CubicPowerBound
import Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.ConditioningPowers

namespace Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit

set_option maxRecDepth 4096 in
/-- One uniform constant packages the cubic two-copy inverse and the
cubic/quartic/quintic conic kernel estimates. -/
theorem conic_tensor_conditioning : TensorConditioningProp := by
  refine ⟨137, by decide, ?_⟩
  intro d A ε hA hε p hcoord hp
  have hApos : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  constructor
  · intro T h01 h12 hsmall
    let e : Fin 4 → Fin 7 := fun i => Fin.castLE (by decide : 4 ≤ 7) i
    have he : Function.Injective e := fun i j h => Fin.ext (congrArg (fun z : Fin 7 => z.val) h)
    let p4 : Fin 4 → Fin 3 → ℝ := fun i => p (e i)
    have hp4 (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
        A⁻¹ ≤ |Matrix.det (Matrix.of ![p4 i, p4 j, p4 k])| :=
      hp (e i) (e j) (e k) (he.ne hij) (he.ne hik) (he.ne hjk)
    have h := cubic_two_copy_coefficients_le_power p4 A ε hA hε (fun i => hcoord (e i)) hp4
      T h01 h12 (fun i => hsmall (e i))
    intro i j k
    exact (h i j k).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hA1 (by decide : 126 ≤ 137)) hε)
  · intro Q hQsym hQ hdet
    dsimp only
    intro hqzero
    have hQne : Q.det ≠ 0 := abs_pos.mp ((by positivity : 0 < (A ^ d)⁻¹).trans_le hdet)
    refine ⟨?_, ?_, ?_⟩
    · intro F hF hsmall
      obtain ⟨L, hL, hbound⟩ := exists_cubic_conic_approximation_power_bound p A ε hA hε hcoord hp
        (matrixQuadratic Q) (matrixQuadratic_isHomogeneous Q) (matrixQuadratic_ne_zero Q hQsym hQne)
        hqzero F hF hsmall
      refine ⟨L, hL, ?_⟩
      intro m
      change |(F - matrixQuadratic Q * L).coeff m| ≤ A ^ (137 * (d + 1)) * ε
      exact (hbound m).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hA1 (by omega : 109 ≤ 137 * (d + 1))) hε)
    · intro F hF hsmall
      obtain ⟨r, hbound⟩ := exists_quartic_approximation_power_bound p A ε hA hε d hcoord hp Q
        hQsym hQ hdet hqzero F hF hsmall
      refine ⟨r, ?_⟩
      intro m
      change |(F - MvPolynomial.C r * (matrixQuadratic Q) ^ 2).coeff m| ≤ A ^ (137 * (d + 1)) * ε
      exact (hbound m).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hA1 (by omega : 137 + 8 * d ≤ 137 * (d + 1))) hε)
    · intro F hF hsmall m
      exact (quintic_coefficients_le_power_bound p A ε hA hε d hcoord hp Q hQsym hQ hdet hqzero
        F hF hsmall m).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hA1 (by omega : 137 + 16 * d ≤ 137 * (d + 1))) hε)

end Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit
