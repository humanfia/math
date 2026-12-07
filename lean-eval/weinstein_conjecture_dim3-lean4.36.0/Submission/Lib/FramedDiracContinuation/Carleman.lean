-- Adapted from: here:o008
import Mathlib

/-! # Positive commutator estimate for a first-order operator

The operators act on a common space of test sections. The linear map `j`
sends a test section to the Hilbert space in which its norm is measured.
-/

namespace Submission.Lib.FramedDiracContinuation.Carleman

open scoped InnerProductSpace

variable {F V : Type*} [AddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Squaring the sum of a symmetric operator and a skew-symmetric operator
leaves the quadratic form of their commutator as the cross term. -/
theorem commutator_identity (j : F →ₗ[ℝ] V) (T L : F →ₗ[ℝ] F)
    (hT : ∀ v w, ⟪j (T v), j w⟫_ℝ = ⟪j v, j (T w)⟫_ℝ)
    (hL : ∀ v w, ⟪j (L v), j w⟫_ℝ = -⟪j v, j (L w)⟫_ℝ) (v : F) :
    ‖j (T v + L v)‖ ^ 2 = ‖j (T v)‖ ^ 2 + ‖j (L v)‖ ^ 2 +
      ⟪j v, j (T (L v) - L (T v))⟫_ℝ := by
  rw [map_add, norm_add_sq_real, map_sub, inner_sub_right, ← hT]
  linarith only [hL v (T v), real_inner_comm (j (L v)) (j (T v))]

/-- A positive derivative of the weight absorbs a first-order commutator
bounded in the graph norm of `T + L`. The constant `K` need only control
multiplication by the weight derivative on the support of this test section. -/
theorem weighted_estimate (j : F →ₗ[ℝ] V) (T L Q : F →ₗ[ℝ] F)
    (hT : ∀ v w, ⟪j (T v), j w⟫_ℝ = ⟪j v, j (T w)⟫_ℝ)
    (hL : ∀ v w, ⟪j (L v), j w⟫_ℝ = -⟪j v, j (L w)⟫_ℝ)
    (hQ : ∀ v w, ⟪j (Q v), j w⟫_ℝ = ⟪j v, j (Q w)⟫_ℝ)
    (v : F) {C K τ : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hlarge : C + C ^ 2 / 4 ≤ τ)
    (hq : ‖j (Q v)‖ ≤ K * ‖j v‖)
    (hcomm : -C * ‖j v‖ * (‖j v‖ + ‖j (T v + L v)‖) ≤
      ⟪j v, j (T (L v) - L (T v))⟫_ℝ)
    (hpositive : (C * K + 2) * ‖j v‖ ^ 2 ≤ ⟪j v, j (L (Q v) - Q (L v))⟫_ℝ) :
    τ * ‖j v‖ ^ 2 ≤ 2 * ‖j (T v - τ • Q v + L v)‖ ^ 2 := by
  let U := T - τ • Q
  have hU (z w : F) : ⟪j (U z),j w⟫_ℝ = ⟪j z,j (U w)⟫_ℝ := by
    simp only [U, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hT, hQ]
  have h := commutator_identity j U L hU hL v
  have hdiff : U (L v) - L (U v) =
      (T (L v) - L (T v)) + τ • (L (Q v) - Q (L v)) := by
    simp only [U, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_sub]
    abel
  rw [hdiff, j.map_add (T (L v) - L (T v)) _, map_smul, inner_add_right, real_inner_smul_right] at h
  let X := ‖j (U v + L v)‖
  let n := ‖j v‖
  have hA : ‖j (T v + L v)‖ ≤ X + τ * K * n := by
    have he : T v + L v = (U v + L v) + τ • Q v := by
      simp only [U, LinearMap.sub_apply, LinearMap.smul_apply]
      abel
    calc
      _ = ‖j (U v + L v) + τ • j (Q v)‖ := by rw [he, map_add, map_smul]
      _ ≤ X + ‖τ • j (Q v)‖ := norm_add_le ..
      _ ≤ X + τ * K * n := by
        rw [norm_smul, Real.norm_of_nonneg hτ, mul_assoc]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hq hτ) X
  have hnegative := mul_le_mul_of_nonneg_left (add_le_add_right hA n) (mul_nonneg hC (norm_nonneg (j v)))
  have hfloor := mul_le_mul_of_nonneg_left hpositive hτ
  have hcut := mul_le_mul_of_nonneg_right hlarge (sq_nonneg n)
  change τ * n ^ 2 ≤ 2 * X ^ 2
  change X ^ 2 = _ at h
  change -C * n * (n + _) ≤ _ at hcomm
  change C * n * (n + _) ≤ C * n * (n + (X + τ * K * n)) at hnegative
  change τ * ((C * K + 2) * n ^ 2) ≤ _ at hfloor
  nlinarith only [h, hcomm, hnegative, hfloor, hcut, sq_nonneg (X - C * n / 2),
    sq_nonneg ‖j (U v)‖, sq_nonneg ‖j (L v)‖]

/-- Replacing the graph norm in the commutator bound by that of a normal
operator, after a pointwise inverse-symbol estimate on the support. -/
theorem commutator_lower (v w d n : V) {A b : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hg : ‖w‖ ≤ A * (‖v‖ + ‖d‖)) (hd : ‖d‖ ≤ b*‖n‖) :
    -(A*(1+b))*‖v‖*(‖v‖+‖n‖) ≤ ⟪v,w⟫_ℝ := by
  have h := mul_le_mul_of_nonneg_left (add_le_add_right hd ‖v‖) hA
  have hsum : ‖v‖ + b*‖n‖ ≤ (1+b)*(‖v‖+‖n‖) := by nlinarith only [mul_nonneg hb (norm_nonneg v),norm_nonneg n]
  have h' := mul_le_mul_of_nonneg_left (hg.trans (h.trans (mul_le_mul_of_nonneg_left hsum hA))) (norm_nonneg v)
  exact le_trans (by nlinarith only [h']) (neg_le_of_abs_le (abs_real_inner_le_norm v w))

/-- Graph-norm form of the estimate. The normal symbol need only be invertible
on the support of the section being tested. -/
theorem estimate_of_graph (j : F →ₗ[ℝ] V) (T L Q N D : Module.End ℝ F)
    (hT : ∀ v w, ⟪j (T v),j w⟫_ℝ = ⟪j v,j (T w)⟫_ℝ)
    (hL : ∀ v w, ⟪j (L v),j w⟫_ℝ = -⟪j v,j (L w)⟫_ℝ)
    (hQ : ∀ v w, ⟪j (Q v),j w⟫_ℝ = ⟪j v,j (Q w)⟫_ℝ) (v : F)
    (hN : T v + L v = N v) {A b K τ : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hc : A*(1+b) + (A*(1+b))^2/4 ≤ τ)
    (hg : ‖j (⁅T,L⁆ v)‖ ≤ A*(‖j v‖ + ‖j (D v)‖)) (hd : ‖j (D v)‖ ≤ b*‖j (N v)‖)
    (hbound : ‖j (Q v)‖ ≤ K * ‖j v‖)
    (hpos : (A*(1+b)*K+2)*‖j v‖^2 ≤ ⟪j v,j (⁅L,Q⁆ v)⟫_ℝ) :
    τ*‖j v‖^2 ≤ 2*‖j (N v - τ • Q v)‖^2 := by
  have hc' := commutator_lower _ _ _ _ hA hb hg hd
  rw [← hN] at hc'
  have e := weighted_estimate j T L Q hT hL hQ v (mul_nonneg hA (by linarith)) hτ hc hbound hc' hpos
  have he : T v - τ • Q v + L v = N v - τ • Q v := by rw [← hN]; abel
  rwa [he] at e

end Submission.Lib.FramedDiracContinuation.Carleman
