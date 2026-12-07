-- Adapted from this LOT tree, o058/x0145 at 40459ed, InteriorModulus.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowHolder
import Mathlib.Analysis.Calculus.MeanValue

/-! # Interior time regularity with linear dependence on the graph radius -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorModulus

open Set Metric Real
open scoped NNReal

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem fourth (a : ℝ) (ha : 0 ≤ a) : (a^(1/4:ℝ))^4 = a := by
  simpa only [Nat.cast_ofNat,one_div] using (Real.rpow_inv_natCast_pow ha (by decide : 4 ≠ 0))

theorem field_increment (J : X →L[ℝ] Y) (L : X →L[ℝ] W) {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (interp : ∀ x, ‖L x‖^4 ≤ C*‖J x‖*‖x‖^3)
    {v w : X} {R d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R)
    (diff : ‖J (v-w)‖ ≤ K*R*d) :
    ‖L v - L w‖ ≤ (8*C*K)^(1/4:ℝ)*R*d^(1/4:ℝ) := by
  rw [← map_sub]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,fourth _ (by positivity),fourth _ hd]
  have hb : ‖v-w‖ ≤ 2*R := by linarith [norm_sub_le v w]
  apply (interp (v-w)).trans
  calc
    _ ≤ C*(K*R*d)*(2*R)^3 := mul_le_mul (mul_le_mul_of_nonneg_left diff hC)
      (pow_le_pow_left₀ (norm_nonneg _) hb 3) (by positivity) (by positivity)
    _ = _ := by ring

/-- The Hölder constant for the forcing can be made linear in the local
graph radius by combining its quadratic time estimate with its physical
norm bound. The coefficient is independent of the interval and radius. -/
theorem eighth_modulus (J A : X →L[ℝ] Y) (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y)
    {C : ℝ} (hC : 0 ≤ C) (interp : ∀ x, ‖L x‖^4 ≤ C*‖J x‖*‖x‖^3)
    {M : ℝ} (hM : 0 ≤ M) (D : ℝ≥0) :
    ∃ K ≥ (0:ℝ), ∀ (S : Set ℝ), Convex ℝ S → ∀ (R : ℝ), 1 ≤ R →
      ∀ (x : ℝ → X) (p f : ℝ → Y) (P : Y →L[ℝ] Y), (∀ y, ‖P y‖ ≤ ‖y‖) →
      (∀ t ∈ S, ‖x t‖ ≤ R) → (∀ t ∈ S, ‖f t‖ ≤ M) → LipschitzWith D p →
      (∀ t ∈ S, f t = P (B (L (x t)) (L (x t))+p t)) →
      (∀ t ∈ S, HasDerivAt (fun s => J (x s)) (-(A (x t)+f t)) t) →
      ∀ s ∈ S, ∀ t ∈ S, |s-t| ≤ 1 → ‖f s-f t‖ ≤ K*R*|s-t|^(1/8:ℝ) := by
  let V := ‖A‖+M
  let T := (8*C*V)^(1/4:ℝ)
  let H := ‖B‖*(2*‖L‖)*T+D
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨sqrt (2*M*H),sqrt_nonneg _,?_⟩
  intro S hS R hR x p f P contract bound fbd hp he vel s hs t ht hst
  have hR0 := zero_le_one.trans hR
  let d := |s-t|
  have hd : 0 ≤ d := abs_nonneg _
  have hdiff : ‖J (x s-x t)‖ ≤ V*R*d := by
    rw [map_sub]
    have hvel (z : ℝ) (hz : z ∈ S) : ‖-(A (x z)+f z)‖ ≤ V*R := by
      rw [norm_neg]
      apply (norm_add_le _ _).trans
      have ha := (A.le_opNorm (x z)).trans (mul_le_mul_of_nonneg_left (bound z hz) (norm_nonneg A))
      dsimp only [V]
      nlinarith only [ha,fbd z hz,mul_le_mul_of_nonneg_left hR hM]
    simpa only [Real.norm_eq_abs] using hS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (vel z hz).hasDerivWithinAt) hvel ht hs
  have hL := field_increment J L hC hV interp hR0 hd (bound s hs) (bound t ht) hdiff
  have size (z : ℝ) (hz : z ∈ S) : ‖L (x z)‖ ≤ ‖L‖*R :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound z hz) (norm_nonneg L))
  let Q z := B (L (x z)) (L (x z))
  have hquad : ‖Q s-Q t‖ ≤ ‖B‖*(2*‖L‖*R)*(T*R*d^(1/4:ℝ)) := by
    apply (FlowHolder.quadratic_difference B _ _).trans
    apply mul_le_mul _ hL (norm_nonneg _) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
    linarith only [size s hs,size t ht]
  have hpow : d ≤ d^(1/4:ℝ) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge_of_imp hd hst
      (show (1/4:ℝ) ≤ 1 by norm_num) (by norm_num)
  have hp' : ‖p s-p t‖ ≤ D*d := by simpa only [dist_eq_norm,Real.norm_eq_abs] using hp.dist_le_mul s t
  have hr2 : 1 ≤ R^2 := by nlinarith [sq_nonneg (R-1)]
  have htime : ‖f s-f t‖ ≤ H*R^2*d^(1/4:ℝ) := by
    rw [he s hs,he t ht,← P.map_sub]
    apply (contract _).trans
    change ‖(Q s+p s)-(Q t+p t)‖ ≤ _
    rw [show (Q s+p s)-(Q t+p t) = (Q s-Q t)+(p s-p t) by abel]
    apply (norm_add_le _ _).trans
    dsimp only [H]
    have h1 := hp'.trans (mul_le_mul_of_nonneg_left hpow D.coe_nonneg)
    have h2 := mul_le_mul_of_nonneg_right hr2 (show 0 ≤ (D:ℝ)*d^(1/4:ℝ) by positivity)
    nlinarith only [hquad,h1,h2]
  have hsize : ‖f s-f t‖ ≤ 2*M := by linarith only [norm_sub_le (f s) (f t),fbd s hs,fbd t ht]
  have hpowers : (d^(1/8:ℝ))^2 = d^(1/4:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hd]
    norm_num
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ sqrt (2*M*H)*R*d^(1/8:ℝ))
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),hpowers,sq]
  nlinarith only [mul_le_mul hsize htime (norm_nonneg _) (by positivity : 0 ≤ 2*M)]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorModulus
