-- Adapted from this LOT tree, o058/x0145 at a1a6253, FlowHolder.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, FlowHolder.lean.
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # A common time modulus for the quadratic forcing on graph-bounded paths -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowHolder

open Metric Real
open scoped NNReal

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The graph interpolation inequality gives fourth-root control of the
subcritical section norm along physically Lipschitz trajectories. -/
theorem time_quarter (J : X →L[ℝ] Y) (L : X →L[ℝ] W) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (estimate : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) (x : ℝ → X) (bound : ∀ t, ‖x t‖ ≤ R)
    {K : ℝ≥0} (lip : LipschitzWith K (fun t => J (x t))) (s t : ℝ) :
    ‖L (x s)-L (x t)‖ ≤ (C*K*(2*R)^3)^(1/4:ℝ)*|s-t|^(1/4:ℝ) := by
  let z := x s-x t
  have hz : ‖z‖ ≤ 2*R := by linarith [norm_sub_le (x s) (x t),bound s,bound t]
  have hj : ‖J z‖ ≤ K*|s-t| := by
    simpa only [z,map_sub,dist_eq_norm,Real.norm_eq_abs] using lip.dist_le_mul s t
  rw [← map_sub]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  have fourth (a : ℝ) (ha : 0 ≤ a) : (a^(1/4:ℝ))^4 = a := by
    simpa only [Nat.cast_ofNat,one_div] using (Real.rpow_inv_natCast_pow ha (by decide : 4 ≠ 0))
  rw [mul_pow,fourth _ (by positivity),fourth _ (abs_nonneg _)]
  apply (estimate z).trans
  calc
    _ ≤ C*(K*|s-t|)*(2*R)^3 := mul_le_mul (mul_le_mul_of_nonneg_left hj hC)
      (pow_le_pow_left₀ (norm_nonneg _) hz 3) (by positivity) (by positivity)
    _ = _ := by ring

/-- The Lipschitz constant of a bilinear diagonal on a ball. -/
theorem quadratic_difference (B : W →L[ℝ] W →L[ℝ] Y) (v w : W) :
    ‖B v v - B w w‖ ≤ ‖B‖*(‖v‖+‖w‖)*‖v-w‖ := by
  have split : B v v - B w w = B (v-w) v + B w (v-w) := by
    rw [map_sub,sub_apply,map_sub]
    abel
  rw [split]
  apply (norm_add_le _ _).trans
  have a := ((B (v-w)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm (v-w)) (norm_nonneg v))
  have b := ((B w).le_opNorm (v-w)).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm w) (norm_nonneg _))
  nlinarith only [a,b]

/-- The actual forcing is a bilinear diagonal in the L⁴ field plus a
physically Lipschitz inhomogeneity. Its time modulus is uniform across
the spectral cutoffs. -/
theorem common_forcing_quarter (J : X →L[ℝ] Y) (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (estimate : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3)
    (K D : ℝ≥0) :
    ∃ H ≥ (0:ℝ), ∀ (f : ℝ → Y), LipschitzWith D f → ∀ (x : ℝ → X), (∀ t, ‖x t‖ ≤ R) → LipschitzWith K (fun t => J (x t)) →
      ∀ s t, |s-t| ≤ 1 → ‖(B (L (x s)) (L (x s))+f s) - (B (L (x t)) (L (x t))+f t)‖ ≤ H*|s-t|^(1/4:ℝ) := by
  let T := (C*K*(2*R)^3)^(1/4:ℝ)
  let Z := ‖B‖*(2*‖L‖*R)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨Z*T+D,by positivity,?_⟩
  intro f hf x hb hJ s t ht
  have low (u : ℝ) : ‖L (x u)‖ ≤ ‖L‖*R := (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hb u) (norm_nonneg _))
  have hq := quadratic_difference B (L (x s)) (L (x t))
  have coeff : ‖B‖*(‖L (x s)‖+‖L (x t)‖) ≤ Z := by
    dsimp only [Z]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
    linarith only [low s,low t]
  have qbd := hq.trans (mul_le_mul coeff (time_quarter J L hC hR estimate x hb hJ s t)
    (norm_nonneg _) hZ)
  have fbd : ‖f s-f t‖ ≤ D*|s-t| := by
    simpa only [dist_eq_norm,Real.norm_eq_abs] using hf.dist_le_mul s t
  have small : |s-t| ≤ |s-t|^(1/4:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg (s-t)) ht
      (show (1/4:ℝ) ≤ 1 by norm_num) (by norm_num)
  have hdiff : (B (L (x s)) (L (x s))+f s) - (B (L (x t)) (L (x t))+f t) =
      (B (L (x s)) (L (x s))-B (L (x t)) (L (x t)))+(f s-f t) := by abel
  rw [hdiff]
  apply (norm_add_le _ _).trans
  dsimp only [T] at *
  nlinarith only [qbd,fbd.trans (mul_le_mul_of_nonneg_left small D.coe_nonneg)]

theorem forcing_quarter (J : X →L[ℝ] Y) (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (estimate : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3)
    {K D : ℝ≥0} (f : ℝ → Y) (hf : LipschitzWith D f) :
    ∃ H ≥ (0:ℝ), ∀ (x : ℝ → X), (∀ t, ‖x t‖ ≤ R) → LipschitzWith K (fun t => J (x t)) →
      ∀ s t, |s-t| ≤ 1 → ‖(B (L (x s)) (L (x s))+f s) - (B (L (x t)) (L (x t))+f t)‖ ≤ H*|s-t|^(1/4:ℝ) := by
  obtain ⟨H,hH,est⟩ := common_forcing_quarter J L B hC hR estimate K D
  exact ⟨H,hH,est f hf⟩

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowHolder
