-- Adapted from this LOT tree, o058/x0145 at 3ff22c7, LinearCylinder.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FullCylinderEstimate
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowHolder

/-! # Uniform graph estimates for the linearized continuation equation -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Set Filter Real UniformSpace
open scoped Topology NNReal

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Uniform norms of a source or coefficient on unit time intervals. -/
structure QuarterBound {Z : Type*} [NormedAddCommGroup Z] (f : ℝ → Z) (k : ℝ) : Prop where
  cont : Continuous f
  size : ∀ t, ‖f t‖ ≤ k
  incr : ∀ s t, |s-t| ≤ 1 → ‖f s-f t‖ ≤ k*|s-t|^(1/4:ℝ)

theorem QuarterBound.nonneg {Z : Type*} [NormedAddCommGroup Z] {f : ℝ → Z} {k : ℝ}
    (h : QuarterBound f k) : 0 ≤ k := (norm_nonneg (f 0)).trans (h.size 0)

/-- Subcritical interpolation with any prescribed relative graph coefficient. -/
theorem interpolate_small (J : X →L[ℝ] Y) (L : X →L[ℝ] W) {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) :
    ∃ Q ≥ (0:ℝ), ∀ z, ‖L z‖ ≤ η*‖z‖ + Q*‖J z‖ := by
  refine ⟨‖L‖*(C/η^4),by positivity,?_⟩
  intro z
  by_cases h : C*‖J z‖ ≤ η^4*‖z‖
  · have H := (interp z).trans (mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg _) 3))
    have H' : ‖L z‖ ≤ η*‖z‖ := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
      (by nlinarith only [H])
    exact H'.trans (le_add_of_nonneg_right (by positivity))
  · have H : ‖z‖ ≤ C/η^4 * ‖J z‖ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith only [lt_of_not_ge h]
    have := (L.le_opNorm z).trans (mul_le_mul_of_nonneg_left H (norm_nonneg _))
    nlinarith only [this,mul_nonneg hη.le (norm_nonneg z)]

/-- The two estimates needed from the unperturbed operator along a path.
They hold both for full solutions and in a finite spectral window. -/
structure CylinderControl (J : X →L[ℝ] Y) (x : ℝ → X) (f : ℝ → Y) : Prop where
  speed : ∀ t, DifferentiableAt ℝ (fun s => J (x s)) t ∧
    ‖deriv (fun s => J (x s)) t‖ ≤ ‖x t‖ + ‖f t‖

def GraphEstimate (J : X →L[ℝ] Y) (D ε : ℝ) (x : ℝ → X) (f : ℝ → Y) : Prop :=
  ∀ {U M H : ℝ}, (∀ t, ‖J (x t)‖ ≤ U) → Continuous f → (∀ t, ‖f t‖ ≤ M) → 0 ≤ H →
    (∀ s t, |s-t| ≤ 1 → ‖f s-f t‖ ≤ H*|s-t|^(1/4:ℝ)) →
    ∀ t, ‖x t‖ ≤ D*U + 5*M + ε*H

private theorem time_quarter_scaled (J : X →L[ℝ] Y) (L : X →L[ℝ] W) {C R S : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hS : 0 ≤ S) (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3)
    (x : ℝ → X) (bound : ∀ t, ‖x t‖ ≤ R)
    (lip : LipschitzWith ⟨S*R,mul_nonneg hS hR⟩ (fun t => J (x t))) (s t : ℝ) :
    ‖L (x s)-L (x t)‖ ≤ (8*C*S)^(1/4:ℝ)*R*|s-t|^(1/4:ℝ) := by
  have h := FlowHolder.time_quarter J L hC hR interp x bound lip s t
  change _ ≤ (C*(S*R)*(2*R)^3)^(1/4:ℝ)*_ at h
  rwa [show C*(S*R)*(2*R)^3 = (8*C*S)*R^4 by ring,Real.mul_rpow (by positivity) (by positivity),
    show (R^4)^(1/4:ℝ) = R by simpa only [Nat.cast_ofNat,one_div] using
      Real.pow_rpow_inv_natCast hR (by decide : 4 ≠ 0)] at h

/-- A bounded entire solution of the linearized equation has a graph bound
depending only on the uniform physical value, inhomogeneity and coefficient.
The individual graph radius of the path disappears from the estimate. -/
theorem linear_bound (J : X →L[ℝ] Y) (L : X →L[ℝ] W) {C k : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) :
    ∃ ε > (0:ℝ), ∀ D ≥ (1:ℝ), ∃ E ≥ (1:ℝ), ∀ (x : ℝ → X) (K : ℝ → W →L[ℝ] Y) (g : ℝ → Y)
      {U G : ℝ}, Continuous x → (∃ R, ∀ t, ‖x t‖ ≤ R) → (∀ t, ‖J (x t)‖ ≤ U) →
      QuarterBound K k → QuarterBound g G →
      CylinderControl J x (fun t => K t (L (x t)) + g t) →
      GraphEstimate J D ε x (fun t => K t (L (x t)) + g t) →
      ∀ t, ‖x t‖ ≤ E*(U+G) := by
  let S := 2+k*‖L‖
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let H₀ := k*(‖L‖+(8*C*S)^(1/4:ℝ))+1
  have hH : 0 ≤ H₀ := by dsimp [H₀]; positivity
  let ε := 1/(4*(H₀+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have smallH : ε*H₀ ≤ 1/4 := by dsimp [ε]; rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]; linarith
  let η := 1/(20*(k+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have smallK : 5*k*η ≤ 1/4 := by dsimp [η]; rw [mul_one_div,div_le_iff₀ (by positivity)]; linarith
  obtain ⟨Q,hQ,low⟩ := interpolate_small J L hC hη interp
  refine ⟨ε,hε,?_⟩
  intro D hD
  refine ⟨2*(D+5*k*Q+6),by nlinarith only [hD,mul_nonneg hk hQ],?_⟩
  intro x K g U G hx ⟨B,hB⟩ xu hK hg hc est
  let f := fun t => K t (L (x t)) + g t
  let r := ⨆ t, ‖x t‖
  have xr (t : ℝ) : ‖x t‖ ≤ r := le_ciSup ⟨B,fun _ ⟨u,e⟩ => e ▸ hB u⟩ t
  have hr : 0 ≤ r := (norm_nonneg _).trans (xr 0)
  have hG := hg.nonneg
  have hU : 0 ≤ U := (norm_nonneg _).trans (xu 0)
  let R := r+G
  have hR : 0 ≤ R := add_nonneg hr hG
  have xR (t : ℝ) : ‖x t‖ ≤ R := (xr t).trans (le_add_of_nonneg_right hG)
  have gR : G ≤ R := le_add_of_nonneg_left hr
  have lb (t : ℝ) : ‖L (x t)‖ ≤ ‖L‖*R := (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (xR t) (norm_nonneg _))
  have lip : LipschitzWith ⟨S*R,mul_nonneg hS hR⟩ (fun t => J (x t)) := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t => (hc.speed t).1)
    intro t
    change ‖deriv (fun s => J (x s)) t‖ ≤ S*R
    have H := ((K t).le_opNorm (L (x t))).trans (mul_le_mul (hK.size t) (lb t) (norm_nonneg _) hk)
    have hf := (norm_add_le (K t (L (x t))) (g t)).trans (add_le_add H ((hg.size t).trans gR))
    exact (hc.speed t).2.trans ((add_le_add (xR t) hf).trans_eq (by dsimp [S]; ring))
  have mod (s t : ℝ) (ht : |s-t| ≤ 1) : ‖f s-f t‖ ≤ H₀*R*|s-t|^(1/4:ℝ) := by
    have a := ((K s-K t).le_opNorm (L (x s))).trans
      (mul_le_mul (hK.incr s t ht) (lb s) (norm_nonneg _) (by positivity))
    have b := ((K t).le_opNorm (L (x s)-L (x t))).trans (mul_le_mul (hK.size t)
      (time_quarter_scaled J L hC hR hS interp x xR lip s t) (norm_nonneg _) hk)
    have c := (hg.incr s t ht).trans (mul_le_mul_of_nonneg_right gR (by positivity))
    have split : f s - f t = (K s-K t) (L (x s)) + K t (L (x s)-L (x t)) + (g s-g t) := by
      simp only [f,sub_apply,map_sub]
      abel
    rw [split]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((norm_add_le _ _).trans (add_le_add a b)) c).trans_eq
    dsimp only [H₀]
    ring
  have fm (t : ℝ) : ‖f t‖ ≤ k*(η*R + Q*U)+G := by
    apply (norm_add_le _ _).trans (add_le_add _ (hg.size t))
    apply ((K t).le_opNorm _).trans
    apply mul_le_mul (hK.size t) _ (norm_nonneg _) hk
    exact (low _).trans (add_le_add (mul_le_mul_of_nonneg_left (xR t) hη.le) (mul_le_mul_of_nonneg_left (xu t) hQ))
  have hf : Continuous f := (hK.cont.clm_apply (L.continuous.comp hx)).add hg.cont
  have e := est xu hf fm (mul_nonneg hH hR) mod
  have re := ciSup_le e
  have mH := mul_le_mul_of_nonneg_right smallH hR
  have mK := mul_le_mul_of_nonneg_right smallK hR
  change r ≤ _ at re
  change _ ≤ (1/4)*R at mH mK
  have aux : r ≤ 2*(D+5*k*Q)*U+11*G := by
    dsimp only [R] at re mH mK
    linarith only [re,mH,mK]
  intro t
  apply (xr t).trans (aux.trans _)
  nlinarith only [mul_nonneg (show 0 ≤ D by linarith) hG,mul_nonneg (mul_nonneg hk hQ) hG,hG,hU]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
