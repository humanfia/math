-- Adapted from this LOT tree, o070/x0171 at deb4397, CorrectedInterior.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, CorrectedInterior.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, CorrectedInterior.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorSpectrum
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorModulus
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorAbsorption

/-! # Interior graph estimates for the Coulomb-corrected nonlinearity

The scalar correction can depend on both the spinor and the magnetic residual.
Only its difference on the observed fields enters the spectral estimate. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior

open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open Set Real UniformSpace
open scoped NNReal RealInnerProductSpace

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The time modulus stays linear in the graph radius after the scalar
correction, provided its measured source differences are controlled. -/
theorem modulus (J A : X →L[ℝ] Y) (L : X →L[ℝ] W)
    {C : ℝ} (hC : 0 ≤ C) (interp : ∀ x, ‖L x‖^4 ≤ C*‖J x‖*‖x‖^3)
    {M K D : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ U ≥ (0:ℝ), ∀ (S : Set ℝ), Convex ℝ S → ∀ (R : ℝ), 1 ≤ R →
      ∀ (x : ℝ → X) (f : ℝ → Y),
      (∀ t ∈ S, ‖x t‖ ≤ R) → (∀ t ∈ S, ‖f t‖ ≤ M) →
      (∀ s ∈ S, ∀ t ∈ S, ‖f s-f t‖ ≤
        K*(1+‖L (x s)‖+‖L (x t)‖)*‖L (x s)-L (x t)‖+D*|s-t|) →
      (∀ t ∈ S, HasDerivAt (fun s => J (x s)) (-(A (x t)+f t)) t) →
      ∀ s ∈ S, ∀ t ∈ S, |s-t| ≤ 1 → ‖f s-f t‖ ≤ U*R*|s-t|^(1/8:ℝ) := by
  let V := ‖A‖+M
  let T := (8*C*V)^(1/4:ℝ)
  let H := K*(1+2*‖L‖)*T+D
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨sqrt (2*M*H),sqrt_nonneg _,?_⟩
  intro S hS R hR x f bound fbd difference vel s hs t ht hst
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
  have hL := InteriorModulus.field_increment J L hC hV interp hR0 hd (bound s hs) (bound t ht) hdiff
  have size (z : ℝ) (hz : z ∈ S) : ‖L (x z)‖ ≤ ‖L‖*R :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound z hz) (norm_nonneg L))
  have factor : 1+‖L (x s)‖+‖L (x t)‖ ≤ (1+2*‖L‖)*R := by
    nlinarith only [hR,size s hs,size t ht]
  have hp : d ≤ d^(1/4:ℝ) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge_of_imp hd hst (show (1/4:ℝ) ≤ 1 by norm_num) (by norm_num)
  have hr : 1 ≤ R^2 := by nlinarith [sq_nonneg (R-1)]
  have htime : ‖f s-f t‖ ≤ H*R^2*d^(1/4:ℝ) := by
    apply (difference s hs t ht).trans
    change K*(1+‖L (x s)‖+‖L (x t)‖)*‖L (x s)-L (x t)‖+D*d ≤ _
    have v := mul_le_mul (mul_le_mul_of_nonneg_left factor hK) hL (norm_nonneg _) (by positivity)
    have q := mul_le_mul_of_nonneg_right hr (show 0 ≤ D*d^(1/4:ℝ) by positivity)
    dsimp only [H,T]
    nlinarith only [v,q,mul_le_mul_of_nonneg_left hp hD]
  have amp : ‖f s-f t‖ ≤ 2*M := by linarith only [norm_sub_le (f s) (f t),fbd s hs,fbd t ht]
  have powers : (d^(1/8:ℝ))^2 = d^(1/4:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hd]
    norm_num
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ sqrt (2*M*H)*R*d^(1/8:ℝ))
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),powers,sq]
  nlinarith only [mul_le_mul amp htime (norm_nonneg _) (by positivity : 0 ≤ 2*M)]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A : V →ₗ[ℝ] V} (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

include b in
/-- The window-independent graph radius for the Coulomb family follows from a
common physical bound and the corrected nonlinear source estimate on one slab. -/
theorem graph_bound (hA : A.IsSymmetric) (L : GraphHilbert.Space A →L[ℝ] W)
    {C : ℝ} (hC : 0 ≤ C) (interp : ∀ x, ‖L x‖^4 ≤ C*‖F (GraphHilbert.inclusion A x)‖*‖x‖^3)
    {M K D : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ U : ℝ, ∀ (x : ℝ → GraphHilbert.Space A) (f : ℝ → Y), Continuous x → Continuous f →
      (∀ s, |s| ≤ 1 → ∀ t, |t| ≤ 1 → ‖f s-f t‖ ≤
        K*(1+‖L (x s)‖+‖L (x t)‖)*‖L (x s)-L (x t)‖+D*|s-t|) →
      (∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x s))) (-(F (GraphHilbert.action A (x t))+f t)) t) →
      (∀ t, |t| ≤ 1 → ‖F (GraphHilbert.inclusion A (x t))‖ ≤ M ∧ ‖f t‖ ≤ M) →
      ‖x 0‖ ≤ U := by
  let J := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.inclusion A)
  let T := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.action A)
  obtain ⟨U₀,hU₀,est⟩ := modulus J T L hC interp hM hK hD
  obtain ⟨U,absorb⟩ := InteriorAbsorption.center_bound (K := 16*U₀) (A := 1+5*M) (α := 1/8)
    (by positivity) (by positivity) (by norm_num)
  refine ⟨U,?_⟩
  intro x f cx cf diff flow phys
  let u s := 1+‖x s‖
  have hu (s : ℝ) : 1 ≤ u s := by dsimp [u]; linarith [norm_nonneg (x s)]
  have step (t h R : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hR : 1 ≤ R)
      (inner : ∀ s, |s-t| ≤ h → |s| ≤ 1 ∧ u s ≤ R) :
      u t ≤ (1+5*M)*(1+h⁻¹)+(16*U₀)*R*h^(1/8:ℝ) := by
    let S := Icc (t-h) (t+h)
    have ins (s : ℝ) : s ∈ S ↔ |s-t| ≤ h := by
      change (t-h ≤ s ∧ s ≤ t+h) ↔ _
      rw [abs_le]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    have on (s : ℝ) (hs : s ∈ S) := inner s ((ins s).mp hs)
    have atCenter : t ∈ S := (ins t).mpr (by simpa using hh.le)
    have hb (s : ℝ) (hs : s ∈ S) : ‖x s‖ ≤ R := by
      have h' : 1+‖x s‖ ≤ R := (on s hs).2
      linarith
    have htime := est S (convex_Icc ..) R hR x f hb (fun s hs => (phys s (on s hs).1).2)
      (fun s hs t ht => diff s (on s hs).1 t (on t ht).1) (fun s _ => flow s)
    have hpow : 0 < (1/8:ℝ) := by norm_num
    have hMcenter := phys t (on t atCenter).1
    have ha := InteriorSpectrum.action_from_field b F hA x f cf flow hh hpow hM
      (mul_nonneg hU₀ (zero_le_one.trans hR)) (fun s hs => (phys s (inner s hs).1).1) hMcenter.2
      (fun s hs => htime t atCenter s ((ins s).mpr (by simpa only [abs_sub_comm s t] using hs)) (hs.trans hh1))
    have graph : ‖x t‖ ≤ ‖F (GraphHilbert.inclusion A (x t))‖+‖F (GraphHilbert.action A (x t))‖ := by
      rw [F.norm_map,F.norm_map]
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [GraphHilbert.completed_norm_sq A (x t),
        mul_nonneg (norm_nonneg (GraphHilbert.inclusion A (x t))) (norm_nonneg (GraphHilbert.action A (x t)))]
    dsimp only [u]
    nlinarith only [ha,graph,hMcenter.1,inv_nonneg.mpr hh.le,
      mul_nonneg hM (inv_nonneg.mpr hh.le)]
  have top := absorb u (continuous_const.add cx.norm) hu step
  change 1+‖x 0‖ ≤ U at top
  linarith

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
