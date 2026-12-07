-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/CutoffEstimate.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.ChartCutoff

/-! # The cutoff commutator at the parabolic scale -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open NavierStokesR3.Comparison Filter
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

/-- The commutator with a spatial cutoff only uses first derivatives of the
spinor. In a radial gauge its coefficients grow at most like 1 + r |z|. -/
theorem cutoff_gaussian_commutator {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) :
    ∃ C ≥ (0 : ℝ), ∀ (κ : HeatSpace → ℝ) (X : Fin 3 → HeatSpace → HeatSpace)
      (Y : HeatSpace → SpinEnd) (r t : ℝ) (z : HeatSpace) (v : Spinor),
      1 ≤ r → 0 < t → r*t ≤ 1 → ContDiff ℝ ∞ κ →
      ‖fderiv ℝ κ z‖ ≤ k → ‖fderiv ℝ (fderiv ℝ κ) z‖ ≤ k →
      (∀ i, DifferentiableAt ℝ (X i) z) → (∀ i, ‖X i z‖ ≤ m) →
      (∀ i, ‖fderiv ℝ (X i) z‖ ≤ m) → DifferentiableAt ℝ Y z →
      ‖Y z‖ ≤ m*(1+r*‖z‖) →
      let D := chartDirac X Y
      ‖D (D (fun w => κ w • heatKernel t w • v)) z -
        κ z • D (D (fun w => heatKernel t w • v)) z‖ ≤
        C*(1/Real.sqrt t+r*Real.sqrt r*Real.sqrt t+r^2*t)*heatKernel (2*t) z*‖v‖ := by
  obtain ⟨S,hS,hscale⟩ := parabolic_residual_envelope
  let b := 3*k*m
  let a := 3*(k+k)*m^2
  let c := 6*m*b+3*a+2*m*b
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨c*S, mul_nonneg hc hS.le, ?_⟩
  intro κ X Y r t z v hr ht hrt hκ hk₁ hk₂ hX hXm hdXm hY hYm
  dsimp only
  obtain ⟨hA,hsym,hdsym⟩ := cutoffSymbol_bounds X κ z
    ((hκ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z) hX hm hk hk hXm hdXm hk₁ hk₂
  let G := heatKernel t z
  have hG : 0 ≤ G := heatKernel_nonneg ht.le z
  let w := ‖z‖/(2*t)*G*m
  have hw₀ : 0 ≤ w := by dsimp [w]; positivity
  have hw (i) : |fderiv ℝ (heatKernel t) z (X i z)| ≤ w := by
    rw [(hasFDerivAt_heatKernel ht z).fderiv]
    change |(-(G/(2*t))) * ⟪z,X i z⟫| ≤ _
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ G/(2*t))]
    calc
      _ ≤ G/(2*t) * (‖z‖*m) := by
        gcongr
        exact (abs_real_inner_le_norm ..).trans
          (mul_le_mul_of_nonneg_left (hXm _) (norm_nonneg z))
      _ = w := by dsimp only [w]; ring
  have hcomm := chartDirac_cutoff_commutator X Y κ (heatKernel t) z v
    ((contDiff_heatKernel t).of_le (by norm_cast)) (.of_forall (hκ.differentiable (by simp)))
    hX hY hA hw hdsym hG
  let W := spatialErrorWeight r t ‖z‖
  have hW : 1+‖z‖/t ≤ W := by
    dsimp only [W,spatialErrorWeight]
    linarith only [show 0 ≤ ‖z‖^3/t^2 by positivity,show 0 ≤ r*Real.sqrt r*‖z‖ by positivity,
      show 0 ≤ r*‖z‖^3/t by positivity,show 0 ≤ r^2*(‖z‖^2+t) by positivity]
  have h₁ : 1 ≤ W := (le_add_of_nonneg_right (by positivity)).trans hW
  have h₂ : ‖z‖/(2*t) ≤ W := by
    linarith only [hW, show 0 ≤ ‖z‖/t by positivity,show ‖z‖/(2*t) = (‖z‖/t)/2 by ring]
  have h₃ : 1+r*‖z‖ ≤ W := by
    apply le_trans _ hW
    apply add_le_add_right
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ ht).mpr hrt |>.trans_eq (one_div t)) (norm_nonneg _)
  have hGG := mul_le_mul_of_nonneg_right h₁ hG
  have hw' : w ≤ m*(G*W) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hG) hm).trans_eq (by ring)
  have hgy : G*‖Y z‖ ≤ m*(G*W) := calc
    _ ≤ G*(m*W) := mul_le_mul_of_nonneg_left (hYm.trans (mul_le_mul_of_nonneg_left h₃ hm)) hG
    _ = _ := by ring
  have hpre : 6*w*‖cutoffSymbol X κ z‖ + 3*G*a + 2*G*‖Y z‖*‖cutoffSymbol X κ z‖ ≤ c*(G*W) := by
    have hleft := mul_le_mul hw' hsym (norm_nonneg _) (by positivity : 0 ≤ m*(G*W))
    have hmid := mul_le_mul_of_nonneg_right hGG ha
    have hright := mul_le_mul hgy hsym (norm_nonneg _) (by positivity : 0 ≤ m*(G*W))
    dsimp only [c,b,a] at *
    linarith only [hleft,hmid,hright]
  exact hcomm.trans (mul_le_mul_of_nonneg_right (hpre.trans
    ((mul_le_mul_of_nonneg_left (hscale hr ht hrt z) hc).trans_eq (by ring))) (norm_nonneg v))

end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
