-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/TrialColumn.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/TrialColumn.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.Residual
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.MagneticJet

/-! # Heat residual of a curvature-corrected Gaussian spinor -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedWeitzenbock NavierStokesR3.Comparison
open scoped ContDiff RealInnerProductSpace

noncomputable section

private theorem sum_three_bound {V : Type*} [SeminormedAddCommGroup V]
    (f : Fin 3 → V) (K : ℝ) (h : ∀ i, ‖f i‖ ≤ K) : ‖∑ i, f i‖ ≤ 3*K := calc
  _ ≤ ∑ i, ‖f i‖ := norm_sum_le .. 
  _ ≤ ∑ _i : Fin 3, K := Finset.sum_le_sum fun i _ ↦ h i
  _ = _ := by simp

/-- The part of the square left after the scalar Hessian and the frozen
curvature matrix. The mixed magnetic drift retains its scalar cancellation. -/
theorem lower_order_column_bound
    (F J : Fin 3 → Fin 3 → ℝ) (w b : Fin 3 → ℝ)
    (Y Z : SpinEnd) (dY : Fin 3 → SpinEnd) (g : ℝ) (v : Spinor)
    {j₀ w₀ y₀ : ℝ} (hg : 0 ≤ g)
    (hj : ∀ i j, |J i j| ≤ j₀) (hw : ∀ i, |w i| ≤ w₀)
    (hy : ∀ i, ‖dY i-spinCliffImag (fun j ↦ F i j/2)‖ ≤ y₀) :
    ‖(∑ i, cliffL i (∑ j, J i j • cliffL j v)) +
      g • (∑ i, cliffL i ((dY i-spinCliffImag (fun j ↦ F i j/2)) v)) +
      ((∑ i, cliffL i (w i • Z v)) + Z (∑ j, w j • cliffL j v)) +
      (-2*Complex.I*(∑ i, b i*w i : ℝ)) • v + g • Y (Y v)‖ ≤
      (9*j₀ + 3*g*y₀ + 6*w₀*‖Z‖ + 2*|∑ i, b i*w i| + g*‖Y‖^2)*‖v‖ := by
  let A := ∑ i, cliffL i (∑ j, J i j • cliffL j v)
  let K i := dY i-spinCliffImag (fun j ↦ F i j/2)
  let B := g • (∑ i, cliffL i (K i v))
  let U := (∑ i, cliffL i (w i • Z v)) + Z (∑ j, w j • cliffL j v)
  let D := (-2*Complex.I*(∑ i, b i*w i : ℝ)) • v
  let Q := g • Y (Y v)
  have hA : ‖A‖ ≤ 3*(3*(j₀*‖v‖)) := by
    apply sum_three_bound
    intro i
    rw [cliff_preserves_norm]
    apply sum_three_bound
    intro j
    rw [norm_smul,cliff_preserves_norm]
    exact mul_le_mul_of_nonneg_right (hj i j) (norm_nonneg v)
  have hB : ‖B‖ ≤ g*(3*(y₀*‖v‖)) := by
    change ‖g • _‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hg]
    apply mul_le_mul_of_nonneg_left _ hg
    apply sum_three_bound
    intro i
    rw [cliff_preserves_norm]
    exact ((K i).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hy i) (norm_nonneg v))
  have hU₁ : ‖∑ i, cliffL i (w i • Z v)‖ ≤ 3*(w₀*(‖Z‖*‖v‖)) := by
    apply sum_three_bound
    intro i
    rw [cliff_preserves_norm,norm_smul]
    exact mul_le_mul (hw i) (Z.le_opNorm v) (norm_nonneg _) ((abs_nonneg _).trans (hw i))
  have hU₂ : ‖∑ i, w i • cliffL i v‖ ≤ 3*(w₀*‖v‖) := by
    apply sum_three_bound
    intro i
    rw [norm_smul,cliff_preserves_norm]
    exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg v)
  have hU : ‖U‖ ≤ 3*(w₀*(‖Z‖*‖v‖)) + ‖Z‖*(3*(w₀*‖v‖)) :=
    (norm_add_le ..).trans (add_le_add hU₁ ((Z.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hU₂ (norm_nonneg Z))))
  have hD : ‖D‖ = 2*|∑ i, b i*w i| * ‖v‖ := by
    simp only [D,norm_smul,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
    norm_num
  have hQ : ‖Q‖ ≤ g*(‖Y‖*(‖Y‖*‖v‖)) := by
    change ‖g • Y (Y v)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left ((Y.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Y.le_opNorm _) (norm_nonneg Y))) hg
  change ‖A+B+U+D+Q‖ ≤ _
  linarith only [norm_add_le A B,norm_add_le (A+B) U,norm_add_le (A+B+U) D,
    norm_add_le (A+B+U+D) Q,hA,hB,hU,hD,hQ]

/-- A trial fundamental-solution column with its first magnetic correction. -/
def trialColumn (b : Fin 3 → ℝ) (v : Spinor) (t : ℝ) (x : HeatSpace) : Spinor :=
  heatKernel t x • magneticAmplitude t b v

theorem trialColumn_time {t : ℝ} (ht : 0 < t) (x : HeatSpace) (b : Fin 3 → ℝ) (v : Spinor) :
    deriv (fun s ↦ trialColumn b v s x) t =
      deriv (fun s ↦ heatKernel s x) t • magneticAmplitude t b v +
      heatKernel t x • spinCliffImag b v := by
  have hm : HasDerivAt (fun s : ℝ ↦ magneticAmplitude s b v) (spinCliffImag b v) t := by
    change HasDerivAt (fun s : ℝ ↦ v+s • spinCliffImag b v) _ t
    simpa using ((hasDerivAt_id t).smul_const (spinCliffImag b v)).const_add v
  have hg := gaussian_time_derivative ht x
  have hd := hg.smul hm
  change HasDerivAt (fun s ↦ trialColumn b v s x) _ t at hd
  rw [hd.deriv, hg.deriv, add_comm]

/-- Bound the actual heat equation residual at a point. Each of the jet bounds
can be supplied by the radial gauge and the normalized-frame estimates. -/
theorem trialColumn_residual {t : ℝ} (ht : 0 < t) (x : HeatSpace)
    (X : Fin 3 → HeatSpace → HeatSpace) (Y : HeatSpace → SpinEnd)
    (Z : SpinEnd) (F : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → ℝ)
    (hF : ∀ i j, F i j = -F j i) (hX : ∀ i, DifferentiableAt ℝ (X i) x)
    (hY : DifferentiableAt ℝ Y x) (hval : Y x = Z + spinCliffImag b) (v : Spinor)
    {j₀ w₀ y₀ : ℝ}
    (hj : ∀ i j, |fderiv ℝ (heatKernel t) x (fderiv ℝ (X j) x (X i x))| ≤ j₀)
    (hw : ∀ i, |fderiv ℝ (heatKernel t) x (X i x)| ≤ w₀)
    (hy : ∀ i, ‖fderiv ℝ Y x (X i x) - spinCliffImag (fun j ↦ F i j/2)‖ ≤ y₀) :
    let B i := F (i+1) (i+2)
    let G := heatKernel t x
    let H := fderiv ℝ (fderiv ℝ (heatKernel t)) x
    ‖deriv (fun s ↦ trialColumn B v s x) t +
      chartDirac X Y (chartDirac X Y (trialColumn B v t)) x‖ ≤
      (|deriv (fun s ↦ heatKernel s x) t - ∑ i, H (X i x) (X i x)| +
        (9*j₀ + 3*G*y₀ + 6*w₀*‖Z‖ + 2*|∑ i, b i * fderiv ℝ (heatKernel t) x (X i x)| +
          G*‖Y x‖^2)) * ‖magneticAmplitude t B v‖ + G*t*(∑ i, B i^2)*‖v‖ := by
  dsimp only
  let B i := F (i+1) (i+2)
  let V := magneticAmplitude t B v
  let G := heatKernel t x
  let G' := deriv (fun s ↦ heatKernel s x) t
  let d := fderiv ℝ (heatKernel t) x
  let H i j := fderiv ℝ (fderiv ℝ (heatKernel t)) x (X i x) (X j x)
  let J i j := d (fderiv ℝ (X j) x (X i x))
  let w i := d (X i x)
  let dY i := fderiv ℝ Y x (X i x)
  let h := ∑ i, H i i
  let q := ∑ i, B i^2
  let squareColumn := chartDirac X Y (chartDirac X Y (trialColumn B v t)) x
  let R := squareColumn - ((-h) • V - G • spinCliffImag B V)
  let c₀ := 9*j₀ + 3*G*y₀ + 6*w₀*‖Z‖ + 2*|∑ i, b i*w i| + G*‖Y x‖^2
  have hG : 0 ≤ G := heatKernel_nonneg ht.le x
  have hq : 0 ≤ q := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hs (i j) : H i j = H j i := by
    dsimp only [H]
    rw [gaussian_hessian ht,gaussian_hessian ht,real_inner_comm (X i x) (X j x)]
    ring
  have hexp := chartDirac_square_column X Y ((contDiff_heatKernel t).of_le (by norm_cast))
    hX hY V
  have hr := dirac_square_remainder H J F w b (Y x) Z dY G V hs hF hval
  have heq : R = (∑ i, cliffL i (∑ j, J i j • cliffL j V)) +
      G • (∑ i, cliffL i ((dY i - spinCliffImag (fun j ↦ F i j/2)) V)) +
      ((∑ i, cliffL i (w i • Z V)) + Z (∑ j, w j • cliffL j V)) +
      (-2*Complex.I*(∑ i, b i*w i : ℝ)) • V + G • Y x (Y x V) := by
    dsimp only [R,squareColumn]
    change chartDirac X Y (chartDirac X Y (fun y ↦ heatKernel t y • V)) x - _ = _
    rw [hexp]
    change ((∑ i, cliffL i ((∑ j, (J i j + H i j) • cliffL j V) +
      (G • dY i V + w i • Y x V))) + Y x ((∑ j, w j • cliffL j V) + G • Y x V)) - _ = _
    rw [hr]
    dsimp only [h,B]
    abel
  have hR : ‖R‖ ≤ c₀*‖V‖ := by
    rw [heq]
    exact lower_order_column_bound F J w b (Y x) Z dY G V hG hj hw hy
  have hBV : spinCliffImag B V = spinCliffImag B v + (t*q) • v := by
    change spinCliffImag B (v + t • spinCliffImag B v) = _
    rw [map_add,ContinuousLinearMap.map_smul_of_tower,magnetic_matrix_square,smul_smul]
  have hnet : deriv (fun s ↦ trialColumn B v s x) t + squareColumn =
      (G'-h) • V - (G*(t*q)) • v + R := by
    rw [trialColumn_time ht]
    dsimp only [R]
    rw [hBV,smul_add,smul_smul,sub_smul,neg_smul]
    change G' • V + G • spinCliffImag B v + squareColumn = _
    abel
  change ‖deriv (fun s ↦ trialColumn B v s x) t + squareColumn‖ ≤ (|G'-h| + c₀)*‖V‖ + G*t*q*‖v‖
  rw [hnet]
  have he₁ := norm_sub_le ((G'-h) • V) ((G*(t*q)) • v)
  have he₂ := norm_add_le ((G'-h) • V - (G*(t*q)) • v) R
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg hG (mul_nonneg ht.le hq)),
    Real.norm_eq_abs] at he₁
  linarith only [he₁,he₂,hR]

end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
