-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/DiracColumn.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/DiracColumn.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.CliffordTrace

/-! # Squaring the coordinate Dirac operator on scalar heat columns -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedWeitzenbock
open scoped ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coordinate Dirac operator with frame fields X and the full zeroth-order
matrix Y, including the connection potential. -/
def chartDirac (X : Fin 3 → V → V) (Y : V → SpinEnd) (s : V → Spinor) (x : V) : Spinor :=
  (∑ i, cliffL i (fderiv ℝ s x (X i x))) + Y x (s x)

theorem chartDirac_scalar (X : Fin 3 → V → V) (Y : V → SpinEnd)
    {g : V → ℝ} {x : V} (hg : DifferentiableAt ℝ g x) (v : Spinor) :
    chartDirac X Y (fun y ↦ g y • v) x =
      (∑ i, fderiv ℝ g x (X i x) • cliffL i v) + g x • Y x v := by
  rw [chartDirac, hg.hasFDerivAt.smul_const v |>.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.map_smul_of_tower]

/-- A formula retaining the differentiated frame and perturbation in distinct
terms. The constant spinor v can be an arbitrary corrected column. -/
theorem chartDirac_square_column (X : Fin 3 → V → V) (Y : V → SpinEnd)
    {g : V → ℝ} {x : V} (hg : ContDiff ℝ 2 g)
    (hX : ∀ i, DifferentiableAt ℝ (X i) x) (hY : DifferentiableAt ℝ Y x) (v : Spinor) :
    let X₀ i := X i x
    let d := fderiv ℝ g x
    let H := fderiv ℝ (fderiv ℝ g) x
    chartDirac X Y (chartDirac X Y (fun y ↦ g y • v)) x =
      (∑ i, cliffL i ((∑ j, (d (fderiv ℝ (X j) x (X₀ i)) + H (X₀ i) (X₀ j)) • cliffL j v) +
        (g x • (fderiv ℝ Y x (X₀ i)) v + d (X₀ i) • Y x v))) +
      Y x ((∑ j, d (X₀ j) • cliffL j v) + g x • Y x v) := by
  dsimp only
  let d := fderiv ℝ g
  let w (j : Fin 3) (y : V) := d y (X j y)
  let q (j : Fin 3) (y : V) := w j y • cliffL j v
  let z (y : V) := g y • Y y v
  have hde : DifferentiableAt ℝ d x := (hg.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hw (j) : DifferentiableAt ℝ (w j) x := hde.clm_apply (hX j)
  have hq (j) : DifferentiableAt ℝ (q j) x := (hw j).smul_const _
  have hYv := ((ContinuousLinearMap.apply ℂ Spinor v).restrictScalars ℝ).hasFDerivAt.comp x
    hY.hasFDerivAt
  have hz := (hg.differentiable (by norm_num) x).hasFDerivAt.smul hYv
  have heq : chartDirac X Y (fun y ↦ g y • v) = fun y ↦ (∑ j, q j y) + z y :=
    funext fun y ↦ chartDirac_scalar X Y (hg.differentiable (by norm_num) y) v
  have hq' (j) (u : V) :
      fderiv ℝ (q j) x u =
        (d x (fderiv ℝ (X j) x u) + fderiv ℝ d x u (X j x)) • cliffL j v := by
    have he := ((hde.hasFDerivAt.clm_apply (hX j).hasFDerivAt).smul_const (cliffL j v)).fderiv
    exact DFunLike.congr_fun he u
  have hz' (u : V) : fderiv ℝ z x u =
      g x • (fderiv ℝ Y x u) v + d x u • Y x v := by
    exact DFunLike.congr_fun hz.fderiv u
  have hsum : DifferentiableAt ℝ (fun y ↦ ∑ j, q j y) x := DifferentiableAt.fun_sum fun j _ ↦ hq j
  have hzD : DifferentiableAt ℝ z x := hz.differentiableAt
  rw [heq,chartDirac, fderiv_fun_add hsum hzD,
    fderiv_fun_sum (fun j _ ↦ hq j)]
  simp only [sum_apply,add_apply,hq',hz']
  rfl

/-- Contracting the symmetric second derivative with two Clifford matrices
retains only the scalar diagonal. -/
theorem cliff_symmetric_contraction (H : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j, H i j = H j i) (v : Spinor) :
    (∑ i, cliffL i (∑ j, H i j • cliffL j v)) = -(∑ i, H i i) • v := by
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [Fin.sum_univ_three, cliff, Complex.real_smul, smul_eq_mul,
      hs 1 0, hs 2 0, hs 2 1, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring

/-- At the center of a radial gauge, the antisymmetric half of the connection
jet is the magnetic zeroth-order term in the square of Dirac. -/
theorem cliff_curvature_contraction (F : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j, F i j = -F j i) (v : Spinor) :
    (∑ i, cliffL i (spinCliffImag (fun j ↦ F i j / 2) v)) =
      -(spinCliffImag (fun i ↦ F (i+1) (i+2)) v) := by
  have hdiag (i) : F i i = 0 := by linarith only [hs i i]
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [Fin.sum_univ_three, spinCliffImag, imagCoeff_apply,cliff, smul_eq_mul, hdiag,
      hs 1 0, hs 2 0, hs 2 1, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring

/-- All first derivatives of the radial Gaussian coupled to the connection
combine into its scalar contraction with the metric gradient. -/
theorem cliff_potential_anticommutator (B w : Fin 3 → ℝ) (v : Spinor) :
    (∑ i, cliffL i (w i • spinCliffImag B v)) +
      spinCliffImag B (∑ i, w i • cliffL i v) =
        (-2*Complex.I*(∑ i, B i*w i : ℝ)) • v := by
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [Fin.sum_univ_three, spinCliffImag, imagCoeff_apply,cliff, smul_eq_mul,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring

end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
