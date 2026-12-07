-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/Residual.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/Residual.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.DiracColumn
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.Gaussian

/-! # Local error terms for the radial Dirac heat column -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedWeitzenbock NavierStokesR3.Comparison
open scoped ContDiff RealInnerProductSpace

noncomputable section

/-- The frame derivative, variable magnetic jet, scalar magnetic drift,
background first-order term, and square of the zeroth-order matrix are the
errors after removing the frozen second-order and curvature terms. -/
theorem dirac_square_remainder
    (H J F : Fin 3 → Fin 3 → ℝ) (w b : Fin 3 → ℝ)
    (Y Z : SpinEnd) (dY : Fin 3 → SpinEnd) (g : ℝ) (v : Spinor)
    (hs : ∀ i j, H i j = H j i) (ha : ∀ i j, F i j = -F j i)
    (hy : Y = Z + spinCliffImag b) :
    (∑ i, cliffL i ((∑ j, (J i j + H i j) • cliffL j v) +
      (g • dY i v + w i • Y v))) + Y ((∑ j, w j • cliffL j v) + g • Y v) =
      (-(∑ i, H i i)) • v - g • spinCliffImag (fun i ↦ F (i+1) (i+2)) v +
      (∑ i, cliffL i (∑ j, J i j • cliffL j v)) +
      g • (∑ i, cliffL i ((dY i - spinCliffImag (fun j ↦ F i j / 2)) v)) +
      ((∑ i, cliffL i (w i • Z v)) + Z (∑ i, w i • cliffL i v)) +
      (-2*Complex.I*(∑ i, b i*w i : ℝ)) • v + g • Y (Y v) := by
  let B := spinCliffImag b
  let K i := spinCliffImag (fun j ↦ F i j / 2)
  let u := ∑ j, w j • cliffL j v
  have hy' (s : Spinor) : Y s = Z s + B s := by rw [hy]; rfl
  have hw : (∑ i, cliffL i (w i • Y v)) + Y u =
      (∑ i, cliffL i (w i • Z v)) + Z u + (-2*Complex.I*(∑ i, b i*w i : ℝ)) • v := by
    rw [← cliff_potential_anticommutator b w v]
    change _ = _ + ((∑ i, cliffL i (w i • B v)) + B u)
    simp only [hy',smul_add,map_add,Finset.sum_add_distrib]
    abel
  have hk : (∑ i, cliffL i (dY i v)) =
      -(spinCliffImag (fun i ↦ F (i+1) (i+2)) v) +
        (∑ i, cliffL i ((dY i-K i) v)) := by
    rw [← cliff_curvature_contraction F ha v]
    change _ = (∑ i, cliffL i (K i v)) + _
    simp only [sub_apply,map_sub,Finset.sum_sub_distrib]
    abel
  have h := cliff_symmetric_contraction H hs v
  change _ + Y (u + g • Y v) = _
  simp only [add_smul, Finset.sum_add_distrib, map_add, ContinuousLinearMap.map_smul_of_tower,
    ← Finset.smul_sum] at *
  rw [h,hk]
  change _ = _ - _ + _ + g • (∑ i, cliffL i ((dY i-K i) v)) + _ + _ + _
  simp only [smul_add, smul_neg]
  rw [show Y u = _ from eq_sub_of_add_eq' hw]
  dsimp only [u]
  abel

/-- Perturbing the three normalized frame vectors in a bilinear contraction. -/
theorem frame_bilinear_defect (e : OrthonormalBasis (Fin 3) ℝ HeatSpace)
    (X : Fin 3 → HeatSpace) (A : HeatSpace →L[ℝ] HeatSpace →L[ℝ] ℝ)
    {m δ C : ℝ} (_hm : 0 ≤ m) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hX : ∀ i, ‖X i‖ ≤ m) (hdev : ∀ i, ‖X i - e i‖ ≤ δ)
    (hA : ∀ u v, |A u v| ≤ C*‖u‖*‖v‖) :
    |(∑ i, A (X i) (X i)) - ∑ i, A (e i) (e i)| ≤ 3*C*δ*(m+1) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |A (X i) (X i) - A (e i) (e i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, (C*δ*m + C*δ) := by
      apply Finset.sum_le_sum
      intro i _
      have hd : A (X i) (X i) - A (e i) (e i) =
          A (X i-e i) (X i) + A (e i) (X i-e i) := by simp [map_sub]
      rw [hd]
      apply (abs_add_le ..).trans (add_le_add ?_ ?_)
      · exact (hA ..).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hdev i) hC) (hX i) (norm_nonneg _)
          (mul_nonneg hC hδ))
      · simpa [e.norm_eq_one] using (hA (e i) (X i-e i)).trans
          (mul_le_mul_of_nonneg_left (hdev i) (mul_nonneg hC (norm_nonneg _)))
    _ = _ := by simp; ring

/-- The radial gauge identity annihilates the frozen metric gradient.
Only the variation of the frame contributes to the magnetic drift. -/
theorem gaussian_radial_drift {t : ℝ} (ht : 0 < t) (x : HeatSpace)
    (e : OrthonormalBasis (Fin 3) ℝ HeatSpace) (X : Fin 3 → HeatSpace)
    (b : HeatSpace →L[ℝ] ℝ) (hb : b x = 0)
    {m δ : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hX : ∀ i, ‖X i‖ ≤ m) (hdev : ∀ i, ‖X i-e i‖ ≤ δ) :
    |∑ i, b (X i) * fderiv ℝ (heatKernel t) x (X i)| ≤
        3*(‖b‖*‖x‖)*δ*(m+1)*(heatKernel t x/(2*t)) := by
  let A := b.smulRight (innerSL ℝ x)
  have hA (u v : HeatSpace) : A u v = b u * ⟪x,v⟫ := rfl
  have bound (u v : HeatSpace) : |A u v| ≤ (‖b‖*‖x‖)*‖u‖*‖v‖ := by
    rw [hA,abs_mul]
    calc
      _ ≤ (‖b‖*‖u‖)*(‖x‖*‖v‖) :=
        mul_le_mul (b.le_opNorm u) (abs_real_inner_le_norm ..) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hz : ∑ i, A (e i) (e i) = 0 := by
    have hr := congrArg b (e.sum_repr x)
    simp only [map_sum,map_smul,e.repr_apply_apply,smul_eq_mul,hb] at hr
    simpa only [hA, real_inner_comm x, mul_comm (b _)] using hr
  have hd := frame_bilinear_defect e X A hm hδ (by positivity) hX hdev bound
  rw [hz,sub_zero] at hd
  have heq (i) : b (X i) * fderiv ℝ (heatKernel t) x (X i) =
      A (X i) (X i) * (-(heatKernel t x/(2*t))) := by
    rw [(hasFDerivAt_heatKernel ht x).fderiv,hA]
    change b (X i) * (-(heatKernel t x/(2*t)) * ⟪x,X i⟫) = _
    ring
  simp_rw [heq, ← Finset.sum_mul, abs_mul, abs_neg]
  have hg : 0 ≤ heatKernel t x / (2*t) := div_nonneg (heatKernel_nonneg ht.le _) (by positivity)
  rw [abs_of_nonneg hg]
  exact mul_le_mul_of_nonneg_right hd hg

/-- Principal-symbol error for the scalar Gaussian in a variable frame.
It vanishes at the center where the frame is orthonormal. -/
theorem gaussian_frame_defect {t : ℝ} (ht : 0 < t) (x : HeatSpace)
    (e : OrthonormalBasis (Fin 3) ℝ HeatSpace) (X : Fin 3 → HeatSpace)
    {m δ : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hX : ∀ i, ‖X i‖ ≤ m) (hdev : ∀ i, ‖X i-e i‖ ≤ δ) :
    |(∑ i, fderiv ℝ (fderiv ℝ (heatKernel t)) x (X i) (X i)) -
      deriv (fun s ↦ heatKernel s x) t| ≤
      3*((‖x‖^2/(4*t^2)+1/(2*t))*heatKernel t x)*δ*(m+1) := by
  have hg := heatKernel_nonneg ht.le x
  rw [gaussian_heat_equation ht x e]
  apply frame_bilinear_defect e X _ hm hδ (by positivity) hX hdev
  intro u v
  rw [gaussian_hessian ht,abs_mul,abs_of_nonneg hg]
  have h₁ : |⟪x,u⟫ * ⟪x,v⟫ / (4*t^2)| ≤ (‖x‖*‖u‖)*(‖x‖*‖v‖)/(4*t^2) := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 4*t^2)]
    gcongr <;> apply abs_real_inner_le_norm
  have h₂ : |⟪u,v⟫/(2*t)| ≤ (‖u‖*‖v‖)/(2*t) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*t)]
    gcongr; apply abs_real_inner_le_norm
  calc
    _ ≤ (((‖x‖*‖u‖)*(‖x‖*‖v‖)/(4*t^2)) + (‖u‖*‖v‖)/(2*t))*heatKernel t x :=
      mul_le_mul_of_nonneg_right ((abs_sub ..).trans (add_le_add h₁ h₂)) hg
    _ = _ := by ring


end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
