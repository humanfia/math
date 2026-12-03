import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Submission.Obl.Forrelation__gaussian_poincare

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable abbrev gamma (I : Type) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi (fun _ : I => gaussianReal 0 1)

theorem dual_expansion (L : (I → ℝ) →L[ℝ] ℝ) (x : I → ℝ) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  calc
    L x = L (∑ i, Pi.single i (x i)) :=
      congrArg L (LinearMap.sum_single_apply (fun _ : I => ℝ) x).symm
    _ = ∑ i, L (Pi.single i 1) * x i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
        ext j
        by_cases h : j = i <;> simp [h]
      rw [this, map_smul]
      simp [mul_comm]

theorem dual_memLp (L : (I → ℝ) →L[ℝ] ℝ) : MemLp L 2 (gamma I) := by
  have he (i : I) : MemLp (fun x : I → ℝ => L (Pi.single i 1) * x i) 2 (gamma I) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i)).const_mul _
  have hs := memLp_finsetSum (Finset.univ : Finset I) (fun i _ => he i)
  convert hs using 1
  funext x
  exact dual_expansion L x

theorem dual_mean (L : (I → ℝ) →L[ℝ] ℝ) : ∫ x, L x ∂gamma I = 0 := by
  have he : (fun x => L x) = (fun x : I → ℝ => ∑ i, L (Pi.single i 1) * x i) := by
    funext x
    exact dual_expansion L x
  rw [he, integral_finsetSum]
  · simp [integral_const_mul, integral_eval]
  · intro i _
    exact ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i)).integrable (by norm_num) |>.const_mul _

theorem dual_second_moment (L : (I → ℝ) →L[ℝ] ℝ) :
    ∫ x, (L x) ^ 2 ∂gamma I = ∑ i, (L (Pi.single i 1)) ^ 2 := by
  have hv : Var[L; gamma I] = ∑ i, (L (Pi.single i 1)) ^ 2 := by
    have he : (L : (I → ℝ) → ℝ) = ∑ i, (fun x : I → ℝ => L (Pi.single i 1) * x i) := by
      funext x
      simpa only [Finset.sum_apply] using dual_expansion L x
    conv_lhs => rw [he]
    rw [variance_sum_pi]
    · change (∑ i, Var[(fun x : ℝ => L (Pi.single i 1) * id x); gaussianReal 0 1]) = _
      apply Finset.sum_congr rfl
      intro i _
      simpa only [variance_id_gaussianReal, NNReal.coe_one, mul_one] using
        variance_const_mul (L (Pi.single i 1)) id (gaussianReal 0 1)
    · intro i
      exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).const_mul _
  rw [variance_eq_integral (by fun_prop), dual_mean] at hv
  simpa using hv

theorem charFunDual_real (L : ℝ →L[ℝ] ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (-((L 1 : ℝ) : ℂ) ^ 2 / 2) := by
  have hL (x : ℝ) : L x = x * L 1 := by simpa using L.map_smul x (1 : ℝ)
  calc
    _ = charFun (gaussianReal 0 1) (L 1) := by
      rw [charFunDual_apply, charFun_apply_real]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by dsimp only; rw [hL x]; push_cast; congr 2; ring
    _ = _ := by simp only [charFun_gaussianReal]; congr 1; simp; ring

theorem charFunDual_gamma (L : (I → ℝ) →L[ℝ] ℝ) :
    charFunDual (gamma I) L =
      Complex.exp (-(∑ i, ((L (Pi.single i 1) : ℝ) : ℂ) ^ 2) / 2) := by
  rw [gamma, charFunDual_pi]
  simp_rw [charFunDual_real, ← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  rfl

end Submission.Obl.Forrelation__gaussian_poincare
