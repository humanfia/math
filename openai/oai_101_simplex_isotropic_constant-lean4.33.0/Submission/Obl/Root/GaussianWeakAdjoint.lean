import Submission.Obl.Root.GaussianWeakGradient
import Submission.Lib.EntropyRemainder.WeakMatrix
import Submission.Obl.Entropy__gaussian_weak_remainder_witnesses.MatrixLp

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

open Submission.Lib.EntropyRemainder
open Submission.Obl.Entropy__gaussian_weak_remainder_witnesses (MatrixLp)

variable {m : ℕ}
local notation "γ" => stdGaussian (E m)

/-- A bounded weak H1 function has the usual coordinate Gaussian adjoint. -/
theorem adjoint_test {f : E m → ℝ} {D : Fin m → E m → ℝ}
    (hf : MemLp f ⊤ γ) (hD : ∀ r, MemLp (D r) 2 γ) (hw : HasWeakGradient f D)
    (r : Fin m) {z : E m → ℝ} (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) :
    (∫ x, (x r * f x - D r x) * z x ∂γ) =
      ∫ x, f x * fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) ∂γ := by
  have hzL := hz.continuous.memLp_of_hasCompactSupport hzc (p := 2) (μ := γ)
  have hzD := ((hz.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hzc.fderiv_apply ℝ (PiLp.single 2 r (1 : ℝ))) (p := 2) (μ := γ)
  have hxf := coordinate_mul_memLp hf r
  have he := hw r z hz hzc
  have hrewrite : (fun x => f x * (x r * z x - fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)))) =
      fun x => (x r * f x) * z x - f x * fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) := by
    funext x
    ring
  rw [hrewrite] at he
  erw [integral_sub (hxf.integrable_mul hzL)
    ((hf.mono_exponent (show (2 : ENNReal) ≤ ⊤ from le_top)).integrable_mul hzD)] at he
  simp only [sub_mul]
  erw [integral_sub (hxf.integrable_mul hzL) ((hD r).integrable_mul hzL)]
  simp only [Pi.mul_apply] at he ⊢
  linarith

/-- Constant matrix weights preserve the weak adjoint formula. -/
theorem adjoint_const_matrix (X : Fin m → Mat m) {b : E m → Mat m}
    {Db : Fin m → E m → Mat m}
    (hb : MatrixLp γ ⊤ b) (hDb : ∀ r, SquareIntegrable (Db r))
    (hw : ∀ i j, HasWeakGradient (fun x => b x i j) (fun r x => Db r x i j)) :
    SquareIntegrable (fun x => ∑ r, (x r • (X r * b x) - X r * Db r x)) ∧
      WeakDivergence (fun x => ∑ r, (x r • (X r * b x) - X r * Db r x))
        (fun r x => X r * b x) := by
  have hprod (r i j) : MemLp (fun x => x r * (X r * b x) i j) 2 γ :=
    coordinate_mul_memLp (hb.const_mul (X r) i j) r
  have hsource (r) : MatrixLp γ 2 (fun x => x r • (X r * b x) - X r * Db r x) :=
    (show MatrixLp γ 2 (fun x => x r • (X r * b x)) from hprod r).sub
      ((show MatrixLp γ 2 (Db r) from hDb r).const_mul (X r))
  refine ⟨MatrixLp.sum hsource, ?_⟩
  intro i j z hz hzc
  have hzL := hz.continuous.memLp_of_hasCompactSupport hzc (p := 2) (μ := γ)
  have hzD (r : Fin m) := ((hz.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hzc.fderiv_apply ℝ (PiLp.single 2 r (1 : ℝ))) (p := 2) (μ := γ)
  change (∫ x, (∑ r, (x r • (X r * b x) - X r * Db r x)) i j * z x ∂γ) = _
  simp only [Matrix.sum_apply, Finset.sum_mul]
  erw [integral_finsetSum _ (fun r _ => (hsource r i j).integrable_mul hzL)]
  apply Finset.sum_congr rfl
  intro r _
  have he (x : E m) : (x r • (X r * b x) - X r * Db r x) i j =
      ∑ k, X r i k * (x r * b x k j - Db r x k j) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [expectation, Pi.mul_apply, he, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  have hsrc (k) : Integrable (fun x => X r i k * ((x r * b x k j - Db r x k j) * z x)) γ :=
    (((coordinate_mul_memLp (hb k j) r).sub (hDb r k j)).integrable_mul hzL).const_mul _
  have htgt (k) : Integrable (fun x => X r i k * (b x k j *
      fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)))) γ :=
    (((hb k j).mono_exponent (show (2 : ENNReal) ≤ ⊤ from le_top)).integrable_mul (hzD r)).const_mul _
  erw [integral_finsetSum _ (fun k _ => hsrc k), integral_finsetSum _ (fun k _ => htgt k)]
  simp only [integral_const_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [adjoint_test (hb k j) (fun s => hDb s k j) (hw k j) r hz hzc]

end Submission.Obl.Root.GaussianH1Duality
