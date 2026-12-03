import Submission.Obl.Root.HilbertBasisWeak
import Submission.Obl.Root.LipschitzGaussianPoincare

/-! Strong Gaussian L2 convergence of a uniformly Lipschitz family implies weak
L2 convergence of every coordinate derivative. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianWeakDerivativeLimit

open Submission.Obl.Entropy__gaussian_chaos_resolvent
open LipschitzGaussianIBP

variable {m : ℕ} {α : Type*}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

lemma norm_toLp_coordinate_derivative_le {f : E → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (r : Fin m) :
    ‖(memLp_coordinate_derivative hf r).toLp _‖ ≤ (K:ℝ) := by
  have hbound (x : E) : ‖fderiv ℝ f x (PiLp.single 2 r (1:ℝ))‖ ≤ (K:ℝ) := by
    have hh := (ContinuousLinearMap.le_opNorm (fderiv ℝ f x) (PiLp.single 2 r (1:ℝ))).trans
      (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lip' ℝ K.property (Eventually.of_forall fun y => hf.norm_sub_le y x))
        (norm_nonneg _))
    simpa only [PiLp.norm_single,norm_one,mul_one] using! hh
  have hi : (∫ x, (fderiv ℝ f x (PiLp.single 2 r (1:ℝ)))^2 ∂γ) ≤ (K:ℝ)^2 := by
    calc
      _ ≤ ∫ _ : E, (K:ℝ)^2 ∂γ := by
        apply integral_mono (memLp_coordinate_derivative hf r).integrable_sq (integrable_const _)
        intro x
        have hh := hbound x
        rw [Real.norm_eq_abs] at hh
        simpa only [sq_abs] using! (sq_le_sq₀ (abs_nonneg _) K.property).mpr hh
      _ = _ := by simp
  rw [← norm_toLp_sq (memLp_coordinate_derivative hf r)] at hi
  nlinarith [norm_nonneg ((memLp_coordinate_derivative hf r).toLp _),K.property]

/-- Coefficient integration by parts converts strong L2 convergence of functions
into weak L2 convergence of their bounded a.e. coordinate derivatives. -/
theorem weak_derivative_tendsto_of_Lp {l : Filter α} {f : α → E → ℝ} {g : E → ℝ}
    {K : NNReal} (hf : ∀ n, LipschitzWith K (f n)) (hg : LipschitzWith K g)
    (hf2 : ∀ n, MemLp (f n) 2 γ) (hg2 : MemLp g 2 γ)
    (hlim : Tendsto (fun n => (hf2 n).toLp (f n)) l (𝓝 (hg2.toLp g)))
    (r : Fin m) {z : E → ℝ} (hz : MemLp z 2 γ) :
    Tendsto (fun n => ∫ x, fderiv ℝ (f n) x (PiLp.single 2 r (1:ℝ))*z x ∂γ) l
      (𝓝 (∫ x, fderiv ℝ g x (PiLp.single 2 r (1:ℝ))*z x ∂γ)) := by
  let D : α → GaussianL2 m := fun n => (memLp_coordinate_derivative (hf n) r).toLp _
  let G : GaussianL2 m := (memLp_coordinate_derivative hg r).toLp _
  have hc (a : Fin m → ℕ) : Tendsto (fun n => gaussianCoeff (D n) a) l (𝓝 (gaussianCoeff G a)) := by
    have he (n) : gaussianCoeff (D n) a =
        Real.sqrt (a r+1 : ℝ)*gaussianCoeff ((hf2 n).toLp (f n)) (raiseIndex a r) := by
      simp only [D,gaussianCoeff_toLp]
      exact integral_coordinate_derivative_hermite (hf n) (hf2 n) r a
    have heG : gaussianCoeff G a =
        Real.sqrt (a r+1 : ℝ)*gaussianCoeff (hg2.toLp g) (raiseIndex a r) := by
      simp only [G,gaussianCoeff_toLp]
      exact integral_coordinate_derivative_hermite hg hg2 r a
    simp_rw [he,heG,gaussianCoeff,HilbertBasis.repr_apply_apply]
    exact (tendsto_const_nhds.inner hlim).const_mul _
  have hbase (a) : Tendsto (fun n => inner ℝ (D n) (gaussianHermiteBasis m a)) l
      (𝓝 (inner ℝ G (gaussianHermiteBasis m a))) := by
    simpa only [gaussianCoeff,HilbertBasis.repr_apply_apply,real_inner_comm] using hc a
  have hh := HilbertBasisWeak.tendsto_inner_of_coefficients (gaussianHermiteBasis m)
    K.property (fun n => norm_toLp_coordinate_derivative_le (hf n) r) hbase (hz.toLp z)
  simpa only [D,G,inner_toLp_real] using hh

/-- The weak derivative limit follows directly from vanishing mean square error. -/
theorem weak_derivative_tendsto {l : Filter α} {f : α → E → ℝ} {g : E → ℝ}
    {K : NNReal} (hf : ∀ n, LipschitzWith K (f n)) (hg : LipschitzWith K g)
    (hf2 : ∀ n, MemLp (f n) 2 γ) (hg2 : MemLp g 2 γ)
    (hlim : Tendsto (fun n => ∫ x, (f n x-g x)^2 ∂γ) l (𝓝 0))
    (r : Fin m) {z : E → ℝ} (hz : MemLp z 2 γ) :
    Tendsto (fun n => ∫ x, fderiv ℝ (f n) x (PiLp.single 2 r (1:ℝ))*z x ∂γ) l
      (𝓝 (∫ x, fderiv ℝ g x (PiLp.single 2 r (1:ℝ))*z x ∂γ)) := by
  apply weak_derivative_tendsto_of_Lp hf hg hf2 hg2 ?_ r hz
  rw [tendsto_iff_dist_tendsto_zero]
  have he (n) : dist ((hf2 n).toLp (f n)) (hg2.toLp g) =
      Real.sqrt (∫ x, (f n x-g x)^2 ∂γ) := by
    rw [dist_eq_norm,← MemLp.toLp_sub]
    have hh := norm_toLp_sq ((hf2 n).sub hg2)
    simp only [Pi.sub_apply] at hh
    rw [← hh,Real.sqrt_sq_eq_abs,abs_norm]
  simp_rw [he]
  simpa only [Real.sqrt_zero] using hlim.sqrt

end Submission.Obl.Root.GaussianWeakDerivativeLimit
