import Submission.Obl.Root.GaussianL2MapLimit
import Submission.Obl.Root.LipschitzGaussianCovariance

/-! Weak Gaussian convergence of a.e. Jacobian representatives, tested against
arbitrary square-integrable matrix fields. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianWeakJacobianLimit

variable {m : ℕ} {α : Type*}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

lemma ae_scalar_jacobian {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    {J : E → Mat}
    (hJF : ∀ᵐ x ∂γ, ∀ i j, J x i j=(fderiv ℝ F x (PiLp.single 2 j (1:ℝ))) i)
    (i j : Fin m) :
    ∀ᵐ x ∂γ, fderiv ℝ (fun y => F y i) x (PiLp.single 2 j (1:ℝ))=J x i j := by
  filter_upwards [LipschitzGaussianCovariance.ae_scalar_derivative hF
    (EuclideanSpace.proj i) j,hJF] with x hx hJx
  exact hx.trans (hJx i j).symm

lemma memLp_jacobian_entry {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    {J : E → Mat}
    (hJF : ∀ᵐ x ∂γ, ∀ i j, J x i j=(fderiv ℝ F x (PiLp.single 2 j (1:ℝ))) i)
    (i j : Fin m) : MemLp (fun x => J x i j) 2 γ := by
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (memLp_congr_ae (ae_scalar_jacobian hF hJF i j)).1
    (LipschitzGaussianIBP.memLp_coordinate_derivative (L.lipschitz.comp hF) j)

/-- Common Lipschitz bounds and pointwise convergence suffice for weak Jacobian
convergence against any Gaussian L2 scalar test. -/
theorem entry_tendsto {l : Filter α} [l.IsCountablyGenerated]
    {F : α → E → E} {G : E → E} {K : NNReal}
    (hF : ∀ n, LipschitzWith K (F n)) (hG : LipschitzWith K G)
    (hlim : ∀ x, Tendsto (fun n => F n x) l (𝓝 (G x)))
    {J : α → E → Mat} {A : E → Mat}
    (hJF : ∀ n, ∀ᵐ x ∂γ, ∀ i j, J n x i j=(fderiv ℝ (F n) x (PiLp.single 2 j (1:ℝ))) i)
    (hAG : ∀ᵐ x ∂γ, ∀ i j, A x i j=(fderiv ℝ G x (PiLp.single 2 j (1:ℝ))) i)
    (i j : Fin m) {z : E → ℝ} (hz : MemLp z 2 γ) :
    Tendsto (fun n => ∫ x, J n x i j*z x ∂γ) l (𝓝 (∫ x, A x i j*z x ∂γ)) := by
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have hn (n) := L.lipschitz.comp (hF n)
  have hg := L.lipschitz.comp hG
  have hc (x) : Tendsto (fun n => L (F n x)) l (𝓝 (L (G x))) :=
    L.continuous.continuousAt.tendsto.comp (hlim x)
  have he := GaussianL2MapLimit.integral_sq_tendsto hn hg hc
  simp only [Real.norm_eq_abs,sq_abs] at he
  have hh := GaussianWeakDerivativeLimit.weak_derivative_tendsto hn hg
    (fun n => GaussianL2MapLimit.memLp_of_lipschitz (hn n))
    (GaussianL2MapLimit.memLp_of_lipschitz hg) he j hz
  have hei (n) : (∫ x, fderiv ℝ (fun y => L (F n y)) x (PiLp.single 2 j (1:ℝ))*z x ∂γ)=
      ∫ x, J n x i j*z x ∂γ := by
    apply integral_congr_ae
    filter_upwards [ae_scalar_jacobian (hF n) (hJF n) i j] with x hx
    exact congrArg (fun a => a*z x) hx
  have heg : (∫ x, fderiv ℝ (fun y => L (G y)) x (PiLp.single 2 j (1:ℝ))*z x ∂γ)=
      ∫ x, A x i j*z x ∂γ := by
    apply integral_congr_ae
    filter_upwards [ae_scalar_jacobian hG hAG i j] with x hx
    exact congrArg (fun a => a*z x) hx
  simpa only [Function.comp_def,hei,heg] using hh

/-- Matrix weak convergence with the noncommuting trace pairing. -/
theorem trace_tendsto {l : Filter α} [l.IsCountablyGenerated]
    {F : α → E → E} {G : E → E} {K : NNReal}
    (hF : ∀ n, LipschitzWith K (F n)) (hG : LipschitzWith K G)
    (hlim : ∀ x, Tendsto (fun n => F n x) l (𝓝 (G x)))
    {J : α → E → Mat} {A : E → Mat}
    (hJF : ∀ n, ∀ᵐ x ∂γ, ∀ i j, J n x i j=(fderiv ℝ (F n) x (PiLp.single 2 j (1:ℝ))) i)
    (hAG : ∀ᵐ x ∂γ, ∀ i j, A x i j=(fderiv ℝ G x (PiLp.single 2 j (1:ℝ))) i)
    {Ψ : E → Mat} (hΨ : ∀ i j, MemLp (fun x => Ψ x i j) 2 γ) :
    Tendsto (fun n => ∫ x, (Ψ x*J n x).trace ∂γ) l
      (𝓝 (∫ x, (Ψ x*A x).trace ∂γ)) := by
  have hi {H : E → E} (hH : LipschitzWith K H) {B : E → Mat}
      (hBH : ∀ᵐ x ∂γ, ∀ i j, B x i j=(fderiv ℝ H x (PiLp.single 2 j (1:ℝ))) i) :
      (∫ x, (Ψ x*B x).trace ∂γ)=∑ i, ∑ j, ∫ x, B x j i*Ψ x i j ∂γ := by
    have hh (i j) : Integrable (fun x => B x j i*Ψ x i j) γ :=
      (memLp_jacobian_entry hH hBH j i).integrable_mul (hΨ i j)
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mul_comm (Ψ _ _ _)]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hh i j))]
    exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hh i j))
  simp_rw [hi (hF _) (hJF _),hi hG hAG]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    entry_tendsto hF hG hlim hJF hAG j i (hΨ i j)

end Submission.Obl.Root.GaussianWeakJacobianLimit
