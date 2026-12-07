import Submission.Obl.Root.WeakJacobianEquation
import Submission.Obl.Root.SecondLogdet

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

/-- The weak Jacobian equation follows from the once differentiated law and
weak derivatives of the transported target score. -/
theorem weak_jacobian_equation_of_score
    {J M S : E → Mat} {H R : Fin m → E → Mat} {score : E → E}
    (hJ : ∀ i j, MemLp (fun x => J x i j) ⊤ γ)
    (hH : ∀ r i j, MemLp (fun x => H r x i j) 2 γ)
    (hM : ∀ i j, MemLp (fun x => M x i j) ⊤ γ)
    (hR : ∀ r i j, MemLp (fun x => R r x i j) 2 γ)
    (hwJ : ∀ i j, HasWeakGradient (fun x => J x i j) (fun r x => H r x i j))
    (hwM : ∀ i j, HasWeakGradient (fun x => M x i j) (fun r x => R r x i j))
    (hsym : ∀ᵐ x ∂γ, (∀ r i j, H r x i j=H r x j i) ∧ (∀ r i j, H r x i j=H i x r j))
    (hJM : ∀ᵐ x ∂γ, J x*M x=1)
    (hRinv : ∀ᵐ x ∂γ, ∀ r, R r x=-(M x*H r x*M x))
    (hfirst : ∀ᵐ x ∂γ, ∀ b, (M x*H b x).trace=∑ u, score x u*J x u b-x b)
    (hscore : ∀ k, MemLp (fun x => score x k) 2 γ)
    (hS : ∀ k r, MemLp (fun x => S x k r) 2 γ)
    (hwscore : ∀ k, HasWeakGradient (fun x => score x k) (fun r x => S x k r))
    (i j : Fin m) {z : E → ℝ} (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) :
    (∫ x, ((∑ k, J x k i*S x k j)-(if i=j then 1 else 0)+
      (M x*H i x*M x*H j x).trace)*z x ∂γ) =
      -(∑ s, ∑ r, ∫ x, fderiv ℝ z x (e s)*M x s r*H r x i j ∂γ) := by
  classical
  let W : E → Mat := fun x i j => (∑ k, J x k i*S x k j)-(if i=j then 1 else 0)
  have he (i j : Fin m) : (fun x => (∑ k, (H j x k i*score x k+J x k i*S x k j))-
      (if i=j then 1 else 0)) =ᵐ[γ] (fun x => W x i j+∑ r, score x r*H r x i j) := by
    filter_upwards [hsym] with x hx
    have hs : (∑ k, H j x k i*score x k)=∑ k, score x k*H k x i j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hx.2 j k i,hx.1 k j i,mul_comm]
    simp only [Finset.sum_add_distrib,hs,W]
    ring
  have hsecond (i : Fin m) : HasWeakGradient (fun x => (M x*H i x).trace)
      (fun j x => W x i j+∑ r, score x r*H r x i j) := by
    have hh := second_logdet_identity hJ hH hwJ hscore (fun r k => hS k r) hwscore i
      (hfirst.mono fun _ hx => hx i)
    exact hasWeakGradient_congr_ae hh Filter.EventuallyEq.rfl (he i)
  have hP (i j : Fin m) : Integrable (fun x => W x i j+∑ r, score x r*H r x i j) γ := by
    have hp : Integrable (fun x => (∑ k, (H j x k i*score x k+J x k i*S x k j))-
        (if i=j then 1 else 0)) γ := by
      have hterm (k : Fin m) : Integrable (fun x => H j x k i*score x k+J x k i*S x k j) γ := by
        have ht : MemLp (fun x => J x k i*S x k j) 2 γ := (hJ k i).mul (hS k j)
        exact ((hH j k i).integrable_mul (hscore k)).add (ht.integrable (by norm_num))
      exact (integrable_finsetSum _ (fun k _ => hterm k)).sub (integrable_const _)
    exact hp.congr (he i j)
  exact weak_jacobian_equation hH hM hR hwJ hwM hsym hJM hRinv hfirst hsecond hP i j hz hzc

end Submission.Obl.Root.GaussianH1Duality
