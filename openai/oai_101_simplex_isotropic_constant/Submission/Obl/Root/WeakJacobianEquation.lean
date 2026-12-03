import Submission.Obl.Root.WeakCurlDivergence
import Submission.Obl.Root.WeakJacobianAlgebra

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

/-- Weak third derivatives, the inverse chain rule and the twice differentiated
logarithmic law imply the Jacobian equation in divergence form. -/
theorem weak_jacobian_equation
    {J M W : E → Mat} {H R : Fin m → E → Mat} {score : E → E}
    (hH : ∀ r i j, MemLp (fun x => H r x i j) 2 γ)
    (hM : ∀ i j, MemLp (fun x => M x i j) ⊤ γ)
    (hR : ∀ r i j, MemLp (fun x => R r x i j) 2 γ)
    (hwJ : ∀ i j, HasWeakGradient (fun x => J x i j) (fun r x => H r x i j))
    (hwM : ∀ i j, HasWeakGradient (fun x => M x i j) (fun r x => R r x i j))
    (hsym : ∀ᵐ x ∂γ, (∀ r i j, H r x i j=H r x j i) ∧ (∀ r i j, H r x i j=H i x r j))
    (hJM : ∀ᵐ x ∂γ, J x*M x=1)
    (hRinv : ∀ᵐ x ∂γ, ∀ r, R r x=-(M x*H r x*M x))
    (hfirst : ∀ᵐ x ∂γ, ∀ b, (M x*H b x).trace=∑ u, score x u*J x u b-x b)
    (hsecond : ∀ i, HasWeakGradient (fun x => (M x*H i x).trace)
      (fun j x => W x i j+∑ r, score x r*H r x i j))
    (hP : ∀ i j, Integrable (fun x => W x i j+∑ r, score x r*H r x i j) γ)
    (i j : Fin m) {z : E → ℝ} (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) :
    (∫ x, (W x i j+(M x*H i x*M x*H j x).trace)*z x ∂γ) =
      -(∑ s, ∑ r, ∫ x, fderiv ℝ z x (e s)*M x s r*H r x i j ∂γ) := by
  have hlast : ∀ᵐ x ∂γ, ∀ r a b, H r x a b=H b x a r := by
    filter_upwards [hsym] with x hx
    intro r a b
    exact (hx.1 r a b).trans ((hx.2 r b a).trans (hx.1 b r a))
  apply divergence_of_weighted_curl
    (A := fun r x => H r x i j) (B := fun s r x => H i x s r)
    (M := fun s r x => M x s r) (R := fun t s r x => R t x s r)
    (fun r => hH r i j) (fun s r => hH i s r) hM hR hwM j
    (W := fun x => W x i j+(M x*H i x*M x*H j x).trace)
    (p := fun x => (M x*H i x).trace)
    (P := fun x => W x i j+∑ r, score x r*H r x i j) (hP := hP i j)
    (hz := hz) (hzc := hzc)
  · intro r s χ hχ hχc
    have hh := weak_gradient_curl (hwJ i r) j s hχ hχc
    calc
      (∫ x, H r x i j*adjointTest s χ x ∂γ) =
          ∫ x, H j x i r*adjointTest s χ x ∂γ := by
        apply integral_congr_ae
        filter_upwards [hlast] with x hx
        rw [hx j i r]
      _ = ∫ x, H s x i r*adjointTest j χ x ∂γ := hh
      _ = ∫ x, H i x s r*adjointTest j χ x ∂γ := by
        apply integral_congr_ae
        filter_upwards [hsym] with x hx
        rw [hx.2 s i r]
  · filter_upwards [hsym] with x hx
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro r _
    rw [hx.1 i r s]
  · exact fun χ hχ hχc => hsecond i j χ hχ hχc
  · filter_upwards [hsym,hlast,hJM,hRinv,hfirst] with x hxs hxl hxJM hxR hxfirst
    exact weak_jacobian_source_algebra (M x) (W x) (fun r => H r x) (fun r => R r x)
      x.ofLp (score x).ofLp hxs.1 hxR
      (weak_inverse_drift (J x) (M x) (fun r => H r x) (fun r => R r x)
        x.ofLp (score x).ofLp hxJM hxl hxR hxfirst) i j

end Submission.Obl.Root.GaussianH1Duality
