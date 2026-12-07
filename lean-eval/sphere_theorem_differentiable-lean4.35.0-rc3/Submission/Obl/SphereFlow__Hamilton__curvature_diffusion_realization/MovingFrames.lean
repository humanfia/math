import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.TensorEvolution
import Submission.Obl.SphereFlow__PIC2__curvature_compact.Algebra

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

open Finset
open Submission.Obl.SphereFlow__PIC2__curvature_compact (action contract)

variable {n : ℕ}

/-- Differentiating the tensor under a moving frame whose velocity is Ricci
adds the four Ricci actions. The coordinate frame is normalized at the time of
calculation, so its matrix there is the identity. -/
theorem hasDerivAt_action_at_identity
    (R : ℝ → CurvatureArray (Fin n)) (V : CurvatureArray (Fin n))
    (B : ℝ → Fin n → Fin n → ℝ) (t : ℝ)
    (hR : ∀ i j k l, HasDerivAt (fun s => R s i j k l) (V i j k l) t)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (ricciArray (R t) i j) t)
    (hBt : ∀ i j, B t i j = if i = j then 1 else 0) :
    HasDerivAt (fun s => action (R s) (B s)) (V + ricciAction (R t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  apply hasDerivAt_pi.mpr
  intro k
  apply hasDerivAt_pi.mpr
  intro l
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun c _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun d _ =>
          ((((hR a b c d).mul (hB i a)).mul (hB j b)).mul (hB k c)).mul (hB l d)
  change HasDerivAt (fun s => ∑ a, ∑ b, ∑ c, ∑ d,
    R s a b c d * B s i a * B s j b * B s k c * B s l d) _ t
  convert hd using 1
  simp [hBt, ricciAction, mul_add, Finset.sum_add_distrib, mul_comm, mul_left_comm,
    add_assoc]

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
