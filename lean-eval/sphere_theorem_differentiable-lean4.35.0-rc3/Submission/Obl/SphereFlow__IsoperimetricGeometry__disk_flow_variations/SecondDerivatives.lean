import Mathlib

open Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

theorem hasDerivAt_deriv_mul
    {f g : ℝ → ℝ} {x f₁ f₂ g₁ g₂ : ℝ}
    (hfn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hgn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hf : HasDerivAt f f₁ x) (hg : HasDerivAt g g₁ x)
    (hf₂ : HasDerivAt (deriv f) f₂ x) (hg₂ : HasDerivAt (deriv g) g₂ x) :
    HasDerivAt (deriv (fun y => f y * g y))
      (f₂ * g x + 2 * f₁ * g₁ + f x * g₂) x := by
  have he : deriv (fun y => f y * g y) =ᶠ[𝓝 x]
      (fun y => deriv f y * g y + f y * deriv g y) := by
    filter_upwards [hfn, hgn] with y hfy hgy
    exact (hfy.hasDerivAt.mul hgy.hasDerivAt).deriv
  have hd := (hf₂.mul hg).add (hf.mul hg₂)
  have hd' := hd.congr_of_eventuallyEq he
  rw [hf.deriv, hg.deriv] at hd'
  convert hd' using 1 <;> ring

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
