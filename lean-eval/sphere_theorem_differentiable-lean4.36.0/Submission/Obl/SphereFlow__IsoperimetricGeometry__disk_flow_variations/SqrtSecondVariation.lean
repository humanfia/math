import Mathlib

open Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

/-- Differentiate the first derivative of a positive square-root density. -/
theorem hasDerivAt_deriv_sqrt
    {f f₁ : ℝ → ℝ} {f₂ x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (f₁ y) y)
    (hf₁ : HasDerivAt f₁ f₂ x) (hpos : 0 < f x) :
    HasDerivAt (deriv (fun y => Real.sqrt (f y)))
      (f₂ / (2 * Real.sqrt (f x)) - f₁ x ^ 2 / (4 * Real.sqrt (f x) ^ 3)) x := by
  have hfx := hf.self_of_nhds
  have hroot := hfx.sqrt hpos.ne'
  have hnear : ∀ᶠ y in 𝓝 x, 0 < f y := hfx.continuousAt.eventually (Ioi_mem_nhds hpos)
  have he : deriv (fun y => Real.sqrt (f y)) =ᶠ[𝓝 x]
      (fun y => f₁ y / (2 * Real.sqrt (f y))) := by
    filter_upwards [hf, hnear] with y hy hpy
    exact (hy.sqrt hpy.ne').deriv
  have hs : Real.sqrt (f x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hd := hf₁.div (hroot.const_mul 2) (mul_ne_zero (by norm_num) hs)
  apply hd.congr_of_eventuallyEq he |>.congr_deriv
  field_simp
  <;> ring

/-- Cancellation of the tangential normal derivative in the second length
variation on a surface. -/
theorem second_length_cancellation {e a b c K : ℝ} (he : 0 < e)
    (hc : c = K * e) (hab : b * e = a ^ 2) :
    (2 * (b - c)) / (2 * Real.sqrt e) - (2 * a) ^ 2 / (4 * Real.sqrt e ^ 3) =
      -K * Real.sqrt e := by
  have hs : Real.sqrt e ≠ 0 := (Real.sqrt_pos.2 he).ne'
  have hsq := Real.sq_sqrt he.le
  rw [hc]
  have h4 : Real.sqrt e ^ 4 = e ^ 2 := by
    calc
      _ = (Real.sqrt e ^ 2) ^ 2 := by ring
      _ = e ^ 2 := by rw [hsq]
  field_simp
  rw [hsq, h4, ← hab]
  ring

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
