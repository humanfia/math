import Mathlib

/-!
# The contact relation fixes the derivative of the potential along the tangent

For a Lipschitz potential, a differentiable curve may be replaced by its tangent line when
differentiating the restriction; the potential need not be differentiable at the contact point.

Adapted from the o104 branch `x0377`,
`Submission/Obl/br3_obstacle_plane_certificate_exclusion/ContactDerivative.lean` (session x0377's
own code, checked against Mathlib only), renamed into this obligation's namespace.
-/

namespace Submission.Obl.br3_weak_contact_tangential_trace_identity

open Filter Set Asymptotics
open scoped NNReal Topology

/-- For a Lipschitz function, a differentiable curve may be replaced by its tangent
when computing a derivative of the restriction. -/
theorem hasLineDerivAt_of_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : ℝ → E} {K : ℝ≥0} {v : E} {u k : ℝ}
    (hf : LipschitzWith K f) (hg : HasDerivAt g v u)
    (hfg : HasDerivAt (fun t => f (g t)) k u) :
    HasLineDerivAt ℝ f k (g u) v := by
  have herror : (fun t => f (g u + (t - u) • v) - f (g t)) =o[𝓝 u] (fun t => t - u) := by
    apply IsLittleO.of_bound
    intro ε hε
    have hK : 0 < (K : ℝ) + 1 := by positivity
    filter_upwards [hg.isLittleO.bound (div_pos hε hK)] with t ht
    calc
      ‖f (g u + (t - u) • v) - f (g t)‖
          ≤ (K : ℝ) * ‖g u + (t - u) • v - g t‖ := hf.norm_sub_le _ _
      _ = (K : ℝ) * ‖g t - g u - (t - u) • v‖ := by
        congr 1
        rw [← norm_neg]
        congr 1
        abel
      _ ≤ (K : ℝ) * (ε / ((K : ℝ) + 1) * ‖t - u‖) :=
        mul_le_mul_of_nonneg_left ht K.coe_nonneg
      _ ≤ ε * ‖t - u‖ := by
        have hmul : (K : ℝ) * (ε / ((K : ℝ) + 1)) ≤ ε := by
          rw [← mul_div_assoc, div_le_iff₀ hK]
          nlinarith [K.coe_nonneg]
        nlinarith [norm_nonneg (t - u)]
  have hline : HasDerivAt (fun t => f (g u + (t - u) • v)) k u := by
    apply HasDerivAt.of_isLittleO
    convert herror.add hfg.isLittleO using 1
    ext t
    simp only [sub_self, zero_smul, add_zero, smul_eq_mul]
    ring
  have hline' : HasDerivAt (fun t => f (g u + (t - u) • v)) k (u + id 0) := by
    simpa using hline
  have hshift := hline'.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add u)
  simpa [HasLineDerivAt, Function.comp_def] using hshift

/-- The contact relation determines the derivative of the potential along the tangent line
`(b' u, 1)` at every time where `b` and `S` are differentiable. -/
theorem contact_hasLineDerivAt {Φ : ℝ × ℝ → ℝ} {b S : ℝ → ℝ}
    {K : ℝ≥0} {γ β m u : ℝ}
    (hΦ : LipschitzWith K Φ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hb : DifferentiableAt ℝ b u) (hS : DifferentiableAt ℝ S u)
    (hcontact : ∀ t ∈ Ioo (0 : ℝ) 1,
      Φ (b t, t) = 2 * b t + (1 - γ) * m * t + 2 * S t - β * t) :
    HasLineDerivAt ℝ Φ
      (2 * deriv b u + (1 - γ) * m + 2 * deriv S u - β)
      (b u, u) (deriv b u, 1) := by
  have hg : HasDerivAt (fun t => (b t, t)) (deriv b u, 1) u :=
    hb.hasDerivAt.prodMk (hasDerivAt_id u)
  have heq : (fun t => 2 * b t + (1 - γ) * m * t + 2 * S t - β * t)
      =ᶠ[𝓝 u] (fun t => Φ (b t, t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    exact (hcontact t ht).symm
  have hfg : HasDerivAt (fun t => Φ (b t, t))
      (2 * deriv b u + (1 - γ) * m + 2 * deriv S u - β) u := by
    have hd := (((hb.hasDerivAt.const_mul 2).add
      ((hasDerivAt_id u).const_mul ((1 - γ) * m))).add (hS.hasDerivAt.const_mul 2)).sub
      ((hasDerivAt_id u).const_mul β)
    simp only [mul_one] at hd
    exact hd.congr_of_eventuallyEq heq.symm
  exact hasLineDerivAt_of_curve (g := fun t => (b t, t)) hΦ hg hfg

end Submission.Obl.br3_weak_contact_tangential_trace_identity
