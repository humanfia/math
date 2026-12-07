import Mathlib

open Set

abbrev putnam_1988_a2_solution : Prop := True

/--
A not uncommon calculus mistake is to believe that the product rule for derivatives says that $(fg)' = f'g'$. If $f(x)=e^{x^2}$, determine, with proof, whether there exists an open interval $(a,b)$ and a nonzero function $g$ defined on $(a,b)$ such that this wrong product rule is true for $x$ in $(a,b)$.
-/
theorem putnam_1988_a2
    (f : ℝ → ℝ)
    (hf : f = fun x ↦ Real.exp (x ^ 2)) :
    putnam_1988_a2_solution ↔
    (∃ a b : ℝ,
      a < b ∧
      ∃ g : ℝ → ℝ,
        (∃ x ∈ Ioo a b, g x ≠ 0) ∧
        DifferentiableOn ℝ g (Ioo a b) ∧
        ∀ x ∈ Ioo a b, deriv (fun y ↦ f y * g y) x = (deriv f x) * (deriv g x)) := by
  subst f
  constructor
  · intro _
    let g : ℝ → ℝ := fun x ↦ Real.exp x * Real.sqrt (2 * x - 1)
    refine ⟨1, 2, by norm_num, g, ?_, ?_, ?_⟩
    · refine ⟨(3 : ℝ) / 2, by norm_num, ?_⟩
      dsimp [g]
      have hs : Real.sqrt (2 * ((3 : ℝ) / 2) - 1) ≠ 0 := by
        apply Real.sqrt_ne_zero'.2
        norm_num
      exact mul_ne_zero (Real.exp_ne_zero _) hs
    · dsimp [g]
      refine (Real.differentiable_exp.differentiableOn).mul ?_
      refine (DifferentiableOn.sqrt ?_ ?_)
      · fun_prop
      · intro x hx
        have hx1 : 1 < x := hx.1
        nlinarith
    · intro x hx
      dsimp [g]
      have hxpos : 0 < 2 * x - 1 := by nlinarith [hx.1]
      have hfderiv :
          HasDerivAt (fun y : ℝ => Real.exp (y ^ 2)) (2 * x * Real.exp (x ^ 2)) x := by
        convert (Real.hasDerivAt_exp (x ^ 2)).comp x (hasDerivAt_pow 2 x) using 1 <;>
          first | rfl | (norm_num; ring) | norm_num | ring
      have hsqrt :
          HasDerivAt
            (fun y : ℝ => Real.sqrt (2 * y - 1))
            (1 / Real.sqrt (2 * x - 1)) x := by
        have hlin : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 x := by
          exact (((hasDerivAt_id x).const_mul (2 : ℝ)).sub
            (hasDerivAt_const x (1 : ℝ))).congr_deriv (by norm_num)
        have hsqrt' := hlin.sqrt (by positivity : 2 * x - 1 ≠ 0)
        convert hsqrt' using 1
        field_simp [Real.sqrt_ne_zero'.2 hxpos]
      have hgderiv :
          HasDerivAt
            (fun y : ℝ => Real.exp y * Real.sqrt (2 * y - 1))
            (Real.exp x * Real.sqrt (2 * x - 1) + Real.exp x / Real.sqrt (2 * x - 1))
            x := by
        convert (Real.hasDerivAt_exp x).mul hsqrt using 1
        ring
      calc
        deriv (fun y => Real.exp (y ^ 2) * (Real.exp y * Real.sqrt (2 * y - 1))) x
            = (2 * x * Real.exp (x ^ 2)) * (Real.exp x * Real.sqrt (2 * x - 1)) +
                Real.exp (x ^ 2) *
                  (Real.exp x * Real.sqrt (2 * x - 1) +
                    Real.exp x / Real.sqrt (2 * x - 1)) := by
              exact (hfderiv.mul hgderiv).deriv
        _ = (2 * x * Real.exp (x ^ 2)) *
              (Real.exp x * Real.sqrt (2 * x - 1) +
                Real.exp x / Real.sqrt (2 * x - 1)) := by
              have hs_ne : Real.sqrt (2 * x - 1) ≠ 0 := Real.sqrt_ne_zero'.2 hxpos
              have hs_sq : Real.sqrt (2 * x - 1) ^ 2 = 2 * x - 1 := Real.sq_sqrt hxpos.le
              field_simp [hs_ne]
              ring_nf at hs_sq ⊢
              nlinarith
        _ = deriv (fun x => Real.exp (x ^ 2)) x *
              deriv (fun x => Real.exp x * Real.sqrt (2 * x - 1)) x := by
              rw [hfderiv.deriv, hgderiv.deriv]
  · intro _
    trivial
