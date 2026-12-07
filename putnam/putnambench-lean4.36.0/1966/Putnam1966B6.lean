import Mathlib

private lemma putnam_1966_b6_energy_deriv
    {y : ℝ → ℝ}
    (hy : Differentiable ℝ y)
    (hy' : Differentiable ℝ (deriv y))
    (diffeq : deriv (deriv y) + Real.exp * y = 0)
    (x : ℝ) :
    deriv (fun t : ℝ => Real.exp (-t) * (deriv y t) ^ 2 + (y t) ^ 2) x =
      -(Real.exp (-x) * (deriv y x) ^ 2) := by
  have hode : deriv (deriv y) x = -Real.exp x * y x := by
    have h := congrFun diffeq x
    change deriv (deriv y) x + Real.exp x * y x = 0 at h
    linarith
  have hexp_deriv : deriv (fun t : ℝ => Real.exp (-t)) x = -Real.exp (-x) := by
    have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h' : deriv (fun t : ℝ => Real.exp (-t)) x = Real.exp (-x) * (-1) := by
      simpa [Function.comp_def] using h.deriv
    rw [h']
    ring
  have hexp_mul : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_at : DifferentiableAt ℝ (fun t : ℝ => Real.exp (-t)) x := by
    fun_prop
  have hdy_sq : DifferentiableAt ℝ (fun t : ℝ => (deriv y t) ^ 2) x :=
    (hy' x).pow 2
  have hy_sq : DifferentiableAt ℝ (fun t : ℝ => (y t) ^ 2) x :=
    (hy x).pow 2
  calc
    deriv (fun t : ℝ => Real.exp (-t) * (deriv y t) ^ 2 + (y t) ^ 2) x
        = deriv (fun t : ℝ => Real.exp (-t) * (deriv y t) ^ 2) x +
            deriv (fun t : ℝ => (y t) ^ 2) x := by
          exact deriv_fun_add (f := fun t : ℝ => Real.exp (-t) * (deriv y t) ^ 2) (hexp_at.mul hdy_sq) hy_sq
    _ = deriv (fun t : ℝ => Real.exp (-t)) x * (deriv y x) ^ 2 +
          Real.exp (-x) * deriv (fun t : ℝ => (deriv y t) ^ 2) x +
            deriv (fun t : ℝ => (y t) ^ 2) x := by
          rw [deriv_fun_mul hexp_at hdy_sq]
    _ = -(Real.exp (-x) * (deriv y x) ^ 2) := by
          rw [hexp_deriv, deriv_fun_pow (hy' x) 2, deriv_fun_pow (hy x) 2, hode]
          ring_nf
          have hcancel :
              Real.exp (-x) * deriv y x * Real.exp x * y x * 2 =
                deriv y x * y x * 2 := by
            calc
              Real.exp (-x) * deriv y x * Real.exp x * y x * 2
                  = (Real.exp (-x) * Real.exp x) * deriv y x * y x * 2 := by
                    ring
              _ = deriv y x * y x * 2 := by
                    rw [hexp_mul]
                    ring
          rw [hcancel]
          ring

/--
Prove that any solution $y(x)$ to the differential equation $y'' + e^{x}y = 0$ remains bounded as $x$ goes to $+\infty$.
-/
theorem putnam_1966_b6
(y : ℝ → ℝ)
(hy : Differentiable ℝ y ∧ Differentiable ℝ (deriv y))
(diffeq : deriv (deriv y) + Real.exp * y = 0)
: ∃ r s N : ℝ, ∀ x > N, r ≤ y x ∧ y x ≤ s :=
by
  let E : ℝ → ℝ := fun t => Real.exp (-t) * (deriv y t) ^ 2 + (y t) ^ 2
  have hEdiff : Differentiable ℝ E := by
    dsimp [E]
    have hexp_diff : Differentiable ℝ (fun t : ℝ => Real.exp (-t)) := by
      fun_prop
    exact (hexp_diff.mul (hy.2.pow 2)).add (hy.1.pow 2)
  have hEderiv_nonpos : ∀ t : ℝ, deriv E t ≤ 0 := by
    intro t
    dsimp [E]
    rw [putnam_1966_b6_energy_deriv hy.1 hy.2 diffeq t]
    exact neg_nonpos.mpr
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))
  have hEanti : Antitone E :=
    antitone_of_deriv_nonpos hEdiff hEderiv_nonpos
  refine ⟨-Real.sqrt (E 0), Real.sqrt (E 0), 0, ?_⟩
  intro x hx
  have hE_bound : E x ≤ E 0 := hEanti (le_of_lt hx)
  have hsq : (y x) ^ 2 ≤ E 0 := by
    have hterm_nonneg : 0 ≤ Real.exp (-x) * (deriv y x) ^ 2 :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
    dsimp [E] at hE_bound
    nlinarith
  exact ⟨Real.neg_sqrt_le_of_sq_le hsq, Real.le_sqrt_of_sq_le hsq⟩
