import Mathlib

open Filter Topology

/--
Suppose $f$ and $g$ are non-constant, differentiable, real-valued functions defined on $(-\infty,\infty)$. Furthermore, suppose that for each pair of real numbers $x$ and $y$,
\begin{align*}
f(x+y)&=f(x)f(y)-g(x)g(y), \\
g(x+y)&=f(x)g(y)+g(x)f(y).
\end{align*}
If $f'(0)=0$, prove that $(f(x))^2+(g(x))^2=1$ for all $x$.
-/
theorem putnam_1991_b2
  (f g : ℝ → ℝ)
  (fgnconst : ¬∃ c, f = Function.const ℝ c ∨ g = Function.const ℝ c)
  (fgdiff : Differentiable ℝ f ∧ Differentiable ℝ g)
  (fadd : ∀ x y, f (x + y) = f x * f y - g x * g y)
  (gadd : ∀ x y, g (x + y) = f x * g y + g x * f y) :
  (deriv f 0 = 0) → (∀ x, (f x) ^ 2 + (g x) ^ 2 = 1) :=
by
  intro hdf0
  have hf00 : f 0 = f 0 * f 0 - g 0 * g 0 := by simpa using fadd 0 0
  have hg00 : g 0 = f 0 * g 0 + g 0 * f 0 := by simpa using gadd 0 0
  have hg0 : g 0 = 0 := by
    by_contra hgnz
    have hprod : g 0 * (1 - 2 * f 0) = 0 := by nlinarith [hg00]
    have hfactor : 1 - 2 * f 0 = 0 := by
      exact (mul_eq_zero.mp hprod).resolve_left hgnz
    have hfhalf : f 0 = 1 / 2 := by nlinarith
    have hsq : 0 ≤ (g 0)^2 := sq_nonneg (g 0)
    nlinarith [hf00, hfhalf, hsq]
  have hf0 : f 0 = 1 := by
    have hsqf : f 0 * (f 0 - 1) = 0 := by nlinarith [hf00, hg0]
    rcases mul_eq_zero.mp hsqf with hfzero | hfmone
    · have hfconst : f = Function.const ℝ 0 := by
        ext x
        have hx0 : f x = 0 := by simpa [hfzero, hg0] using fadd x 0
        simp [Function.const, hx0]
      exact (fgnconst ⟨0, Or.inl hfconst⟩).elim
    · nlinarith
  let r : ℝ → ℝ := fun x => (f x)^2 + (g x)^2
  have hrdiff : Differentiable ℝ r := by
    dsimp [r]
    exact ((fgdiff.1.pow 2).add (fgdiff.2.pow 2))
  have hradd : ∀ x y, r (x + y) = r x * r y := by
    intro x y
    dsimp [r]
    rw [fadd x y, gadd x y]
    ring
  have hrderiv0 : deriv r 0 = 0 := by
    dsimp [r]
    rw [deriv_fun_add (f := fun x => f x ^ 2) (g := fun x => g x ^ 2)
      ((fgdiff.1.differentiableAt).pow 2) ((fgdiff.2.differentiableAt).pow 2)]
    rw [deriv_fun_pow (f := f) (fgdiff.1.differentiableAt) 2,
      deriv_fun_pow (f := g) (fgdiff.2.differentiableAt) 2]
    simp [hf0, hg0, hdf0]
  have hrderiv : ∀ x, deriv r x = 0 := by
    intro x
    have hfun : (fun t : ℝ => r (x + t)) = fun t : ℝ => r x * r t := by
      ext t
      exact hradd x t
    calc
      deriv r x = deriv (fun t : ℝ => r (x + t)) 0 := by
        rw [deriv_comp_const_add r x 0]
        simp
      _ = deriv (fun t : ℝ => r x * r t) 0 := by rw [hfun]
      _ = r x * deriv r 0 := by
        rw [deriv_const_mul]
        exact hrdiff.differentiableAt
      _ = 0 := by simp [hrderiv0]
  intro x
  have hconst : r x = r 0 := is_const_of_deriv_eq_zero hrdiff hrderiv x 0
  calc
    (f x)^2 + (g x)^2 = r x := rfl
    _ = r 0 := hconst
    _ = 1 := by
      dsimp [r]
      simp [hf0, hg0]
