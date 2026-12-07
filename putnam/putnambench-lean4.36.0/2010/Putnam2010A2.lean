import Mathlib

abbrev putnam_2010_a2_solution : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ∃ c d : ℝ, ∀ x : ℝ, f x = c * x + d}

private lemma putnam_2010_a2_affine_of_const_deriv
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hderiv : ∀ x : ℝ, deriv f x = deriv f 0) :
    ∀ x : ℝ, f x = deriv f 0 * x + f 0 := by
  intro x
  let H : ℝ → ℝ := fun t => f t - deriv f 0 * t
  have hHdiff : Differentiable ℝ H := by
    dsimp [H]
    fun_prop
  have hHderiv : ∀ t : ℝ, deriv H t = 0 := by
    intro t
    have hf_at : DifferentiableAt ℝ f t := hf t
    have hlin_at : DifferentiableAt ℝ (fun z : ℝ => deriv f 0 * z) t := by fun_prop
    dsimp [H]
    rw [deriv_fun_sub hf_at hlin_at, deriv_const_mul_field]
    simp [hderiv t]
  have hconst := is_const_of_deriv_eq_zero hHdiff hHderiv x 0
  dsimp [H] at hconst
  linarith

private lemma putnam_2010_a2_deriv_periodic
    {f : ℝ → ℝ}
    (hcond : ∀ x : ℝ, ∀ n : ℤ, n > 0 → deriv f x = (f (x + n) - f x)/n) :
    ∀ x : ℝ, deriv f (x + 1) = deriv f x := by
  intro x
  have h1 : deriv f x = f (x + 1) - f x := by
    simpa using hcond x 1 (by norm_num)
  have h1_shift : deriv f (x + 1) = f (x + 2) - f (x + 1) := by
    simpa [show (x + 1) + 1 = x + 2 by ring] using hcond (x + 1) 1 (by norm_num)
  have h2 : deriv f x = (f (x + 2) - f x) / 2 := by
    simpa using hcond x 2 (by norm_num)
  nlinarith

private lemma putnam_2010_a2_affine_of_condition
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hcond : ∀ x : ℝ, ∀ n : ℤ, n > 0 → deriv f x = (f (x + n) - f x)/n) :
    ∀ x : ℝ, f x = deriv f 0 * x + f 0 := by
  have h1 : ∀ x : ℝ, deriv f x = f (x + 1) - f x := by
    intro x
    simpa using hcond x 1 (by norm_num)
  have hper : ∀ x : ℝ, deriv f (x + 1) = deriv f x :=
    putnam_2010_a2_deriv_periodic hcond
  let g : ℝ → ℝ := fun x => f (x + 1) - f x
  have hgdiff : Differentiable ℝ g := by
    dsimp [g]
    fun_prop
  have hgderiv_zero : ∀ x : ℝ, deriv g x = 0 := by
    intro x
    dsimp [g]
    have hshift_at : DifferentiableAt ℝ (fun t : ℝ => f (t + 1)) x := by fun_prop
    have hf_at : DifferentiableAt ℝ f x := hf x
    calc
      deriv (fun t : ℝ => f (t + 1) - f t) x
          = deriv f (x + 1) - deriv f x := by
            change deriv ((fun t : ℝ => f (t + 1)) - f) x = _
            rw [deriv_sub hshift_at hf_at, deriv_comp_add_const]
      _ = 0 := by rw [hper x]; ring
  have hgconst : ∀ x : ℝ, g x = g 0 := by
    intro x
    exact is_const_of_deriv_eq_zero hgdiff hgderiv_zero x 0
  have hderiv_const : ∀ x : ℝ, deriv f x = deriv f 0 := by
    intro x
    calc
      deriv f x = g x := h1 x
      _ = g 0 := hgconst x
      _ = deriv f 0 := by
        dsimp [g]
        rw [← h1 0]
  exact putnam_2010_a2_affine_of_const_deriv hf hderiv_const

private lemma putnam_2010_a2_affine_satisfies (c d : ℝ) :
    Differentiable ℝ (fun x : ℝ => c * x + d) ∧
      ∀ x : ℝ, ∀ n : ℤ, n > 0 →
        deriv (fun y : ℝ => c * y + d) x =
          (((fun y : ℝ => c * y + d) (x + n) - (fun y : ℝ => c * y + d) x) / n) := by
  constructor
  · fun_prop
  · intro x n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    have hder : deriv (fun y : ℝ => c * y + d) x = c := by
      simpa using (((hasDerivAt_id x).const_mul c).add_const d).deriv
    rw [hder]
    field_simp [hn_ne]
    ring
/--
Find all differentiable functions $f:\mathbb{R} \to \mathbb{R}$ such that
\[
f'(x) = \frac{f(x+n)-f(x)}{n}
\]
for all real numbers $x$ and all positive integers $n$.
-/
theorem putnam_2010_a2
: {f : ℝ → ℝ | Differentiable ℝ f ∧
∀ x : ℝ, ∀ n : ℤ, n > 0 → deriv f x = (f (x + n) - f x)/n} = putnam_2010_a2_solution :=
by
  ext f
  constructor
  · intro hf
    rcases hf with ⟨hfdiff, hcond⟩
    exact ⟨deriv f 0, f 0, putnam_2010_a2_affine_of_condition hfdiff hcond⟩
  · rintro ⟨c, d, hfd⟩
    have hfun : f = fun x : ℝ => c * x + d := by
      funext x
      exact hfd x
    rw [hfun]
    exact putnam_2010_a2_affine_satisfies c d
