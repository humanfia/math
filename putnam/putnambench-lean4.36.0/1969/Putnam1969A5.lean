import Mathlib

open Matrix Filter Topology Set Nat

private lemma putnam_1969_a5_linear_deriv (a T s : ℝ) :
    deriv (fun r : ℝ => a - (a / T) * r) s = -(a / T) := by
  have hmul : deriv (fun r : ℝ => (a / T) * r) s = a / T := by
    simpa using (hasDerivAt_const_mul (x := s) (a / T)).deriv
  rw [deriv_const_sub]
  rw [hmul]

/--
Consider the system of differential equations $$\frac{dx}{dt} = -2y + u(t), \frac{dy}{dt} = -2x + u(t)$$ for some continuous function $u(t)$. Prove that, if $x(0) \ne y(0)$, the solution will never pass through $(0, 0)$ regardless of the choice of $u(t)$, and if $x(0) = y(0)$, a suitable $u(t)$ can be chosen for any $T > 0$ so that $(x(T), y(T)) = (0, 0)$.
-/
theorem putnam_1969_a5
    (x0 y0 t : ℝ)
    (ht : 0 < t) :
    x0 = y0 ↔ ∃ x y u : ℝ → ℝ,
      Differentiable ℝ x ∧
      Differentiable ℝ y ∧
      Continuous u ∧
      deriv x = - 2 • y + u ∧
      deriv y = - 2 • x + u ∧
      x 0 = x0 ∧
      y 0 = y0 ∧
      x t = 0 ∧
      y t = 0 := by
  constructor
  · intro hxy
    let f : ℝ → ℝ := fun s => x0 - (x0 / t) * s
    let ufun : ℝ → ℝ := fun s => -(x0 / t) + 2 * f s
    have hf_diff : Differentiable ℝ f := by
      dsimp [f]
      fun_prop
    have hu_cont : Continuous ufun := by
      dsimp [ufun, f]
      fun_prop
    have hf_deriv : deriv f = -2 • f + ufun := by
      funext s
      dsimp [f, ufun]
      rw [putnam_1969_a5_linear_deriv]
      ring
    have hf_t : f t = 0 := by
      dsimp [f]
      have htne : t ≠ 0 := ne_of_gt ht
      field_simp [htne]
      ring
    refine ⟨f, f, ufun, hf_diff, hf_diff, hu_cont, hf_deriv, hf_deriv, ?_, ?_, hf_t, hf_t⟩
    · simp [f]
    · simp [f, hxy]
  · rintro ⟨x, y, u, hx, hy, _, hdx, hdy, hx0, hy0, hxt, hyt⟩
    let w : ℝ → ℝ := fun s => Real.exp (-2 * s) * (x s - y s)
    have hz : ∀ s, deriv (fun r => x r - y r) s = 2 * (x s - y s) := by
      intro s
      have hsub : deriv (fun r => x r - y r) s = deriv x s - deriv y s := by
        simpa using deriv_fun_sub (hx s) (hy s)
      rw [hsub]
      have hxeq := congrFun hdx s
      have hyeq := congrFun hdy s
      simp at hxeq hyeq
      rw [hxeq, hyeq]
      ring
    have hwdiff : Differentiable ℝ w := by
      dsimp [w]
      fun_prop
    have hwd : ∀ s, deriv w s = 0 := by
      intro s
      have hexp : deriv (fun r : ℝ => Real.exp (-2 * r)) s =
          -(Real.exp (-2 * s) * 2) := by
        simpa using (((hasDerivAt_id s).const_mul (-2 : ℝ)).exp).deriv
      have hmul : deriv (fun r => Real.exp (-2 * r) * (x r - y r)) s =
          deriv (fun r : ℝ => Real.exp (-2 * r)) s * (x s - y s) +
            Real.exp (-2 * s) * deriv (fun r => x r - y r) s := by
        simpa using deriv_fun_mul (by fun_prop) ((hx s).fun_sub (hy s))
      dsimp [w]
      rw [hmul, hexp, hz s]
      ring
    have hconst := is_const_of_deriv_eq_zero hwdiff hwd 0 t
    dsimp [w] at hconst
    rw [hx0, hy0, hxt, hyt] at hconst
    norm_num at hconst
    exact sub_eq_zero.mp hconst
