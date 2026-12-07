import Mathlib

/--
Suppose that the function $h : \mathbb{R}^2 → \mathbb{R}$ has continuous partial derivatives and satisfies the equation $h(x, y) = a \frac{\partial h}{\partial x}(x, y) +b \frac{\partial h}{\partial y}(x, y)$ for some constants $a, b$. Prove that if there is a constant $M$ such that $|h(x, y)| ≤ M$ for all $(x, y) ∈ \mathbb{R}^2$, then $h$ is identically zero.
-/
theorem putnam_2010_a3
    (h : ℝ × ℝ → ℝ)
    (a b M : ℝ)
    (H : ContDiff ℝ 1 h)
    (H' : ∀ x, h x = a * (fderiv ℝ h x (1, 0)) + b * (fderiv ℝ h x (0, 1)))
    (H'' : ∀ x, |h x| ≤ M) : h = 0 :=
  by
  funext x
  let v : ℝ × ℝ := (a, b)
  have hdir : ∀ y : ℝ × ℝ, fderiv ℝ h y v = h y := by
    intro y
    have hvec : v = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp [v]
    calc
      fderiv ℝ h y v =
          fderiv ℝ h y (a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ)) := by
        rw [hvec]
      _ = a * fderiv ℝ h y (1, 0) + b * fderiv ℝ h y (0, 1) := by
        rw [map_add, map_smul, map_smul]
        rfl
      _ = h y := by
        rw [H' y]
  have hdiff : Differentiable ℝ h :=
    H.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hzero_deriv :
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-s) * h (x + s • v)) 0 t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hh : HasFDerivAt h (fderiv ℝ h (x + t • v)) (x + t • v) := by
      exact (hdiff (x + t • v)).hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => h (x + s • v)) (h (x + t • v)) t := by
      have h1 := hh.comp_hasDerivAt t hline
      rw [hdir (x + t • v)] at h1
      exact h1
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hprod := hexp.mul hcomp
    convert hprod using 1
    ring
  let g : ℝ → ℝ := fun t => Real.exp (-t) * h (x + t • v)
  have hgdiff : Differentiable ℝ g := fun t => (hzero_deriv t).differentiableAt
  have hgderiv : ∀ t, deriv g t = 0 := fun t => (hzero_deriv t).deriv
  have hconst : ∀ t : ℝ, h x = Real.exp (-t) * h (x + t • v) := by
    intro t
    have := is_const_of_deriv_eq_zero hgdiff hgderiv 0 t
    simpa [g] using this
  have hbound : ∀ t : ℝ, |h x| ≤ Real.exp (-t) * M := by
    intro t
    calc
      |h x| = |Real.exp (-t) * h (x + t • v)| := by
        rw [hconst t]
      _ = Real.exp (-t) * |h (x + t • v)| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
      _ ≤ Real.exp (-t) * M :=
        mul_le_mul_of_nonneg_left (H'' (x + t • v)) (le_of_lt (Real.exp_pos (-t)))
  have hlim : Filter.Tendsto (fun t : ℝ => Real.exp (-t) * M) Filter.atTop (nhds 0) := by
    have hexp_lim : Filter.Tendsto (fun t : ℝ => Real.exp (-t)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using
        (Filter.Tendsto.comp Real.tendsto_exp_atBot
          (Filter.tendsto_neg_atTop_atBot :
            Filter.Tendsto (fun t : ℝ => -t) Filter.atTop Filter.atBot))
    simpa using hexp_lim.mul tendsto_const_nhds
  have habs_nonpos : |h x| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound
  exact abs_eq_zero.mp (le_antisymm habs_nonpos (abs_nonneg (h x)))
