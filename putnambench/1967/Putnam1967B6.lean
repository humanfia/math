import Mathlib

open Nat Topology Filter

-- Note: boosted domain of f to the 2D plane and made it partially differentiable everywhere
/--
Let $f$ be a real-valued function having partial derivatives and which is defined for $x^2+y^2 \leq 1$ and is such that $|f(x,y)| \leq 1$. Show that there exists a point $(x_0,y_0)$ in the interior of the unit circle such that $\left(\frac{\partial f}{\partial x} (x_0,y_0)\right)^2+\left(\frac{\partial f}{\partial y} (x_0,y_0)\right)^2 \leq 16$.
-/
theorem putnam_1967_b6
(f : ℝ → ℝ → ℝ)
(fdiff : (∀ y : ℝ, Differentiable ℝ (fun x : ℝ => f x y)) ∧ (∀ x : ℝ, Differentiable ℝ (fun y : ℝ => f x y)))
(fcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1})
(fbound : ∀ x y : ℝ, (x ^ 2 + y ^ 2 ≤ 1) → |f x y| ≤ 1)
: ∃ x0 y0 : ℝ, (x0 ^ 2 + y0 ^ 2 < 1) ∧ ((deriv (fun x : ℝ => f x y0) x0) ^ 2 + (deriv (fun y : ℝ => f x0 y) y0) ^ 2 ≤ 16) :=
by
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
  let G : ℝ × ℝ → ℝ := fun p => f p.1 p.2 + (2 * p.1 ^ 2 + 2 * p.2 ^ 2)
  have hDcompact : IsCompact D := by
    have hclosed : IsClosed D := by
      dsimp [D]
      exact isClosed_le (by fun_prop) continuous_const
    have hbounded : Bornology.IsBounded D := by
      refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset ?_
      intro p hp
      have hpD : p.1 ^ 2 + p.2 ^ 2 ≤ (1 : ℝ) := by
        simpa [D] using hp
      have hx_sq : p.1 ^ 2 ≤ (1 : ℝ) ^ 2 := by
        nlinarith [hpD, sq_nonneg p.2]
      have hy_sq : p.2 ^ 2 ≤ (1 : ℝ) ^ 2 := by
        nlinarith [hpD, sq_nonneg p.1]
      have hx_abs : |p.1| ≤ (1 : ℝ) := by
        simpa using abs_le_of_sq_le_sq hx_sq zero_le_one
      have hy_abs : |p.2| ≤ (1 : ℝ) := by
        simpa using abs_le_of_sq_le_sq hy_sq zero_le_one
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [Prod.norm_def, Real.norm_eq_abs] using max_le hx_abs hy_abs
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  have hDnonempty : D.Nonempty := by
    refine ⟨((0 : ℝ), (0 : ℝ)), ?_⟩
    norm_num [D]
  have hGcont : ContinuousOn G D := by
    dsimp [G, D]
    exact fcont.add ((by fun_prop : Continuous
      (fun p : ℝ × ℝ => 2 * p.1 ^ 2 + 2 * p.2 ^ 2)).continuousOn)
  obtain ⟨pmin, hpminD, hpmin⟩ := hDcompact.exists_isMinOn hDnonempty hGcont
  have h0D : ((0 : ℝ), (0 : ℝ)) ∈ D := by
    norm_num [D]
  have hG0le : G ((0 : ℝ), (0 : ℝ)) ≤ 1 := by
    have hf00 := fbound 0 0 (by norm_num : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ 1)
    have hf00_le : f 0 0 ≤ 1 := (abs_le.mp hf00).2
    dsimp [G]
    nlinarith
  have hpmin_le0 : G pmin ≤ G ((0 : ℝ), (0 : ℝ)) := hpmin h0D
  have hpmin_le1 : G pmin ≤ 1 := hpmin_le0.trans hG0le
  have hfinish :
      ∀ q : ℝ × ℝ, IsMinOn G D q → q.1 ^ 2 + q.2 ^ 2 < (1 : ℝ) →
        ∃ x0 y0 : ℝ,
          (x0 ^ 2 + y0 ^ 2 < 1) ∧
            ((deriv (fun x : ℝ => f x y0) x0) ^ 2 +
              (deriv (fun y : ℝ => f x0 y) y0) ^ 2 ≤ 16) := by
    intro q hqmin hqint
    have hDnhds : D ∈ 𝓝 q := by
      let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
      have hUopen : IsOpen U := by
        dsimp [U]
        exact isOpen_lt (by fun_prop) continuous_const
      have hUnhds : U ∈ 𝓝 q := hUopen.mem_nhds (by simpa [U] using hqint)
      exact mem_of_superset hUnhds (by
        intro p hp
        exact le_of_lt (by simpa [U, D] using hp))
    have hlocal : IsLocalMin G q := hqmin.isLocalMin hDnhds
    have hminx : IsLocalMin (fun x : ℝ => G (x, q.2)) q.1 := by
      have htend : Tendsto (fun x : ℝ => (x, q.2)) (𝓝 q.1) (𝓝 q) := by
        simpa using (by fun_prop : ContinuousAt (fun x : ℝ => (x, q.2)) q.1).tendsto
      change IsMinFilter G (𝓝 q) q at hlocal
      change IsMinFilter (fun x : ℝ => G (x, q.2)) (𝓝 q.1) q.1
      simpa [Function.comp_def] using IsMinFilter.comp_tendsto hlocal htend
    have hminy : IsLocalMin (fun y : ℝ => G (q.1, y)) q.2 := by
      have htend : Tendsto (fun y : ℝ => (q.1, y)) (𝓝 q.2) (𝓝 q) := by
        simpa using (by fun_prop : ContinuousAt (fun y : ℝ => (q.1, y)) q.2).tendsto
      change IsMinFilter G (𝓝 q) q at hlocal
      change IsMinFilter (fun y : ℝ => G (q.1, y)) (𝓝 q.2) q.2
      simpa [Function.comp_def] using IsMinFilter.comp_tendsto hlocal htend
    have hdx_zero : deriv (fun x : ℝ => G (x, q.2)) q.1 = 0 := hminx.deriv_eq_zero
    have hdy_zero : deriv (fun y : ℝ => G (q.1, y)) q.2 = 0 := hminy.deriv_eq_zero
    have hdx_formula :
        deriv (fun x : ℝ => G (x, q.2)) q.1 =
          deriv (fun x : ℝ => f x q.2) q.1 + 4 * q.1 := by
      have hfX : DifferentiableAt ℝ (fun x : ℝ => f x q.2) q.1 :=
        (fdiff.1 q.2).differentiableAt
      have hpolyX : DifferentiableAt ℝ
          (fun x : ℝ => 2 * x ^ 2 + 2 * q.2 ^ 2) q.1 := by
        fun_prop
      dsimp [G]
      rw [show (fun x : ℝ => f x q.2 + (2 * x ^ 2 + 2 * q.2 ^ 2)) =
          (fun x : ℝ => f x q.2) + (fun x : ℝ => 2 * x ^ 2 + 2 * q.2 ^ 2) by rfl]
      rw [deriv_add hfX hpolyX]
      simp
      ring_nf
    have hdy_formula :
        deriv (fun y : ℝ => G (q.1, y)) q.2 =
          deriv (fun y : ℝ => f q.1 y) q.2 + 4 * q.2 := by
      have hfY : DifferentiableAt ℝ (fun y : ℝ => f q.1 y) q.2 :=
        (fdiff.2 q.1).differentiableAt
      have hpolyY : DifferentiableAt ℝ
          (fun y : ℝ => 2 * q.1 ^ 2 + 2 * y ^ 2) q.2 := by
        fun_prop
      dsimp [G]
      rw [show (fun y : ℝ => f q.1 y + (2 * q.1 ^ 2 + 2 * y ^ 2)) =
          (fun y : ℝ => f q.1 y) + (fun y : ℝ => 2 * q.1 ^ 2 + 2 * y ^ 2) by rfl]
      rw [deriv_add hfY hpolyY]
      simp
      ring_nf
    have hfx : deriv (fun x : ℝ => f x q.2) q.1 = -4 * q.1 := by
      rw [hdx_formula] at hdx_zero
      linarith
    have hfy : deriv (fun y : ℝ => f q.1 y) q.2 = -4 * q.2 := by
      rw [hdy_formula] at hdy_zero
      linarith
    refine ⟨q.1, q.2, hqint, ?_⟩
    rw [hfx, hfy]
    nlinarith [hqint]
  by_cases hpmin_lt : G pmin < 1
  · have hpmin_sum_le : pmin.1 ^ 2 + pmin.2 ^ 2 ≤ (1 : ℝ) := by
      simpa [D] using hpminD
    have hpmin_int : pmin.1 ^ 2 + pmin.2 ^ 2 < (1 : ℝ) := by
      by_contra hnot
      have hsum_ge : (1 : ℝ) ≤ pmin.1 ^ 2 + pmin.2 ^ 2 := le_of_not_gt hnot
      have hsum_eq : pmin.1 ^ 2 + pmin.2 ^ 2 = (1 : ℝ) :=
        le_antisymm hpmin_sum_le hsum_ge
      have hf_low : -1 ≤ f pmin.1 pmin.2 :=
        (abs_le.mp (fbound pmin.1 pmin.2 hpmin_sum_le)).1
      have hG_ge : 1 ≤ G pmin := by
        dsimp [G]
        nlinarith
      linarith
    exact hfinish pmin hpmin hpmin_int
  · have hGmin_ge : (1 : ℝ) ≤ G pmin := le_of_not_gt hpmin_lt
    have hGmin_eq : G pmin = 1 := le_antisymm hpmin_le1 hGmin_ge
    have hG0_eq_min : G ((0 : ℝ), (0 : ℝ)) = G pmin := by
      linarith
    have h0min : IsMinOn G D ((0 : ℝ), (0 : ℝ)) := by
      intro p hp
      have hle : G pmin ≤ G p := hpmin hp
      rwa [hG0_eq_min]
    have h0int : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < (1 : ℝ) := by
      norm_num
    exact hfinish ((0 : ℝ), (0 : ℝ)) h0min h0int
