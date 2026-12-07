import Mathlib

open Set Real
open Filter

open scoped Topology

lemma putnam_1978_a5_deriv_log_sin_sub_log (x : ℝ) (hx : x ∈ Ioo 0 Real.pi) :
    deriv (fun y : ℝ => Real.log (Real.sin y) - Real.log y) x =
      Real.cos x / Real.sin x - x⁻¹ := by
  have hsin : Real.sin x ≠ 0 := ne_of_gt (Real.sin_pos_of_mem_Ioo hx)
  rw [deriv_fun_sub]
  · rw [deriv.log Real.differentiableAt_sin hsin]
    rw [Real.deriv_sin, Real.deriv_log]
  · exact Real.differentiableAt_sin.log hsin
  · exact Real.differentiableAt_log (ne_of_gt hx.1)

lemma putnam_1978_a5_deriv_cot_sub_inv (x : ℝ) (hx : x ∈ Ioo 0 Real.pi) :
    deriv (fun y : ℝ => Real.cos y / Real.sin y - y⁻¹) x =
      (x ^ 2)⁻¹ - (Real.sin x ^ 2)⁻¹ := by
  have hsin : Real.sin x ≠ 0 := ne_of_gt (Real.sin_pos_of_mem_Ioo hx)
  rw [deriv_fun_sub]
  · rw [deriv_fun_div Real.differentiableAt_cos Real.differentiableAt_sin hsin]
    rw [Real.deriv_cos, Real.deriv_sin, deriv_inv]
    field_simp [hsin]
    nlinarith [Real.sin_sq_add_cos_sq x]
  · exact Real.differentiableAt_cos.div Real.differentiableAt_sin hsin
  · exact differentiableAt_inv (ne_of_gt hx.1)

lemma putnam_1978_a5_deriv2_log_sin_sub_log (x : ℝ) (hx : x ∈ Ioo 0 Real.pi) :
    (deriv^[2] (fun y : ℝ => Real.log (Real.sin y) - Real.log y)) x =
      (x ^ 2)⁻¹ - (Real.sin x ^ 2)⁻¹ := by
  have hloc : (fun y : ℝ => deriv (fun z : ℝ => Real.log (Real.sin z) - Real.log z) y)
      =ᶠ[𝓝 x] fun y : ℝ => Real.cos y / Real.sin y - y⁻¹ := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact putnam_1978_a5_deriv_log_sin_sub_log y hy
  have hsin : Real.sin x ≠ 0 := ne_of_gt (Real.sin_pos_of_mem_Ioo hx)
  have hgdiff : DifferentiableAt ℝ (fun y : ℝ => Real.cos y / Real.sin y - y⁻¹) x := by
    exact (Real.differentiableAt_cos.div Real.differentiableAt_sin hsin).sub
      (differentiableAt_inv (ne_of_gt hx.1))
  have hg : HasDerivAt (fun y : ℝ => Real.cos y / Real.sin y - y⁻¹)
      ((x ^ 2)⁻¹ - (Real.sin x ^ 2)⁻¹) x := by
    simpa [putnam_1978_a5_deriv_cot_sub_inv x hx] using hgdiff.hasDerivAt
  have hmain : HasDerivAt
      (fun y : ℝ => deriv (fun z : ℝ => Real.log (Real.sin z) - Real.log z) y)
      ((x ^ 2)⁻¹ - (Real.sin x ^ 2)⁻¹) x := by
    exact hg.congr_of_eventuallyEq hloc
  simpa [Nat.iterate] using hmain.deriv

lemma putnam_1978_a5_strictConcaveOn_log_sin_sub_log :
    StrictConcaveOn ℝ (Ioo 0 Real.pi) (fun y : ℝ => Real.log (Real.sin y) - Real.log y) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioo (0 : ℝ) Real.pi) ?_ ?_
  · exact ((Real.continuous_sin.continuousOn.log
        (fun x hx => ne_of_gt (Real.sin_pos_of_mem_Ioo hx))).sub
      ((continuous_id.continuousOn).log (fun x hx => ne_of_gt hx.1)))
  · intro x hxint
    have hx : x ∈ Ioo 0 Real.pi := by simpa [interior_Ioo] using hxint
    rw [putnam_1978_a5_deriv2_log_sin_sub_log x hx]
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo hx
    have hsin_lt : Real.sin x < x := Real.sin_lt hx.1
    have hsquares : Real.sin x ^ 2 < x ^ 2 :=
      pow_lt_pow_left₀ hsin_lt hsin_pos.le (by norm_num)
    have hinv : (x ^ 2)⁻¹ < (Real.sin x ^ 2)⁻¹ :=
      (inv_lt_inv₀ (sq_pos_of_ne_zero (ne_of_gt hx.1))
        (sq_pos_of_ne_zero (ne_of_gt hsin_pos))).2 hsquares
    linarith

/--
Let $a_1, a_2, \dots , a_n$ be reals in the interval $(0, \pi)$ with arithmetic mean $\mu$. Show that
\[
\prod_{i=1}^n \left( \frac{\sin a_i}{a_i} \right) \leq \left( \frac{\sin \mu}{\mu} \right)^n.
\]
-/
theorem putnam_1978_a5
(n : ℕ)
(npos : n > 0)
(a : Fin n → ℝ)
(ha : ∀ i : Fin n, a i ∈ Ioo 0 Real.pi)
(μ : ℝ)
(hμ : μ = ∑ i : Fin n, a i / n)
: (∏ i : Fin n, sin (a i) / (a i) ≤ (sin μ / μ) ^ n) :=
by
  let f : ℝ → ℝ := fun x => Real.log (Real.sin x) - Real.log x
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast npos
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have hweights : (∑ i : Fin n, ((n : ℝ)⁻¹)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [nsmul_eq_mul, hnne]
  have hweight_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ((n : ℝ)⁻¹) := by
    intro _ _
    exact inv_nonneg.mpr hnpos.le
  have hweighted_eq_mu : (∑ i : Fin n, (n : ℝ)⁻¹ * a i) = μ := by
    rw [hμ]
    simp [div_eq_mul_inv, mul_comm]
  have hmean_mem_weighted : (∑ i : Fin n, ((n : ℝ)⁻¹) • a i) ∈ Ioo 0 Real.pi := by
    exact (convex_Ioo (0 : ℝ) Real.pi).sum_mem hweight_nonneg hweights
      (by intro i _; exact ha i)
  have hμmem : μ ∈ Ioo 0 Real.pi := by
    rw [← hweighted_eq_mu]
    simpa [smul_eq_mul] using hmean_mem_weighted
  have hjensen := putnam_1978_a5_strictConcaveOn_log_sin_sub_log.concaveOn.le_map_sum
    (t := (Finset.univ : Finset (Fin n))) (w := fun _ : Fin n => (n : ℝ)⁻¹) (p := a)
    hweight_nonneg hweights (by intro i _; exact ha i)
  have hjensen_mu : (∑ i : Fin n, ((n : ℝ)⁻¹) * f (a i)) ≤ f μ := by
    simpa [f, smul_eq_mul, hweighted_eq_mu] using hjensen
  have hsumlog_le : (∑ i : Fin n, f (a i)) ≤ (n : ℝ) * f μ := by
    have hmul := mul_le_mul_of_nonneg_left hjensen_mu hnpos.le
    have hleft : (n : ℝ) * (∑ i : Fin n, (n : ℝ)⁻¹ * f (a i)) =
        ∑ i : Fin n, f (a i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro _ _
      field_simp [hnne]
    simpa [hleft] using hmul
  have hexp := Real.exp_le_exp.mpr hsumlog_le
  have hleft_exp : Real.exp (∑ i : Fin n, f (a i)) =
      ∏ i : Fin n, Real.sin (a i) / a i := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl ?_
    intro i _
    have hai : 0 < a i := (ha i).1
    have hsini : 0 < Real.sin (a i) := Real.sin_pos_of_mem_Ioo (ha i)
    simp [f, Real.exp_sub, Real.exp_log hsini, Real.exp_log hai]
  have hright_exp : Real.exp ((n : ℝ) * f μ) = (Real.sin μ / μ) ^ n := by
    rw [Real.exp_nat_mul]
    have hμpos : 0 < μ := hμmem.1
    have hsinμ : 0 < Real.sin μ := Real.sin_pos_of_mem_Ioo hμmem
    simp [f, Real.exp_sub, Real.exp_log hsinμ, Real.exp_log hμpos]
  simpa [hleft_exp, hright_exp] using hexp
