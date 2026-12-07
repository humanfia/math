import Mathlib

open Polynomial

private theorem putnam_1976_a6_positive_deriv_contra
    (u : ℝ → ℝ)
    (hudiff : ContDiff ℝ 2 u)
    (hubd : ∀ x : ℝ, |u x| ≤ 1)
    (hu0 : (u 0)^2 + (deriv u 0)^2 = 4)
    (hpos : ∀ x : ℝ, 0 < u x + iteratedDeriv 2 u x)
    (hder0pos : 0 < deriv u 0) : False := by
  let t : ℝ := Real.pi / 3
  have ht_pos : 0 < t := by
    dsimp [t]
    nlinarith [Real.pi_pos]
  have ht_lt_pi : t < Real.pi := by
    dsimp [t]
    nlinarith [Real.pi_pos]
  let H : ℝ → ℝ := fun s =>
    deriv u s * Real.sin (t - s) + u s * Real.cos (t - s)
  have hudiff0 : Differentiable ℝ u := by
    simpa using hudiff.differentiable_iteratedDeriv 0
      (by norm_num : ((0 : ℕ) : WithTop ℕ∞) < (2 : WithTop ℕ∞))
  have hudiff1 : Differentiable ℝ (deriv u) := by
    simpa [iteratedDeriv_one] using hudiff.differentiable_iteratedDeriv 1
      (by norm_num : ((1 : ℕ) : WithTop ℕ∞) < (2 : WithTop ℕ∞))
  have hH_deriv :
      ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt H ((iteratedDeriv 2 u s + u s) * Real.sin (t - s)) s := by
    intro s _hs
    have hu_deriv : HasDerivAt u (deriv u s) s := (hudiff0 s).hasDerivAt
    have hdu_deriv : HasDerivAt (deriv u) (iteratedDeriv 2 u s) s := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hudiff1 s).hasDerivAt
    have harg : HasDerivAt (fun r : ℝ => t - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hsin : HasDerivAt (fun r : ℝ => Real.sin (t - r)) (-Real.cos (t - s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (t - s)).comp s harg
    have hcos : HasDerivAt (fun r : ℝ => Real.cos (t - r)) (Real.sin (t - s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (t - s)).comp s harg
    unfold H
    convert (hdu_deriv.mul hsin).add (hu_deriv.mul hcos) using 1
    ring
  have hcont_integrand :
      Continuous fun s : ℝ => (iteratedDeriv 2 u s + u s) * Real.sin (t - s) := by
    exact (((hudiff.continuous_iteratedDeriv' 2).add hudiff.continuous).mul
      (Real.continuous_sin.comp (continuous_const.sub continuous_id)))
  have hint :
      IntervalIntegrable (fun s : ℝ => (iteratedDeriv 2 u s + u s) * Real.sin (t - s))
        MeasureTheory.volume 0 t :=
    hcont_integrand.continuousOn.intervalIntegrable
  have hInt_pos :
      0 < ∫ s in 0..t, (iteratedDeriv 2 u s + u s) * Real.sin (t - s) := by
    refine intervalIntegral.integral_pos ht_pos hcont_integrand.continuousOn ?_ ?_
    · intro s hs
      have hsin_nonneg : 0 ≤ Real.sin (t - s) := by
        apply Real.sin_nonneg_of_mem_Icc
        constructor <;> linarith [hs.1, hs.2, ht_lt_pi]
      exact mul_nonneg (le_of_lt (by simpa [add_comm] using hpos s)) hsin_nonneg
    · refine ⟨t / 2, ?_, ?_⟩
      · constructor <;> linarith [ht_pos]
      · have hsin_pos : 0 < Real.sin (t - t / 2) := by
          apply Real.sin_pos_of_mem_Ioo
          constructor <;> linarith [ht_pos, ht_lt_pi]
        exact mul_pos (by simpa [add_comm] using hpos (t / 2)) hsin_pos
  have hFTC :
      ∫ s in 0..t, (iteratedDeriv 2 u s + u s) * Real.sin (t - s) =
        H t - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) hH_deriv hint
  have hdiff_pos :
      0 < u t - (deriv u 0 * Real.sin t + u 0 * Real.cos t) := by
    have hFTC' :
        ∫ s in 0..t, (iteratedDeriv 2 u s + u s) * Real.sin (t - s) =
          u t - (deriv u 0 * Real.sin t + u 0 * Real.cos t) := by
      simpa [H] using hFTC
    rwa [hFTC'] at hInt_pos
  have hhom_lt : u 0 * Real.cos t + deriv u 0 * Real.sin t < u t := by
    linarith
  have hu0_abs : |u 0| ≤ 1 := hubd 0
  have hu0_low : -1 ≤ u 0 := (abs_le.mp hu0_abs).1
  have hder_sq_ge : 3 ≤ (deriv u 0)^2 := by
    nlinarith [hu0, (sq_le_one_iff_abs_le_one (u 0)).2 hu0_abs]
  have hder_ge_sqrt : Real.sqrt 3 ≤ deriv u 0 := by
    rw [Real.sqrt_le_iff]
    exact ⟨le_of_lt hder0pos, by simpa using hder_sq_ge⟩
  have hsqrt_sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hhom_ge : 1 ≤ u 0 * Real.cos t + deriv u 0 * Real.sin t := by
    rw [show Real.cos t = 1 / 2 by simp [t, Real.cos_pi_div_three],
      show Real.sin t = Real.sqrt 3 / 2 by simp [t, Real.sin_pi_div_three]]
    nlinarith [hu0_low, hder_ge_sqrt, Real.sqrt_nonneg 3, hsqrt_sq]
  have hut_gt_one : 1 < u t := lt_of_le_of_lt hhom_ge hhom_lt
  have hut_le_one : u t ≤ 1 := (abs_le.mp (hubd t)).2
  linarith

private theorem putnam_1976_a6_positive_contra
    (u : ℝ → ℝ)
    (hudiff : ContDiff ℝ 2 u)
    (hubd : ∀ x : ℝ, |u x| ≤ 1)
    (hu0 : (u 0)^2 + (deriv u 0)^2 = 4)
    (hpos : ∀ x : ℝ, 0 < u x + iteratedDeriv 2 u x) : False := by
  have hder_sq_ge : 3 ≤ (deriv u 0)^2 := by
    nlinarith [hu0, (sq_le_one_iff_abs_le_one (u 0)).2 (hubd 0)]
  have hder_ne : deriv u 0 ≠ 0 := by
    intro hder
    nlinarith [hder_sq_ge, hder]
  rcases lt_or_gt_of_ne hder_ne with hder_neg | hder_pos
  · let v : ℝ → ℝ := fun x => u (-x)
    have hvdiff : ContDiff ℝ 2 v := by
      dsimp [v]
      fun_prop
    have hvbd : ∀ x : ℝ, |v x| ≤ 1 := by
      intro x
      simpa [v] using hubd (-x)
    have hvder0 : deriv v 0 = -deriv u 0 := by
      simpa [v] using (deriv_comp_neg (f := u) (x := 0))
    have hv0 : (v 0)^2 + (deriv v 0)^2 = 4 := by
      rw [hvder0]
      simpa [v] using hu0
    have hvpos : ∀ x : ℝ, 0 < v x + iteratedDeriv 2 v x := by
      intro x
      have hiter : iteratedDeriv 2 v x = iteratedDeriv 2 u (-x) := by
        simpa [v] using (iteratedDeriv_comp_neg (𝕜 := ℝ) (n := 2) (f := u) (a := x))
      rw [hiter]
      simpa [v] using hpos (-x)
    have hvder_pos : 0 < deriv v 0 := by
      rw [hvder0]
      linarith
    exact putnam_1976_a6_positive_deriv_contra v hvdiff hvbd hv0 hvpos hvder_pos
  · exact putnam_1976_a6_positive_deriv_contra u hudiff hubd hu0 hpos hder_pos

/--
Suppose that $f : \mathbb{R} \to \mathbb{R}$ is a twice continuously differentiable function such that $|f(x)| \le 1$ for all real $x$ and $(f(0))^2 + (f'(0))^2 = 4$. Prove that $f(y) + f''(y) = 0$ for some real number $y$.
-/
theorem putnam_1976_a6
(f : ℝ → ℝ)
(hfdiff : ContDiff ℝ 2 f)
(hfbd : ∀ x : ℝ, |f x| ≤ 1)
(hf0 : (f 0)^2 + (deriv f 0)^2 = 4)
: ∃ y : ℝ, (f y) + (iteratedDeriv 2 f y) = 0 :=
by
  by_contra hno
  let G : ℝ → ℝ := fun x => f x + iteratedDeriv 2 f x
  have hG_ne : ∀ x : ℝ, G x ≠ 0 := by
    intro x hx
    exact hno ⟨x, by simpa [G] using hx⟩
  have hG_cont : Continuous G := by
    exact hfdiff.continuous.add (hfdiff.continuous_iteratedDeriv' 2)
  have hG0_ne : G 0 ≠ 0 := hG_ne 0
  rcases lt_or_gt_of_ne hG0_ne with hG0_neg | hG0_pos
  · have hG_neg : ∀ x : ℝ, G x < 0 := by
      intro x
      by_contra hx
      have hx_nonneg : 0 ≤ G x := le_of_not_gt hx
      obtain ⟨y, hy⟩ :=
        intermediate_value_univ₂ (a := 0) (b := x) (f := G) (g := fun _ : ℝ => (0 : ℝ))
          hG_cont continuous_const (le_of_lt hG0_neg) hx_nonneg
      exact hG_ne y (by simpa [G] using hy)
    have hnegdiff : ContDiff ℝ 2 (fun x : ℝ => -f x) := by
      simpa using hfdiff.neg
    have hnegbd : ∀ x : ℝ, |(-f x)| ≤ 1 := by
      intro x
      simpa using hfbd x
    have hneg0 : ((fun x : ℝ => -f x) 0)^2 + (deriv (fun x : ℝ => -f x) 0)^2 = 4 := by
      have hder : deriv (fun x : ℝ => -f x) 0 = -deriv f 0 := by
        simp
      rw [hder]
      simpa using hf0
    have hnegpos : ∀ x : ℝ, 0 < (-f x) + iteratedDeriv 2 (fun x : ℝ => -f x) x := by
      intro x
      have hiter :
          iteratedDeriv 2 (fun x : ℝ => -f x) x = -iteratedDeriv 2 f x := by
        simpa using (iteratedDeriv_fun_neg (𝕜 := ℝ) (n := 2) (f := f) (a := x))
      have hxneg := hG_neg x
      dsimp [G] at hxneg
      rw [hiter]
      linarith
    exact putnam_1976_a6_positive_contra (fun x : ℝ => -f x) hnegdiff hnegbd hneg0 hnegpos
  · have hG_pos : ∀ x : ℝ, 0 < G x := by
      intro x
      by_contra hx
      have hx_nonpos : G x ≤ 0 := le_of_not_gt hx
      obtain ⟨y, hy⟩ :=
        intermediate_value_univ₂ (a := 0) (b := x) (f := fun _ : ℝ => (0 : ℝ)) (g := G)
          continuous_const hG_cont (le_of_lt hG0_pos) hx_nonpos
      exact hG_ne y (by simpa [G] using hy.symm)
    have hpos : ∀ x : ℝ, 0 < f x + iteratedDeriv 2 f x := by
      intro x
      simpa [G] using hG_pos x
    exact putnam_1976_a6_positive_contra f hfdiff hfbd hf0 hpos
