import Mathlib

private theorem putnam_1962_a4_deriv_le_two_on_len_two
    (f : ℝ → ℝ) (u v x : ℝ)
    (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f))
    (hfabs : ∀ y ∈ Set.Icc u v, |f y| ≤ 1)
    (hsec : ∀ y ∈ Set.Icc u v, |deriv (deriv f) y| ≤ 1)
    (hux : u ≤ x) (hxv : x ≤ v) (huv : v - u = 2) :
    deriv f x ≤ 2 := by
  have huv_le : u ≤ v := le_trans hux hxv
  have hright_nonneg : 0 ≤ v - x := sub_nonneg.mpr hxv
  have hleft_nonneg : 0 ≤ x - u := sub_nonneg.mpr hux
  have hsum_len : (v - x) + (x - u) = 2 := by linarith
  have hderivLowerRight : ∀ t ∈ Set.Icc x v, deriv f x - (t - x) ≤ deriv f t := by
    intro t ht
    have hge : ∀ y ∈ interior (Set.Icc x v), (-1 : ℝ) ≤ deriv (deriv f) y := by
      intro y hy
      have hyIoo : y ∈ Set.Ioo x v := by simpa [interior_Icc] using hy
      have hyuv : y ∈ Set.Icc u v := ⟨le_trans hux hyIoo.1.le, hyIoo.2.le⟩
      exact (abs_le.mp (hsec y hyuv)).1
    have hmv := (convex_Icc x v).mul_sub_le_image_sub_of_le_deriv
      hdf.continuous.continuousOn hdf.differentiableOn hge
      x ⟨le_rfl, hxv⟩ t ht ht.1
    nlinarith
  let R : ℝ → ℝ := fun t => f t - (deriv f x * (t - x) - (t - x) ^ 2 / 2)
  have hRcont : ContinuousOn R (Set.Icc x v) := by
    have hc : Continuous R := by
      have hfc := hf.continuous
      dsimp only [R]
      fun_prop
    exact hc.continuousOn
  have hRdiff : DifferentiableOn ℝ R (interior (Set.Icc x v)) := by
    have hd : Differentiable ℝ R := by
      dsimp only [R]
      fun_prop
    exact hd.differentiableOn
  have hRderiv_nonneg : ∀ t ∈ interior (Set.Icc x v), (0 : ℝ) ≤ deriv R t := by
    intro t ht
    have hlow := hderivLowerRight t (interior_subset ht)
    have hpoly :
        HasDerivAt (fun y : ℝ => deriv f x * (y - x) - (y - x) ^ 2 / 2)
          (deriv f x - (t - x)) t := by
      have hlin : HasDerivAt (fun y : ℝ => y - x) 1 t := (hasDerivAt_id t).sub_const x
      have hterm1 : HasDerivAt (fun y : ℝ => deriv f x * (y - x)) (deriv f x) t := by
        simpa using hlin.const_mul (deriv f x)
      have hsq : HasDerivAt (fun y : ℝ => (y - x) ^ 2) (2 * (t - x)) t := by
        simpa using hlin.fun_pow 2
      have hterm2 : HasDerivAt (fun y : ℝ => (y - x) ^ 2 / 2) (t - x) t := by
        convert hsq.const_mul (1 / 2 : ℝ) using 1
        · ext y
          ring_nf
        · ring
      convert hterm1.sub hterm2 using 1
    have hRderiv : deriv R t = deriv f t - (deriv f x - (t - x)) :=
      ((hf t).hasDerivAt.sub hpoly).deriv
    rw [hRderiv]
    linarith
  have hRmv := (convex_Icc x v).mul_sub_le_image_sub_of_le_deriv
    hRcont hRdiff hRderiv_nonneg x ⟨le_rfl, hxv⟩ v ⟨hxv, le_rfl⟩ hxv
  have hright : deriv f x * (v - x) - (v - x) ^ 2 / 2 ≤ f v - f x := by
    dsimp [R] at hRmv
    nlinarith
  have hderivLowerLeft : ∀ t ∈ Set.Icc u x, deriv f x - (x - t) ≤ deriv f t := by
    intro t ht
    have hle : ∀ y ∈ interior (Set.Icc t x), deriv (deriv f) y ≤ (1 : ℝ) := by
      intro y hy
      have hyIoo : y ∈ Set.Ioo t x := by simpa [interior_Icc] using hy
      have hyuv : y ∈ Set.Icc u v := ⟨le_trans ht.1 hyIoo.1.le, le_trans hyIoo.2.le hxv⟩
      exact (abs_le.mp (hsec y hyuv)).2
    have hmv := (convex_Icc t x).image_sub_le_mul_sub_of_deriv_le
      hdf.continuous.continuousOn hdf.differentiableOn hle
      t ⟨le_rfl, ht.2⟩ x ⟨ht.2, le_rfl⟩ ht.2
    nlinarith
  let L : ℝ → ℝ := fun t => f t -
    (deriv f x * (t - u) - ((x - u) ^ 2 - (x - t) ^ 2) / 2)
  have hLcont : ContinuousOn L (Set.Icc u x) := by
    have hc : Continuous L := by
      have hfc := hf.continuous
      dsimp only [L]
      fun_prop
    exact hc.continuousOn
  have hLdiff : DifferentiableOn ℝ L (interior (Set.Icc u x)) := by
    have hd : Differentiable ℝ L := by
      dsimp only [L]
      fun_prop
    exact hd.differentiableOn
  have hLderiv_nonneg : ∀ t ∈ interior (Set.Icc u x), (0 : ℝ) ≤ deriv L t := by
    intro t ht
    have hlow := hderivLowerLeft t (interior_subset ht)
    have hpoly :
        HasDerivAt (fun y : ℝ =>
          deriv f x * (y - u) - ((x - u) ^ 2 - (x - y) ^ 2) / 2)
          (deriv f x - (x - t)) t := by
      have hlin : HasDerivAt (fun y : ℝ => y - u) 1 t := (hasDerivAt_id t).sub_const u
      have hterm1 : HasDerivAt (fun y : ℝ => deriv f x * (y - u)) (deriv f x) t := by
        simpa using hlin.const_mul (deriv f x)
      have hxmy : HasDerivAt (fun y : ℝ => x - y) (-1) t := by
        simpa using (hasDerivAt_const t (x : ℝ)).fun_sub (hasDerivAt_id t)
      have hsq : HasDerivAt (fun y : ℝ => (x - y) ^ 2) (-2 * (x - t)) t := by
        convert hxmy.fun_pow 2 using 1
        ring
      have hterm2 :
          HasDerivAt (fun y : ℝ => ((x - u) ^ 2 - (x - y) ^ 2) / 2) (x - t) t := by
        have hconst : HasDerivAt (fun _ : ℝ => (x - u) ^ 2) 0 t := hasDerivAt_const _ _
        convert (hconst.sub hsq).const_mul (1 / 2 : ℝ) using 1
        · ext y
          simp
          ring_nf
        · ring
      convert hterm1.sub hterm2 using 1
    have hLderiv : deriv L t = deriv f t - (deriv f x - (x - t)) :=
      ((hf t).hasDerivAt.sub hpoly).deriv
    rw [hLderiv]
    linarith
  have hLmv := (convex_Icc u x).mul_sub_le_image_sub_of_le_deriv
    hLcont hLdiff hLderiv_nonneg u ⟨le_rfl, hux⟩ x ⟨hux, le_rfl⟩ hux
  have hleft : deriv f x * (x - u) - (x - u) ^ 2 / 2 ≤ f x - f u := by
    dsimp [L] at hLmv
    nlinarith
  have hsum :
      deriv f x * (v - u) - ((v - x) ^ 2 + (x - u) ^ 2) / 2 ≤ f v - f u := by
    nlinarith
  have hfun_diff_le : f v - f u ≤ 2 := by
    have hvabs := hfabs v ⟨huv_le, le_rfl⟩
    have huabs := hfabs u ⟨le_rfl, huv_le⟩
    have hvle : f v ≤ 1 := (le_abs_self (f v)).trans hvabs
    have hule : -f u ≤ 1 := (neg_le_abs (f u)).trans huabs
    linarith
  have hsquares : ((v - x) ^ 2 + (x - u) ^ 2) / 2 ≤ 2 := by
    have hprod_nonneg : 0 ≤ (v - x) * (x - u) := mul_nonneg hright_nonneg hleft_nonneg
    nlinarith
  nlinarith

/--
Assume that $\lvert f(x) \rvert \le 1$ and $\lvert f''(x) \rvert \le 1$ for all $x$ on an interval of length at least 2. Show that $\lvert f'(x) \rvert \le 2$ on the interval.
-/
theorem putnam_1962_a4
(f : ℝ → ℝ)
(a b : ℝ)
(hdiff : Differentiable ℝ f ∧ (Differentiable ℝ (deriv f)))
(hfabs : ∀ x ∈ Set.Icc a b, |f x| ≤ 1)
(hfppabs : ∀ x ∈ Set.Icc a b, |(iteratedDeriv 2 f) x| ≤ 1)
(hlen2 : b - a ≥ 2)
: ∀ x ∈ Set.Icc a b, |(iteratedDeriv 1 f) x| ≤ 2 :=
by
  intro x hx
  let u : ℝ := max a (x - 2)
  let v : ℝ := u + 2
  have hf : Differentiable ℝ f := hdiff.1
  have hdf : Differentiable ℝ (deriv f) := hdiff.2
  have hux : u ≤ x := by
    dsimp [u]
    exact max_le hx.1 (by linarith)
  have hxv : x ≤ v := by
    dsimp [v, u]
    have h : x - 2 ≤ max a (x - 2) := le_max_right a (x - 2)
    linarith
  have huv : v - u = 2 := by
    dsimp [v]
    ring
  have ha_le_u : a ≤ u := by
    dsimp [u]
    exact le_max_left a (x - 2)
  have hv_le_b : v ≤ b := by
    have ha_le_bsub : a ≤ b - 2 := by linarith
    have hx_le_bsub : x - 2 ≤ b - 2 := by linarith [hx.2]
    have hu_le : u ≤ b - 2 := by
      dsimp [u]
      exact max_le ha_le_bsub hx_le_bsub
    dsimp [v]
    linarith
  have hsub : Set.Icc u v ⊆ Set.Icc a b := by
    intro y hy
    exact ⟨le_trans ha_le_u hy.1, le_trans hy.2 hv_le_b⟩
  have hfabs_uv : ∀ y ∈ Set.Icc u v, |f y| ≤ 1 := by
    intro y hy
    exact hfabs y (hsub hy)
  have hsec_uv : ∀ y ∈ Set.Icc u v, |deriv (deriv f) y| ≤ 1 := by
    intro y hy
    simpa [iteratedDeriv_succ] using hfppabs y (hsub hy)
  have hupper :=
    putnam_1962_a4_deriv_le_two_on_len_two f u v x hf hdf
      hfabs_uv hsec_uv hux hxv huv
  have hfabs_neg_uv : ∀ y ∈ Set.Icc u v, |(-f y)| ≤ 1 := by
    intro y hy
    simpa using hfabs_uv y hy
  have hsec_neg_uv :
      ∀ y ∈ Set.Icc u v, |deriv (deriv (fun y : ℝ => -f y)) y| ≤ 1 := by
    intro y hy
    simpa [deriv.fun_neg] using hsec_uv y hy
  have hupper_neg :=
    putnam_1962_a4_deriv_le_two_on_len_two (fun y : ℝ => -f y) u v x hf.neg
      (by simpa [deriv.fun_neg] using hdf.neg) hfabs_neg_uv hsec_neg_uv hux hxv huv
  have hlower : -2 ≤ deriv f x := by
    simpa [deriv.fun_neg] using (neg_le_neg hupper_neg)
  simpa [iteratedDeriv_succ] using (abs_le.mpr ⟨hlower, hupper⟩)
