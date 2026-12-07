import Mathlib

open Filter Topology Set

abbrev putnam_2010_b5_solution : Prop := False
-- False

private lemma putnam_2010_b5_exists_gt_of_eventual_deriv_ge
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) {a C M : ℝ}
    (hC : 0 < C) (hderiv : ∀ x, a ≤ x → C ≤ deriv g x) :
    ∃ y, a ≤ y ∧ M < g y := by
  let A : ℝ := (M - g a) / C
  let y : ℝ := a + max 0 (A + 1)
  have hy : a ≤ y := by
    dsimp [y]
    exact le_add_of_nonneg_right (le_max_left _ _)
  have hA_lt : A < y - a := by
    have hAmax : A < max 0 (A + 1) := by
      by_cases hle : A + 1 ≤ 0
      · have hAneg : A < 0 := by linarith
        exact hAneg.trans_le (le_max_left _ _)
      · have hlemax : A + 1 ≤ max 0 (A + 1) := le_max_right _ _
        linarith
    dsimp [y]
    linarith
  have hM_lt : M - g a < C * (y - a) := by
    rw [show M - g a = A * C by
      dsimp [A]
      field_simp [hC.ne']]
    have hmul := mul_lt_mul_of_pos_right hA_lt hC
    linarith
  have hmv := (convex_Ici a).mul_sub_le_image_sub_of_le_deriv
    hg.continuous.continuousOn hg.differentiableOn
    (fun x hx => hderiv x (by simpa using (interior_subset hx : x ∈ Ici a)))
    a (by simp) y (by simpa using hy) hy
  exact ⟨y, hy, by linarith⟩

private lemma putnam_2010_b5_no_solution
    (f : ℝ → ℝ) (hfmono : StrictMono f) (hfdiff : Differentiable ℝ f)
    (hderiv : ∀ x : ℝ, deriv f x = f (f x)) : False := by
  have hff_nonneg : ∀ x : ℝ, 0 ≤ f (f x) := by
    intro x
    rw [← hderiv x]
    exact hfmono.monotone.deriv_nonneg
  have hf0_pos : 0 < f 0 := by
    by_contra hnot
    have hf0_le : f 0 ≤ 0 := le_of_not_gt hnot
    rcases lt_or_eq_of_le hf0_le with hf0_lt | hf0_eq
    · have hlt : f (f 0) < f 0 := hfmono hf0_lt
      have hnonneg := hff_nonneg 0
      linarith
    · have hfneg : f (-1) < 0 := by
        have hlt : f (-1) < f 0 := hfmono (by norm_num)
        simpa [hf0_eq] using hlt
      have hlt : f (f (-1)) < f 0 := hfmono hfneg
      have hnonneg := hff_nonneg (-1)
      linarith
  let d : ℝ := f (f 0)
  have hd_pos : 0 < d := by
    dsimp [d]
    exact lt_trans hf0_pos (hfmono hf0_pos)
  have hderiv_ge_d : ∀ x : ℝ, 0 ≤ x → d ≤ deriv f x := by
    intro x hx
    rw [hderiv x]
    dsimp [d]
    exact hfmono.monotone (hfmono.monotone hx)
  obtain ⟨T, hT_nonneg, hT_gt_one⟩ :=
    putnam_2010_b5_exists_gt_of_eventual_deriv_ge hfdiff hd_pos hderiv_ge_d (M := 1)
  obtain ⟨X, hX_nonneg, hX_gt_T⟩ :=
    putnam_2010_b5_exists_gt_of_eventual_deriv_ge hfdiff hd_pos hderiv_ge_d (M := T)
  let e : ℝ := f T
  have he_gt_one : 1 < e := by
    dsimp [e]
    exact hT_gt_one
  have he_minus_pos : 0 < e - 1 := by linarith
  have hderiv_ge_e : ∀ x : ℝ, X ≤ x → e ≤ deriv f x := by
    intro x hx
    rw [hderiv x]
    dsimp [e]
    have hT_le_fx : T ≤ f x := by
      exact (le_of_lt hX_gt_T).trans (hfmono.monotone hx)
    exact hfmono.monotone hT_le_fx
  let p : ℝ → ℝ := fun x => f x - x
  have hpdiff : Differentiable ℝ p := by
    dsimp [p]
    exact hfdiff.sub differentiable_id
  have hpderiv_ge : ∀ x : ℝ, X ≤ x → e - 1 ≤ deriv p x := by
    intro x hx
    have hpderiv : deriv p x = deriv f x - 1 := by
      dsimp [p]
      exact ((hfdiff x).hasDerivAt.sub (hasDerivAt_id x)).deriv
    rw [hpderiv]
    linarith [hderiv_ge_e x hx]
  obtain ⟨R, hXR, hRdiff_pos⟩ :=
    putnam_2010_b5_exists_gt_of_eventual_deriv_ge hpdiff he_minus_pos hpderiv_ge (M := 0)
  have hR_nonneg : 0 ≤ R := le_trans hX_nonneg hXR
  have hR_lt_fR : R < f R := by
    dsimp [p] at hRdiff_pos
    linarith
  have hfx_gt_x : ∀ x : ℝ, R ≤ x → x < f x := by
    intro x hx
    have hmv := (convex_Ici R).mul_sub_le_image_sub_of_le_deriv
      hpdiff.continuous.continuousOn hpdiff.differentiableOn
      (fun t ht => by
        have htR : R ≤ t := by simpa using (interior_subset ht : t ∈ Ici R)
        exact hpderiv_ge t (le_trans hXR htR))
      R (by simp) x (by simpa using hx) hx
    dsimp [p] at hmv
    have hnonneg : 0 ≤ (e - 1) * (x - R) :=
      mul_nonneg he_minus_pos.le (sub_nonneg.mpr hx)
    linarith
  let K : ℝ := Real.exp (-R) * f R
  have hK_pos : 0 < K := by
    dsimp [K]
    exact mul_pos (Real.exp_pos _) (lt_of_le_of_lt hR_nonneg hR_lt_fR)
  let G : ℝ → ℝ := fun x => Real.exp (-x) * f x
  have hGdiff : Differentiable ℝ G := by
    dsimp [G]
    exact (Real.differentiable_exp.comp differentiable_id.neg).mul hfdiff
  have hGderiv : ∀ x : ℝ, deriv G x = Real.exp (-x) * (deriv f x - f x) := by
    intro x
    dsimp [G]
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
    have hmul := hexp.mul (hfdiff x).hasDerivAt
    convert hmul.deriv using 1
    ring
  have hGmono_lower : ∀ y : ℝ, R ≤ y → K ≤ G y := by
    intro y hy
    have hmv := (convex_Ici R).mul_sub_le_image_sub_of_le_deriv
      hGdiff.continuous.continuousOn hGdiff.differentiableOn
      (C := (0 : ℝ))
      (fun x hx => by
        have hxR : R ≤ x := by simpa using (interior_subset hx : x ∈ Ici R)
        rw [hGderiv x]
        have hdfx : f x ≤ deriv f x := by
          rw [hderiv x]
          exact (hfmono (hfx_gt_x x hxR)).le
        exact mul_nonneg (Real.exp_pos _).le
          (sub_nonneg.mpr hdfx))
      R (by simp) y (by simpa using hy) hy
    dsimp [K, G] at hmv
    linarith
  have hexp_lower : ∀ y : ℝ, R ≤ y → K * Real.exp y ≤ f y := by
    intro y hy
    have hGy := hGmono_lower y hy
    dsimp [G] at hGy
    have hmul := mul_le_mul_of_nonneg_right hGy (Real.exp_pos y).le
    have hsimp : (Real.exp (-y) * f y) * Real.exp y = f y := by
      rw [mul_assoc, mul_comm (f y) (Real.exp y), ← mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_mul]
    simpa [hsimp] using hmul
  let H : ℝ → ℝ := fun x => Real.exp (-(f x))
  have hHdiff : Differentiable ℝ H := by
    dsimp [H]
    exact Real.differentiable_exp.comp hfdiff.neg
  have hHderiv : ∀ x : ℝ, deriv H x = -deriv f x * Real.exp (-(f x)) := by
    intro x
    dsimp [H]
    have hneg : HasDerivAt (fun y : ℝ => -f y) (-deriv f x) x := (hfdiff x).hasDerivAt.neg
    have hcomp := (Real.hasDerivAt_exp (-(f x))).comp x hneg
    convert hcomp.deriv using 1 <;> first | rfl | ring
  have hHderiv_le : ∀ x ∈ interior (Ici R), deriv H x ≤ -K := by
    intro x hx
    have hxR : R ≤ x := by simpa using (interior_subset hx : x ∈ Ici R)
    have hfxR : R ≤ f x := le_trans hxR (le_of_lt (hfx_gt_x x hxR))
    have hlower := hexp_lower (f x) hfxR
    rw [hHderiv x, hderiv x]
    have hpos : 0 < Real.exp (-(f x)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hlower hpos.le
    have hsimp : (K * Real.exp (f x)) * Real.exp (-(f x)) = K := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hsimp] at hmul
    linarith
  let Y : ℝ := R + H R / K + 1
  have hRY : R ≤ Y := by
    dsimp [Y]
    have hHR_pos : 0 < H R := by
      dsimp [H]
      exact Real.exp_pos _
    have hdiv_nonneg : 0 ≤ H R / K := div_nonneg hHR_pos.le hK_pos.le
    linarith
  have hmvH := (convex_Ici R).image_sub_le_mul_sub_of_deriv_le
    hHdiff.continuous.continuousOn hHdiff.differentiableOn hHderiv_le
    R (by simp) Y (by simpa using hRY) hRY
  have hYneg : H Y < 0 := by
    have hK_ne : K ≠ 0 := hK_pos.ne'
    have hYsub : Y - R = H R / K + 1 := by
      dsimp [Y]
      ring
    have hrhs : -K * (Y - R) = -H R - K := by
      rw [hYsub]
      field_simp [hK_ne]
      ring
    have hle : H Y - H R ≤ -H R - K := by
      simpa [hrhs] using hmvH
    linarith [hK_pos]
  have hYpos : 0 < H Y := by
    dsimp [H]
    exact Real.exp_pos _
  linarith

/--
Is there a strictly increasing function $f: \mathbb{R} \to \mathbb{R}$ such that $f'(x) = f(f(x))$ for all $x$?
-/
theorem putnam_2010_b5 :
  (∃ f : ℝ → ℝ, StrictMono f ∧ Differentiable ℝ f ∧ (∀ x : ℝ, deriv f x = f (f x))) ↔ putnam_2010_b5_solution :=
by
  rw [putnam_2010_b5_solution]
  constructor
  · rintro ⟨f, hfmono, hfdiff, hderiv⟩
    exact putnam_2010_b5_no_solution f hfmono hfdiff hderiv
  · intro h
    cases h
