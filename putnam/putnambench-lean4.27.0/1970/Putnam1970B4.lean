import Mathlib

open Metric Set EuclideanGeometry Filter Topology

private lemma putnam_1970_b4_left_bound
    (x : ℝ → ℝ)
    (hdx : DifferentiableOn ℝ x (Set.Icc 0 1))
    (hdv : DifferentiableOn ℝ (deriv x) (Set.Icc 0 1))
    (hv0 : deriv x 0 = 0)
    (hsec : ∀ t ∈ Set.Icc 0 1, |deriv (deriv x) t| < (9 / 2 : ℝ)) :
    x (1 / 3) - x 0 < (1 / 4 : ℝ) := by
  let R : ℝ → ℝ := fun t ↦ x t - (9 / 4 : ℝ) * t ^ 2
  have hRcont : ContinuousOn R (Set.Icc 0 (1 / 3 : ℝ)) := by
    dsimp [R]
    refine (hdx.continuousOn.mono ?_).sub (by fun_prop)
    intro y hy
    exact ⟨hy.1, by linarith [hy.2]⟩
  have hRdiff : DifferentiableOn ℝ R (interior (Set.Icc 0 (1 / 3 : ℝ))) := by
    dsimp [R]
    refine (hdx.mono ?_).sub (by fun_prop)
    intro y hy
    have hyIoo : y ∈ Set.Ioo 0 (1 / 3 : ℝ) := by simpa [interior_Icc] using hy
    exact ⟨hyIoo.1.le, by linarith [hyIoo.2]⟩
  have hRderiv_neg : ∀ t ∈ interior (Set.Icc 0 (1 / 3 : ℝ)), deriv R t < 0 := by
    intro t ht
    have htIoo : t ∈ Set.Ioo 0 (1 / 3 : ℝ) := by simpa [interior_Icc] using ht
    have htpos : 0 < t := htIoo.1
    have htlt : t < (1 / 3 : ℝ) := htIoo.2
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 (1 : ℝ) := by
      intro y hy
      exact ⟨hy.1, by linarith [hy.2, htlt]⟩
    have hv_cont : ContinuousOn (deriv x) (Set.Icc 0 t) := hdv.continuousOn.mono hsub
    have hv_diff : DifferentiableOn ℝ (deriv x) (interior (Set.Icc 0 t)) := by
      exact hdv.mono (fun y hy ↦ hsub (interior_subset hy))
    have hsec_upper : ∀ y ∈ interior (Set.Icc 0 t), deriv (deriv x) y < (9 / 2 : ℝ) := by
      intro y hy
      exact (abs_lt.mp (hsec y (hsub (interior_subset hy)))).2
    have hmv := (convex_Icc (0 : ℝ) t).image_sub_lt_mul_sub_of_deriv_lt
      hv_cont hv_diff hsec_upper 0 ⟨le_rfl, htpos.le⟩ t ⟨htpos.le, le_rfl⟩ htpos
    have hvt : deriv x t < (9 / 2 : ℝ) * t := by
      have : deriv x t - deriv x 0 < (9 / 2 : ℝ) * (t - 0) := hmv
      nlinarith [hv0]
    have hx_at : DifferentiableAt ℝ x t := by
      apply hdx.differentiableAt
      rw [← mem_interior_iff_mem_nhds]
      simp [interior_Icc]
      constructor
      · linarith [htpos]
      · linarith [htlt]
    have hpoly : HasDerivAt (fun y : ℝ ↦ (9 / 4 : ℝ) * y ^ 2) ((9 / 2 : ℝ) * t) t := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_id t).pow 2
      convert hsq.const_mul (9 / 4 : ℝ) using 1
      · ring
    have hRderiv : deriv R t = deriv x t - (9 / 2 : ℝ) * t := by
      dsimp [R]
      exact (hx_at.hasDerivAt.sub hpoly).deriv
    rw [hRderiv]
    linarith
  have hRmv := (convex_Icc (0 : ℝ) (1 / 3 : ℝ)).image_sub_lt_mul_sub_of_deriv_lt
    hRcont hRdiff hRderiv_neg 0 ⟨le_rfl, by norm_num⟩
    (1 / 3 : ℝ) ⟨by norm_num, le_rfl⟩ (by norm_num)
  dsimp [R] at hRmv
  norm_num at hRmv ⊢
  linarith

private lemma putnam_1970_b4_middle_bound
    (x : ℝ → ℝ)
    (hdx : DifferentiableOn ℝ x (Set.Icc 0 1))
    (hs : ∀ t ∈ Set.Ioo 0 1, |deriv x t| ≤ (3 / 2 : ℝ)) :
    x (2 / 3) - x (1 / 3) ≤ (1 / 2 : ℝ) := by
  have hcont : ContinuousOn x (Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ)) := by
    refine hdx.continuousOn.mono ?_
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdiff : DifferentiableOn ℝ x (interior (Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ))) := by
    refine hdx.mono ?_
    intro y hy
    have hyIoo : y ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) := by simpa [interior_Icc] using hy
    exact ⟨by linarith [hyIoo.1], by linarith [hyIoo.2]⟩
  have hderiv_le :
      ∀ y ∈ interior (Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ)), deriv x y ≤ (3 / 2 : ℝ) := by
    intro y hy
    have hyIoo : y ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) := by simpa [interior_Icc] using hy
    have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hyIoo.1], by linarith [hyIoo.2]⟩
    exact (abs_le.mp (hs y hy01)).2
  have hmv := (convex_Icc (1 / 3 : ℝ) (2 / 3 : ℝ)).image_sub_le_mul_sub_of_deriv_le
    hcont hdiff hderiv_le (1 / 3 : ℝ) ⟨le_rfl, by norm_num⟩
    (2 / 3 : ℝ) ⟨by norm_num, le_rfl⟩ (by norm_num)
  norm_num at hmv ⊢
  exact hmv

private lemma putnam_1970_b4_right_bound
    (x : ℝ → ℝ)
    (hdx : DifferentiableOn ℝ x (Set.Icc 0 1))
    (hdv : DifferentiableOn ℝ (deriv x) (Set.Icc 0 1))
    (hv1 : deriv x 1 = 0)
    (hsec : ∀ t ∈ Set.Icc 0 1, |deriv (deriv x) t| < (9 / 2 : ℝ)) :
    x 1 - x (2 / 3) < (1 / 4 : ℝ) := by
  let R : ℝ → ℝ := fun t ↦ x t + (9 / 4 : ℝ) * (1 - t) ^ 2
  have hRcont : ContinuousOn R (Set.Icc (2 / 3 : ℝ) 1) := by
    dsimp [R]
    refine (hdx.continuousOn.mono ?_).add (by fun_prop)
    intro y hy
    exact ⟨by linarith [hy.1], hy.2⟩
  have hRdiff : DifferentiableOn ℝ R (interior (Set.Icc (2 / 3 : ℝ) 1)) := by
    dsimp [R]
    refine (hdx.mono ?_).add (by fun_prop)
    intro y hy
    have hyIoo : y ∈ Set.Ioo (2 / 3 : ℝ) 1 := by simpa [interior_Icc] using hy
    exact ⟨by linarith [hyIoo.1], hyIoo.2.le⟩
  have hRderiv_neg : ∀ t ∈ interior (Set.Icc (2 / 3 : ℝ) 1), deriv R t < 0 := by
    intro t ht
    have htIoo : t ∈ Set.Ioo (2 / 3 : ℝ) 1 := by simpa [interior_Icc] using ht
    have htgt : (2 / 3 : ℝ) < t := htIoo.1
    have htlt : t < 1 := htIoo.2
    have hsub : Set.Icc t 1 ⊆ Set.Icc 0 (1 : ℝ) := by
      intro y hy
      exact ⟨by linarith [hy.1, htgt], hy.2⟩
    have hv_cont : ContinuousOn (deriv x) (Set.Icc t 1) := hdv.continuousOn.mono hsub
    have hv_diff : DifferentiableOn ℝ (deriv x) (interior (Set.Icc t 1)) := by
      exact hdv.mono (fun y hy ↦ hsub (interior_subset hy))
    have hsec_lower : ∀ y ∈ interior (Set.Icc t 1), -(9 / 2 : ℝ) < deriv (deriv x) y := by
      intro y hy
      exact (abs_lt.mp (hsec y (hsub (interior_subset hy)))).1
    have hmv := (convex_Icc t (1 : ℝ)).mul_sub_lt_image_sub_of_lt_deriv
      hv_cont hv_diff hsec_lower t ⟨le_rfl, htlt.le⟩ 1 ⟨htlt.le, le_rfl⟩ htlt
    have hvt : deriv x t < (9 / 2 : ℝ) * (1 - t) := by
      have : -(9 / 2 : ℝ) * (1 - t) < deriv x 1 - deriv x t := hmv
      nlinarith [hv1]
    have hx_at : DifferentiableAt ℝ x t := by
      apply hdx.differentiableAt
      rw [← mem_interior_iff_mem_nhds]
      simp [interior_Icc]
      constructor
      · linarith [htgt]
      · linarith [htlt]
    have hpoly :
        HasDerivAt (fun y : ℝ ↦ (9 / 4 : ℝ) * (1 - y) ^ 2)
          (-(9 / 2 : ℝ) * (1 - t)) t := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) t := by
        simpa using (hasDerivAt_const (x := t) (c := (1 : ℝ))).sub (hasDerivAt_id t)
      have hsq : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (-2 * (1 - t)) t := by
        convert hlin.pow 2 using 1
        · ring
      convert hsq.const_mul (9 / 4 : ℝ) using 1
      · ring
    have hRderiv : deriv R t = deriv x t - (9 / 2 : ℝ) * (1 - t) := by
      dsimp [R]
      have h := (hx_at.hasDerivAt.add hpoly).deriv
      convert h using 1
      · ring
    rw [hRderiv]
    linarith
  have hRmv := (convex_Icc (2 / 3 : ℝ) 1).image_sub_lt_mul_sub_of_deriv_lt
    hRcont hRdiff hRderiv_neg (2 / 3 : ℝ) ⟨le_rfl, by norm_num⟩
    1 ⟨by norm_num, le_rfl⟩ (by norm_num)
  dsimp [R] at hRmv
  norm_num at hRmv ⊢
  linarith

/--
Let $x : \mathbb{R} \to \mathbb{R}$ be a twice differentiable function satisfying $x(1) - x(0) = 1$, $x'(0) = x'(1) = 0$, and $|x'(t)| \le \frac{3}{2}$ for all $t \in (0, 1)$. Prove that there exists some $t \in [0, 1]$ such that $|x''(t)| \ge \frac{9}{2}$.
-/
theorem putnam_1970_b4
(x : ℝ → ℝ)
(hdiff : DifferentiableOn ℝ x (Set.Icc 0 1) ∧ DifferentiableOn ℝ (deriv x) (Set.Icc 0 1))
(hx : x 1 - x 0 = 1)
(hv : deriv x 0 = 0 ∧ deriv x 1 = 0)
(hs : ∀ t ∈ Set.Ioo 0 1, |deriv x t| ≤ 3/2)
: ∃ t ∈ Set.Icc 0 1, |(deriv (deriv x)) t| ≥ 9/2 :=
by
  by_contra hnot
  rcases hdiff with ⟨hdx, hdv⟩
  rcases hv with ⟨hv0, hv1⟩
  have hsec_lt : ∀ t ∈ Set.Icc 0 1, |deriv (deriv x) t| < (9 / 2 : ℝ) := by
    intro t ht
    exact lt_of_not_ge (by
      intro hge
      exact hnot ⟨t, ht, hge⟩)
  have hleft : x (1 / 3) - x 0 < (1 / 4 : ℝ) :=
    putnam_1970_b4_left_bound x hdx hdv hv0 hsec_lt
  have hmiddle : x (2 / 3) - x (1 / 3) ≤ (1 / 2 : ℝ) :=
    putnam_1970_b4_middle_bound x hdx hs
  have hright : x 1 - x (2 / 3) < (1 / 4 : ℝ) :=
    putnam_1970_b4_right_bound x hdx hdv hv1 hsec_lt
  linarith
