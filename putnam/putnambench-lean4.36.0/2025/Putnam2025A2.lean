import Mathlib

open Real Filter

open scoped Topology

noncomputable abbrev putnam_2025_a2_solution : ℝ × ℝ := (1 / π, 4 / π ^ 2)
-- (1 / π, 4 / π ^ 2)

private lemma putnam_2025_a2_sin_chord_pi_four {y : ℝ}
    (hy0 : 0 ≤ y) (hy : y ≤ π / 4) :
    (2 * √2 / π) * y ≤ sin y := by
  let u : ℝ := (4 / π) * y
  have hu0 : 0 ≤ u := by
    dsimp [u]
    positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    calc
      (4 / π) * y ≤ (4 / π) * (π / 4) := by gcongr
      _ = 1 := by field_simp [pi_ne_zero]
  have hsum : (1 - u) + u = 1 := by ring
  have hleft : (0 : ℝ) ∈ Set.Icc 0 π := by
    constructor <;> linarith [pi_pos]
  have hright : (π / 4 : ℝ) ∈ Set.Icc 0 π := by
    constructor <;> nlinarith [pi_pos]
  have hconc :=
    strictConcaveOn_sin_Icc.concaveOn.2 hleft hright (sub_nonneg.mpr hu1) hu0 hsum
  have huπ : u * (π / 4) = y := by
    dsimp [u]
    field_simp [pi_ne_zero]
  have hsimp :
      (1 - u) * sin 0 + u * sin (π / 4) ≤
        sin ((1 - u) * 0 + u * (π / 4)) := by
    simpa [smul_eq_mul] using hconc
  have hmain : u * (√2 / 2) ≤ sin y := by
    simpa [Real.sin_pi_div_four, huπ] using hsimp
  have hcoef : u * (√2 / 2) = (2 * √2 / π) * y := by
    dsimp [u]
    field_simp [pi_ne_zero]
    ring
  rwa [← hcoef]

private lemma putnam_2025_a2_cos_upper {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ π / 2) :
    cos t ≤ 1 - 4 / π ^ 2 * t ^ 2 := by
  have hy0 : 0 ≤ t / 2 := by positivity
  have hy : t / 2 ≤ π / 4 := by linarith
  have hch := putnam_2025_a2_sin_chord_pi_four hy0 hy
  have hch_nonneg : 0 ≤ (2 * √2 / π) * (t / 2) := by positivity
  have hsq := pow_le_pow_left₀ hch_nonneg hch 2
  have hsq' :
      2 * ((2 * √2 / π) * (t / 2)) ^ 2 ≤ 2 * sin (t / 2) ^ 2 := by
    nlinarith
  have hcoef : 2 * ((2 * √2 / π) * (t / 2)) ^ 2 = 4 / π ^ 2 * t ^ 2 := by
    have hsqrt : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [pi_ne_zero]
    rw [hsqrt]
    ring
  have hsin : 4 / π ^ 2 * t ^ 2 ≤ 2 * sin (t / 2) ^ 2 := by
    simpa [hcoef] using hsq'
  have hcos : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub (t / 2)]
    ring_nf
  rw [hcos]
  linarith

private lemma putnam_2025_a2_small_sine_lower {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y * (π - y) / π ≤ sin y := by
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · simp
  have hpoly : y * (π - y) / π ≤ y - y ^ 3 / 4 := by
    rw [← mul_le_mul_iff_right₀ pi_pos]
    field_simp [pi_pos.ne']
    have hnonneg : 0 ≤ y ^ 2 * (1 - π * y / 4) := by
      apply mul_nonneg (sq_nonneg y)
      have hpy : π * y ≤ 4 := by
        nlinarith [pi_lt_four, hy0, hy1]
      nlinarith
    nlinarith
  have h46 : y - y ^ 3 / 4 ≤ y - y ^ 3 / 6 := by
    have := pow_pos hypos 3
    linarith
  exact hpoly.trans (h46.trans (Real.sin_gt_sub_cube hypos).le)

private lemma putnam_2025_a2_cos_lower_target {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ π / 2) :
    π / 4 - t ^ 2 / π ≤ cos t := by
  by_cases ht1 : t ≤ 1
  · have htarget : π / 4 - t ^ 2 / π ≤ 1 - t ^ 2 / 2 := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (t - 1), ht0, ht1]
      have hpi : π ^ 2 - 2 * π - 4 ≤ 0 := by
        nlinarith [pi_lt_d2, pi_gt_three]
      have hpi2 : 0 ≤ 2 * π - 4 := by nlinarith [pi_gt_three]
      have ht2sub : t ^ 2 - 1 ≤ 0 := by nlinarith [ht2]
      have hprod : (2 * π - 4) * (t ^ 2 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpi2 ht2sub
      rw [← mul_le_mul_iff_right₀ pi_pos]
      field_simp [pi_pos.ne']
      nlinarith [hpi, hprod]
    exact htarget.trans Real.one_sub_sq_div_two_le_cos
  · let y : ℝ := π / 2 - t
    have hy0 : 0 ≤ y := by
      dsimp [y]
      linarith
    have hy1 : y ≤ 1 := by
      dsimp [y]
      nlinarith [pi_lt_four]
    have hsmall := putnam_2025_a2_small_sine_lower hy0 hy1
    have hcos : cos t = sin y := by
      dsimp [y]
      rw [← Real.sin_pi_div_two_sub]
    have htarget_eq : π / 4 - t ^ 2 / π = y * (π - y) / π := by
      dsimp [y]
      field_simp [pi_pos.ne']
      ring
    rw [hcos, htarget_eq]
    exact hsmall

private lemma putnam_2025_a2_sin_lower (x : ℝ) (hx : x ∈ Set.Icc 0 π) :
    (1 / π) * x * (π - x) ≤ sin x := by
  let t : ℝ := |x - π / 2|
  have ht0 : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht : t ≤ π / 2 := by
    dsimp [t]
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hcosineq := putnam_2025_a2_cos_lower_target ht0 ht
  have hsin_eq : sin x = cos t := by
    dsimp [t]
    rw [Real.cos_abs]
    rw [show x - π / 2 = -(π / 2 - x) by ring]
    rw [Real.cos_neg]
    rw [Real.cos_pi_div_two_sub]
  have htarget_eq : π / 4 - t ^ 2 / π = (1 / π) * x * (π - x) := by
    dsimp [t]
    rw [sq_abs]
    field_simp [pi_pos.ne']
    ring
  rw [← htarget_eq, hsin_eq]
  exact hcosineq

private lemma putnam_2025_a2_sin_upper (x : ℝ) (hx : x ∈ Set.Icc 0 π) :
    sin x ≤ (4 / π ^ 2) * x * (π - x) := by
  let t : ℝ := |x - π / 2|
  have ht0 : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht : t ≤ π / 2 := by
    dsimp [t]
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hcosineq := putnam_2025_a2_cos_upper ht0 ht
  have hsin_eq : sin x = cos t := by
    dsimp [t]
    rw [Real.cos_abs]
    rw [show x - π / 2 = -(π / 2 - x) by ring]
    rw [Real.cos_neg]
    rw [Real.cos_pi_div_two_sub]
  calc
    sin x = cos t := hsin_eq
    _ ≤ 1 - 4 / π ^ 2 * t ^ 2 := hcosineq
    _ = (4 / π ^ 2) * x * (π - x) := by
      dsimp [t]
      rw [sq_abs]
      field_simp [pi_ne_zero]
      ring_nf

private lemma putnam_2025_a2_ratio_tendsto :
    Tendsto (fun x : ℝ => sin x / (x * (π - x)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / π)) := by
  have hsinc : Tendsto Real.sinc (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using
      (Real.continuous_sinc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  have hden : Tendsto (fun x : ℝ => π - x) (𝓝[>] (0 : ℝ)) (𝓝 π) := by
    simpa using
      (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun x : ℝ => π - x) (𝓝[>] (0 : ℝ)) (𝓝 (π - 0)))
  have hquot :
      Tendsto (fun x : ℝ => Real.sinc x / (π - x))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / π)) := by
    have h : Tendsto (fun x : ℝ => Real.sinc x / (π - x)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / π)) :=
      hsinc.div hden pi_ne_zero
    exact h
  refine hquot.congr' ?_
  exact eventually_nhdsWithin_of_forall fun x hx => by
    have hxne : x ≠ 0 := ne_of_gt hx
    change Real.sinc x / (π - x) = sin x / (x * (π - x))
    rw [Real.sinc_of_ne_zero hxne]
    field_simp [hxne]

private lemma putnam_2025_a2_A_bound {a' : ℝ}
    (ha' : ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x) :
    a' ≤ 1 / π := by
  have hevent : ∀ᶠ x in 𝓝[>] (0 : ℝ), a' ≤ sin x / (x * (π - x)) := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds pi_pos)] with x hx0 hxπ
    have hprod : 0 < x * (π - x) := mul_pos hx0 (sub_pos.mpr hxπ)
    rw [le_div_iff₀ hprod]
    simpa [mul_assoc] using ha' x ⟨hx0.le, hxπ.le⟩
  exact le_of_tendsto_of_tendsto tendsto_const_nhds putnam_2025_a2_ratio_tendsto hevent

private lemma putnam_2025_a2_B_bound {b' : ℝ}
    (hb' : ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)) :
    4 / π ^ 2 ≤ b' := by
  have hxmem : (π / 2 : ℝ) ∈ Set.Icc 0 π := by
    constructor <;> nlinarith [pi_pos]
  have h := hb' (π / 2) hxmem
  have hc : 0 < (π / 2) * (π - π / 2) := by
    apply mul_pos <;> nlinarith [pi_pos]
  have hdiv : 1 / ((π / 2) * (π - π / 2)) ≤ b' := by
    rw [div_le_iff₀ hc]
    simpa [Real.sin_pi_div_two, mul_assoc] using h
  have hcoef : 1 / ((π / 2) * (π - π / 2)) = 4 / π ^ 2 := by
    field_simp [pi_ne_zero]
    ring
  rwa [← hcoef]

private lemma putnam_2025_a2_isGreatest :
    IsGreatest {a' : ℝ | ∀ x ∈ Set.Icc 0 π,
      a' * x * (π - x) ≤ sin x} (1 / π) := by
  exact ⟨putnam_2025_a2_sin_lower, fun _ ha' => putnam_2025_a2_A_bound ha'⟩

private lemma putnam_2025_a2_isLeast :
    IsLeast {b' : ℝ | ∀ x ∈ Set.Icc 0 π,
      sin x ≤ b' * x * (π - x)} (4 / π ^ 2) := by
  exact ⟨putnam_2025_a2_sin_upper, fun _ hb' => putnam_2025_a2_B_bound hb'⟩

/--
Find the largest real number $a$ and the smallest real number $b$ such that
$$ax(\pi - x) \le \sin x \le bx(\pi - x)$$
for all $x$ in the interval $[0, \pi]$.
-/
theorem putnam_2025_a2 (a b : ℝ) :
  ((a, b) = putnam_2025_a2_solution) ↔
  (IsGreatest {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} a ∧
   IsLeast {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} b) :=
by
  constructor
  · intro h
    cases h
    exact ⟨putnam_2025_a2_isGreatest, putnam_2025_a2_isLeast⟩
  · intro h
    have ha : a = 1 / π := h.1.unique putnam_2025_a2_isGreatest
    have hb : b = 4 / π ^ 2 := h.2.unique putnam_2025_a2_isLeast
    rw [putnam_2025_a2_solution, ha, hb]
