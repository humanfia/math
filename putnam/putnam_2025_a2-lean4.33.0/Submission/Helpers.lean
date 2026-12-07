import Mathlib

open Real

namespace Submission.Helpers

/-- Auxiliary: for `u ∈ [0, π / 2]` we have `π / 4 - u ^ 2 / π ≤ cos u`. -/
theorem pi_div_four_sub_sq_div_pi_le_cos (u : ℝ) (hu : u ∈ Set.Icc 0 (π / 2)) :
    π / 4 - u ^ 2 / π ≤ cos u := by
  have hanti : AntitoneOn (fun v : ℝ => cos v + v ^ 2 / π) (Set.Icc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2)) ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro v hv
      rw [interior_Icc] at hv
      have hderiv : deriv (fun w : ℝ => cos w + w ^ 2 / π) v = -sin v + 2 * v / π := by
        have h2 : HasDerivAt (fun w : ℝ => w ^ 2 / π) (2 * v / π) v := by
          simpa using (hasDerivAt_pow 2 v).div_const π
        have h6 := (Real.hasDerivAt_cos v).add h2
        rw [show deriv (fun w : ℝ => cos w + w ^ 2 / π) v
              = deriv ((fun w : ℝ => cos w) + fun w : ℝ => w ^ 2 / π) v from rfl]
        rw [h6.deriv]
      rw [hderiv]
      rw [show 2 * v / π = 2 / π * v by ring]
      have hj := Real.mul_le_sin hv.1.le hv.2.le
      linarith
  have hmem : π / 2 ∈ Set.Icc (0 : ℝ) (π / 2) := ⟨by linarith [Real.pi_pos], le_rfl⟩
  have h := hanti hu hmem hu.2
  have hval : cos (π / 2) + (π / 2) ^ 2 / π = π / 4 := by
    rw [Real.cos_pi_div_two]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  linarith

/-- `1 / π * x * (π - x) ≤ sin x` for `x ∈ [0, π]`. -/
theorem one_div_pi_mul_self_mul_sub_le_sin (x : ℝ) (hx : x ∈ Set.Icc 0 π) :
    1 / π * x * (π - x) ≤ sin x := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have key : ∀ y ∈ Set.Icc (0 : ℝ) (π / 2), 1 / π * y * (π - y) ≤ sin y := by
    intro y hy
    have hu : π / 2 - y ∈ Set.Icc (0 : ℝ) (π / 2) :=
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := pi_div_four_sub_sq_div_pi_le_cos (π / 2 - y) hu
    rw [Real.cos_pi_div_two_sub] at h
    have halg : 1 / π * y * (π - y) = π / 4 - (π / 2 - y) ^ 2 / π := by
      field_simp
      ring
    linarith
  rcases le_or_gt x (π / 2) with h | h
  · exact key x ⟨hx.1, h⟩
  · have h2 : π - x ∈ Set.Icc (0 : ℝ) (π / 2) := ⟨by linarith [hx.2], by linarith⟩
    have h3 := key (π - x) h2
    rw [Real.sin_pi_sub] at h3
    convert h3 using 1
    ring

/-- Chord bound: `2 * √2 / π * s ≤ sin s` for `s ∈ [0, π / 4]`. -/
theorem two_mul_sqrt_two_div_pi_mul_le_sin (s : ℝ) (hs : s ∈ Set.Icc 0 (π / 4)) :
    2 * Real.sqrt 2 / π * s ≤ sin s := by
  rcases hs.1.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · have hc : ConcaveOn ℝ (Set.Icc 0 π) (fun y : ℝ => sin y) :=
      strictConcaveOn_sin_Icc.concaveOn
    have hanti : AntitoneOn (slope (fun y : ℝ => sin y) 0) {y ∈ Set.Icc (0 : ℝ) π | 0 < y} :=
      hc.antitoneOn_slope_gt (x := 0) ⟨le_rfl, Real.pi_pos.le⟩
    have hs_mem : s ∈ {y ∈ Set.Icc (0 : ℝ) π | 0 < y} :=
      ⟨⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩, hpos⟩
    have hq_mem : π / 4 ∈ {y ∈ Set.Icc (0 : ℝ) π | 0 < y} :=
      ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by linarith [Real.pi_pos]⟩
    have hle := hanti hs_mem hq_mem hs.2
    have h1 : slope (fun y : ℝ => sin y) 0 (π / 4) = 2 * Real.sqrt 2 / π := by
      rw [slope_def_field]
      simp only [Real.sin_zero, sub_zero]
      rw [Real.sin_pi_div_four]
      have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    have h2 : slope (fun y : ℝ => sin y) 0 s = sin s / s := by
      rw [slope_def_field]
      simp only [Real.sin_zero, sub_zero]
    rw [h1, h2] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hs.1
    rwa [div_mul_cancel₀ _ hpos.ne'] at hmul

/-- `cos u ≤ 1 - 4 * u ^ 2 / π ^ 2` for `u ∈ [0, π / 2]`. -/
theorem cos_le_one_sub_four_mul_sq_div_pi_sq (u : ℝ) (hu : u ∈ Set.Icc 0 (π / 2)) :
    cos u ≤ 1 - 4 * u ^ 2 / π ^ 2 := by
  have hs : u / 2 ∈ Set.Icc (0 : ℝ) (π / 4) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hchord := two_mul_sqrt_two_div_pi_mul_le_sin (u / 2) hs
  have hnn : 0 ≤ 2 * Real.sqrt 2 / π * (u / 2) :=
    mul_nonneg (div_nonneg (by positivity) Real.pi_pos.le) (by linarith [hu.1])
  have hsq := pow_le_pow_left₀ hnn hchord 2
  have hsimp : (2 * Real.sqrt 2 / π * (u / 2)) ^ 2 = 2 * u ^ 2 / π ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp
    nlinarith [h2]
  rw [hsimp] at hsq
  have hcos : cos u = 1 - 2 * sin (u / 2) ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (u / 2)
    rwa [show 2 * (u / 2) = u by ring] at h
  rw [hcos]
  have h2 : 4 * u ^ 2 / π ^ 2 = 2 * (2 * u ^ 2 / π ^ 2) := by ring
  linarith [hsq, h2]

/-- `sin x ≤ 4 / π ^ 2 * x * (π - x)` for `x ∈ [0, π]`. -/
theorem sin_le_four_div_pi_sq_mul (x : ℝ) (hx : x ∈ Set.Icc 0 π) :
    sin x ≤ 4 / π ^ 2 * x * (π - x) := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hu : |x - π / 2| ∈ Set.Icc (0 : ℝ) (π / 2) := by
    refine ⟨abs_nonneg _, ?_⟩
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have h := cos_le_one_sub_four_mul_sq_div_pi_sq |x - π / 2| hu
  rw [Real.cos_abs, Real.cos_sub_pi_div_two, sq_abs] at h
  have halg : 1 - 4 * (x - π / 2) ^ 2 / π ^ 2 = 4 / π ^ 2 * x * (π - x) := by
    field_simp
    ring
  linarith

/-- If `a * x * (π - x) ≤ sin x` on `[0, π]`, then `a ≤ 1 / π`. -/
theorem le_one_div_pi_of_forall (a : ℝ)
    (h : ∀ x ∈ Set.Icc 0 π, a * x * (π - x) ≤ sin x) : a ≤ 1 / π := by
  by_contra hc
  have hc' : 1 / π < a := not_le.mp hc
  have ha : 0 < a := lt_trans (by positivity) hc'
  have hapi : 1 < a * π := by
    have h' := mul_lt_mul_of_pos_right hc' Real.pi_pos
    rwa [one_div_mul_cancel Real.pi_ne_zero] at h'
  set x := min (π / 2) ((a * π - 1) / (2 * a)) with hxdef
  have hxpos : 0 < x := by
    rw [hxdef]
    exact lt_min (by linarith [Real.pi_pos]) (div_pos (by linarith) (by positivity))
  have hxle1 : x ≤ π / 2 := by rw [hxdef]; exact min_le_left _ _
  have hxle2 : x ≤ (a * π - 1) / (2 * a) := by rw [hxdef]; exact min_le_right _ _
  have hxmem : x ∈ Set.Icc 0 π := ⟨hxpos.le, by linarith [Real.pi_pos]⟩
  have hkey : 1 < a * (π - x) := by
    have h1 : a * x ≤ (a * π - 1) / 2 := by
      have h2 := mul_le_mul_of_nonneg_left hxle2 ha.le
      have h3 : a * ((a * π - 1) / (2 * a)) = (a * π - 1) / 2 := by
        field_simp
      linarith
    nlinarith [h1, hapi]
  have hcon := h x hxmem
  have hsin := Real.sin_lt hxpos
  nlinarith [hkey, hcon, hsin, hxpos]

/-- If `sin x ≤ b * x * (π - x)` on `[0, π]`, then `4 / π ^ 2 ≤ b`. -/
theorem four_div_pi_sq_le_of_forall (b : ℝ)
    (h : ∀ x ∈ Set.Icc 0 π, sin x ≤ b * x * (π - x)) : 4 / π ^ 2 ≤ b := by
  have hmem : π / 2 ∈ Set.Icc (0 : ℝ) π :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hπ := h (π / 2) hmem
  rw [Real.sin_pi_div_two] at hπ
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < π ^ 2)]
  nlinarith [hπ]

end Submission.Helpers
