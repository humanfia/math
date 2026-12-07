import Submission.Obl.attachment_periodic_access_height.ArgIncrement

/-!
# The winding number jumps across an analytic arc

For the JCT-free argument increments of `ArgIncrement.lean`:

* `exp_pincr`: `exp (pincr g x) = (g 1 - x) / (g 0 - x)`;
* `chain_mem_int`: a closed chain has increment in `2πiℤ`;
* `pincr_arc_eq`: the increment of a short analytic arc `s ↦ φ (t₀ + δ (2s - 1))` around `φ w`, `w`
  off the real line, is `log (t₀ + δ - w) - log (t₀ - δ - w)` plus a term continuous in `w`;
* `chain_jump`: across the arc, the chain increment at `φ (t₀ + iε)` exceeds the one at `φ (t₀ - iε)`
  by `2πi` for small `ε`.
-/

open Complex Set Filter Topology Metric
open scoped Real

namespace Submission.Obl.attachment_periodic_access_height

theorem exp_pincr {g : ℝ → ℂ} {x : ℂ} (hg : Continuous g) (hx : ∀ t, g t ≠ x) :
    exp (pincr g x) = (g 1 - x) / (g 0 - x) := by
  obtain ⟨L, hLc, hLe'⟩ :=
    exists_log_lift (hg.sub continuous_const) (fun t => sub_ne_zero.mpr (hx t))
  have hLe : ∀ t, exp (L t) = g t - x := hLe'
  rw [pincr_eq hg hx hLc hLe, Complex.exp_sub, hLe, hLe]

theorem chain_mem_int {g₁ g₂ g₃ : ℝ → ℂ} (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (h₃ : Continuous g₃) (e₁₂ : g₁ 1 = g₂ 0) (e₂₃ : g₂ 1 = g₃ 1) (e₃₁ : g₃ 0 = g₁ 0) {x : ℂ}
    (hx₁ : ∀ t, g₁ t ≠ x) (hx₂ : ∀ t, g₂ t ≠ x) (hx₃ : ∀ t, g₃ t ≠ x) :
    ∃ n : ℤ, chain g₁ g₂ g₃ x = n * (2 * π * I) := by
  have hne : ∀ {g : ℝ → ℂ}, (∀ t, g t ≠ x) → ∀ t, g t - x ≠ 0 := fun h t => sub_ne_zero.mpr (h t)
  have hexp : exp (chain g₁ g₂ g₃ x) = 1 := by
    unfold chain
    rw [Complex.exp_sub, Complex.exp_add, exp_pincr h₁ hx₁, exp_pincr h₂ hx₂, exp_pincr h₃ hx₃,
      ← e₁₂, e₂₃, e₃₁]
    have a := hne hx₁ 0
    have b := hne hx₁ 1
    have d := hne hx₃ 1
    field_simp
  exact Complex.exp_eq_one_iff.mp hexp

/-- The parameter of the arc: `t₀ + δ (2 s - 1)` for `s ∈ [0, 1]`, constant outside. -/
noncomputable def arcParam (t₀ δ s : ℝ) : ℝ := t₀ + δ * (2 * max 0 (min 1 s) - 1)

lemma continuous_arcParam (t₀ δ : ℝ) : Continuous (arcParam t₀ δ) := by
  unfold arcParam
  fun_prop

lemma arcParam_mem {t₀ δ : ℝ} (hδ : 0 ≤ δ) (s : ℝ) :
    t₀ - δ ≤ arcParam t₀ δ s ∧ arcParam t₀ δ s ≤ t₀ + δ := by
  unfold arcParam
  have h1 : 0 ≤ max 0 (min 1 s) := le_max_left _ _
  have h2 : max 0 (min 1 s) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  constructor <;> nlinarith

lemma arcParam_zero (t₀ δ : ℝ) : arcParam t₀ δ 0 = t₀ - δ := by
  unfold arcParam; norm_num; ring

lemma arcParam_one (t₀ δ : ℝ) : arcParam t₀ δ 1 = t₀ + δ := by
  unfold arcParam; norm_num

/-- The short analytic arc `s ↦ φ (t₀ + δ (2 s - 1))`. -/
noncomputable def arcPath (φ : ℂ → ℂ) (t₀ δ : ℝ) (s : ℝ) : ℂ := φ (arcParam t₀ δ s)

/-- The difference quotient. -/
noncomputable def dquot (φ : ℂ → ℂ) (σ w : ℂ) : ℂ := (φ σ - φ w) / (σ - w)

/-- The difference quotient stays near the derivative where the derivative does. -/
lemma norm_dquot_sub_le {φ : ℂ → ℂ} {B : Set ℂ} (hB : Convex ℝ B) (hBo : IsOpen B)
    (hφd : DifferentiableOn ℂ φ B) {a : ℂ} {C : ℝ} (hC : ∀ ξ ∈ B, ‖deriv φ ξ - a‖ ≤ C)
    {σ w : ℂ} (hσ : σ ∈ B) (hw : w ∈ B) (hσw : σ ≠ w) : ‖dquot φ σ w - a‖ ≤ C := by
  have hψd : ∀ ξ ∈ B, DifferentiableAt ℂ (fun ξ => φ ξ - a * ξ) ξ := fun ξ hξ =>
    ((hφd ξ hξ).differentiableAt (hBo.mem_nhds hξ)).sub (differentiableAt_id.const_mul a)
  have hψder : ∀ ξ ∈ B, ‖deriv (fun ξ => φ ξ - a * ξ) ξ‖ ≤ C := by
    intro ξ hξ
    have h1 : HasDerivAt (fun ξ => φ ξ - a * ξ) (deriv φ ξ - a * 1) ξ :=
      ((hφd ξ hξ).differentiableAt (hBo.mem_nhds hξ)).hasDerivAt.sub
        ((hasDerivAt_id ξ).const_mul a)
    rw [h1.deriv, mul_one]
    exact hC ξ hξ
  have hmv := hB.norm_image_sub_le_of_norm_deriv_le hψd hψder hw hσ
  have hne : σ - w ≠ 0 := sub_ne_zero.mpr hσw
  have e : dquot φ σ w - a = ((φ σ - a * σ) - (φ w - a * w)) / (σ - w) := by
    unfold dquot
    field_simp
    ring
  rw [e, norm_div]
  rw [div_le_iff₀ (norm_pos_iff.mpr hne)]
  exact hmv

/-- **The increment of a short analytic arc.** -/
theorem pincr_arc_eq {φ : ℂ → ℂ} {t₀ r δ : ℝ} {a w : ℂ}
    (hφd : DifferentiableOn ℂ φ (ball (t₀ : ℂ) r)) (hφi : InjOn φ (ball (t₀ : ℂ) r))
    (ha : a ≠ 0) (hder : ∀ ξ ∈ ball (t₀ : ℂ) r, ‖deriv φ ξ - a‖ ≤ ‖a‖ / 2)
    (hδ : 0 < δ) (hδr : δ < r) (hw : w ∈ ball (t₀ : ℂ) r) (hwim : w.im ≠ 0) :
    pincr (arcPath φ t₀ δ) (φ w) =
      (log (((t₀ + δ : ℝ) : ℂ) - w) - log (((t₀ - δ : ℝ) : ℂ) - w)) +
        (log (dquot φ ((t₀ + δ : ℝ) : ℂ) w / a) - log (dquot φ ((t₀ - δ : ℝ) : ℂ) w / a)) := by
  have hBc : Convex ℝ (ball (t₀ : ℂ) r) := convex_ball _ _
  have hBo : IsOpen (ball (t₀ : ℂ) r) := isOpen_ball
  set σ : ℝ → ℂ := fun s => ((arcParam t₀ δ s : ℝ) : ℂ) with hσ
  have hσc : Continuous σ := Complex.continuous_ofReal.comp (continuous_arcParam t₀ δ)
  have hσB : ∀ s, σ s ∈ ball (t₀ : ℂ) r := by
    intro s
    obtain ⟨h1, h2⟩ := arcParam_mem hδ.le (t₀ := t₀) s
    rw [mem_ball, dist_eq_norm, hσ]
    simp only
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hσw : ∀ s, σ s ≠ w := by
    intro s h
    apply hwim
    rw [← h, hσ]
    simp
  have hslit1 : ∀ s, σ s - w ∈ slitPlane := by
    intro s
    apply Complex.mem_slitPlane_iff.mpr
    right
    simp [hσ, Complex.sub_im]
    exact hwim
  have hQ : ∀ s, ‖dquot φ (σ s) w / a - 1‖ ≤ 1 / 2 := by
    intro s
    have h1 := norm_dquot_sub_le hBc hBo hφd hder (hσB s) hw (hσw s)
    have e : dquot φ (σ s) w / a - 1 = (dquot φ (σ s) w - a) / a := by field_simp
    rw [e, norm_div, div_le_iff₀ (norm_pos_iff.mpr ha)]
    linarith
  have hslit2 : ∀ s, dquot φ (σ s) w / a ∈ slitPlane := fun s =>
    mem_slitPlane_of_norm_sub_one_lt (lt_of_le_of_lt (hQ s) (by norm_num))
  have hφc : ContinuousOn φ (ball (t₀ : ℂ) r) := hφd.continuousOn
  have hdqc : Continuous fun s => dquot φ (σ s) w := by
    unfold dquot
    apply Continuous.div _ (hσc.sub continuous_const) (fun s => sub_ne_zero.mpr (hσw s))
    exact (hφc.comp_continuous hσc hσB).sub continuous_const
  set L : ℝ → ℂ := fun s => log (σ s - w) + log (dquot φ (σ s) w / a) + log a with hL
  have hLc : Continuous L := by
    apply Continuous.add _ continuous_const
    apply Continuous.add
    · exact (hσc.sub continuous_const).clog hslit1
    · exact (hdqc.div_const a).clog hslit2
  have hLe : ∀ s, exp (L s) = arcPath φ t₀ δ s - φ w := by
    intro s
    rw [hL]
    simp only
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (hslit1 s)),
      Complex.exp_log (slitPlane_ne_zero (hslit2 s)), Complex.exp_log ha]
    unfold dquot arcPath
    have hne : σ s - w ≠ 0 := sub_ne_zero.mpr (hσw s)
    field_simp
    rfl
  have hx : ∀ s, arcPath φ t₀ δ s ≠ φ w := by
    intro s h
    exact hσw s (hφi (hσB s) hw h)
  have harc : Continuous (arcPath φ t₀ δ) := hφc.comp_continuous hσc hσB
  rw [pincr_eq harc hx hLc hLe, hL]
  simp only [hσ, arcParam_one, arcParam_zero]
  ring

lemma tendsto_right_of_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  (hf.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The logarithmic part of the jump: `2πi` in the limit. -/
lemma tendsto_log_jump {t₀ δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ =>
      (log (((t₀ + δ : ℝ) : ℂ) - (t₀ + ε * I)) - log (((t₀ - δ : ℝ) : ℂ) - (t₀ + ε * I))) -
      (log (((t₀ + δ : ℝ) : ℂ) - (t₀ - ε * I)) - log (((t₀ - δ : ℝ) : ℂ) - (t₀ - ε * I))))
      (𝓝[>] 0) (𝓝 (2 * π * I)) := by
  have e1 : ∀ ε : ℝ, ((t₀ + δ : ℝ) : ℂ) - (t₀ + ε * I) = (δ : ℂ) - ε * I := by
    intro ε; push_cast; ring
  have e2 : ∀ ε : ℝ, ((t₀ - δ : ℝ) : ℂ) - (t₀ + ε * I) = (-δ : ℂ) - ε * I := by
    intro ε; push_cast; ring
  have e3 : ∀ ε : ℝ, ((t₀ + δ : ℝ) : ℂ) - (t₀ - ε * I) = (δ : ℂ) + ε * I := by
    intro ε; push_cast; ring
  have e4 : ∀ ε : ℝ, ((t₀ - δ : ℝ) : ℂ) - (t₀ - ε * I) = (-δ : ℂ) + ε * I := by
    intro ε; push_cast; ring
  simp_rw [e1, e2, e3, e4]
  have hc : Continuous fun ε : ℝ => (ε : ℂ) * I := Complex.continuous_ofReal.mul continuous_const
  -- the four limits
  have hδslit : (δ : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.mpr hδ
  have l1 : Tendsto (fun ε : ℝ => log ((δ : ℂ) - ε * I)) (𝓝[>] 0) (𝓝 (log δ)) := by
    have h : Tendsto (fun ε : ℝ => (δ : ℂ) - ε * I) (𝓝[>] 0) (𝓝 (δ : ℂ)) := by
      have := tendsto_right_of_continuous (f := fun ε : ℝ => (δ : ℂ) - ε * I)
        (continuous_const.sub hc)
      simpa using this
    exact (continuousAt_clog hδslit).tendsto.comp h
  have l3 : Tendsto (fun ε : ℝ => log ((δ : ℂ) + ε * I)) (𝓝[>] 0) (𝓝 (log δ)) := by
    have h : Tendsto (fun ε : ℝ => (δ : ℂ) + ε * I) (𝓝[>] 0) (𝓝 (δ : ℂ)) := by
      have := tendsto_right_of_continuous (f := fun ε : ℝ => (δ : ℂ) + ε * I)
        (continuous_const.add hc)
      simpa using this
    exact (continuousAt_clog hδslit).tendsto.comp h
  have hre : ((-δ : ℝ) : ℂ).re < 0 := by simp; linarith
  have him : ((-δ : ℝ) : ℂ).im = 0 := by simp
  have l2 : Tendsto (fun ε : ℝ => log ((-δ : ℂ) - ε * I)) (𝓝[>] 0)
      (𝓝 (Real.log ‖((-δ : ℝ) : ℂ)‖ - π * I)) := by
    apply (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have := tendsto_right_of_continuous (f := fun ε : ℝ => (-δ : ℂ) - ε * I)
        (continuous_const.sub hc)
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show ((-δ : ℂ) - ε * I).im < 0
      simp
      exact hε
  have l4 : Tendsto (fun ε : ℝ => log ((-δ : ℂ) + ε * I)) (𝓝[>] 0)
      (𝓝 (Real.log ‖((-δ : ℝ) : ℂ)‖ + π * I)) := by
    apply (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have := tendsto_right_of_continuous (f := fun ε : ℝ => (-δ : ℂ) + ε * I)
        (continuous_const.add hc)
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show 0 ≤ ((-δ : ℂ) + ε * I).im
      simp
      exact le_of_lt hε
  have := (l1.sub l2).sub (l3.sub l4)
  convert this using 2
  ring

/-- **The winding number jumps by `2πi` across an analytic arc.** -/
theorem chain_jump {φ : ℂ → ℂ} {t₀ r : ℝ} (hr : 0 < r)
    (hφd : DifferentiableOn ℂ φ (ball (t₀ : ℂ) r)) (hφi : InjOn φ (ball (t₀ : ℂ) r))
    (ha : deriv φ t₀ ≠ 0) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ g₂ : ℝ → ℂ, Continuous g₂ →
      g₂ 0 = φ ((t₀ + δ : ℝ) : ℂ) → g₂ 1 = φ ((t₀ - δ : ℝ) : ℂ) →
      ∀ ρ : ℝ, 0 < ρ → (∀ t, ρ ≤ ‖g₂ t - φ t₀‖) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        chain (arcPath φ t₀ δ) g₂ (fun _ => φ ((t₀ - δ : ℝ) : ℂ)) (φ (t₀ + (ε : ℂ) * I)) -
          chain (arcPath φ t₀ δ) g₂ (fun _ => φ ((t₀ - δ : ℝ) : ℂ)) (φ (t₀ - (ε : ℂ) * I)) =
            2 * π * I := by
  set a := deriv φ t₀ with hadef
  have hBo : IsOpen (ball (t₀ : ℂ) r) := isOpen_ball
  have ht₀B : (t₀ : ℂ) ∈ ball (t₀ : ℂ) r := mem_ball_self hr
  -- continuity of the derivative
  have hdc : ContinuousAt (deriv φ) t₀ :=
    ((hφd.analyticOnNhd hBo).deriv.continuousOn).continuousAt (hBo.mem_nhds ht₀B)
  obtain ⟨η, hη, hηd⟩ := Metric.continuousAt_iff.mp hdc (‖a‖ / 2) (by positivity)
  set r₁ : ℝ := min r η with hr₁
  have hr₁pos : 0 < r₁ := lt_min hr hη
  have hr₁r : r₁ ≤ r := min_le_left _ _
  have hB₁sub : ball (t₀ : ℂ) r₁ ⊆ ball (t₀ : ℂ) r := ball_subset_ball hr₁r
  have hder : ∀ ξ ∈ ball (t₀ : ℂ) r₁, ‖deriv φ ξ - a‖ ≤ ‖a‖ / 2 := by
    intro ξ hξ
    have h1 := hηd (lt_of_lt_of_le (mem_ball.mp hξ) (min_le_right _ _))
    rw [dist_eq_norm] at h1
    exact h1.le
  refine ⟨r₁ / 2, by positivity, fun δ hδ hδ₀ g₂ hg₂ hg₂0 hg₂1 ρ hρ hg₂ρ => ?_⟩
  have hφd₁ := hφd.mono hB₁sub
  have hφi₁ := hφi.mono hB₁sub
  have hφc : ContinuousAt φ t₀ :=
    ((hφd ↑t₀ ht₀B).differentiableAt (hBo.mem_nhds ht₀B)).continuousAt
  -- the points `t₀ ± iε`
  have hc : Continuous fun ε : ℝ => (ε : ℂ) * I := Complex.continuous_ofReal.mul continuous_const
  have hwp : Tendsto (fun ε : ℝ => (t₀ : ℂ) + ε * I) (𝓝[>] 0) (𝓝 (t₀ : ℂ)) := by
    have := tendsto_right_of_continuous (f := fun ε : ℝ => (t₀ : ℂ) + ε * I)
      (continuous_const.add hc)
    simpa using this
  have hwm : Tendsto (fun ε : ℝ => (t₀ : ℂ) - ε * I) (𝓝[>] 0) (𝓝 (t₀ : ℂ)) := by
    have := tendsto_right_of_continuous (f := fun ε : ℝ => (t₀ : ℂ) - ε * I)
      (continuous_const.sub hc)
    simpa using this
  -- membership and avoidance, eventually
  have hballp : ∀ᶠ ε : ℝ in 𝓝[>] 0, (t₀ : ℂ) + (ε : ℂ) * I ∈ ball (t₀ : ℂ) r₁ :=
    hwp (ball_mem_nhds _ hr₁pos)
  have hballm : ∀ᶠ ε : ℝ in 𝓝[>] 0, (t₀ : ℂ) - (ε : ℂ) * I ∈ ball (t₀ : ℂ) r₁ :=
    hwm (ball_mem_nhds _ hr₁pos)
  have hφρp : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖φ ((t₀ : ℂ) + (ε : ℂ) * I) - φ t₀‖ < ρ := by
    have := (hφc.tendsto.comp hwp)
    filter_upwards [this (ball_mem_nhds _ hρ)] with ε hε
    rw [← dist_eq_norm]; exact hε
  have hφρm : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖φ ((t₀ : ℂ) - (ε : ℂ) * I) - φ t₀‖ < ρ := by
    have := (hφc.tendsto.comp hwm)
    filter_upwards [this (ball_mem_nhds _ hρ)] with ε hε
    rw [← dist_eq_norm]; exact hε
  -- the pieces of the chain
  set σp : ℂ := ((t₀ + δ : ℝ) : ℂ) with hσp
  set σm : ℂ := ((t₀ - δ : ℝ) : ℂ) with hσm
  have hσpB : σp ∈ ball (t₀ : ℂ) r₁ := by
    rw [mem_ball, dist_eq_norm, hσp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show t₀ + δ - t₀ = δ by ring, abs_of_pos hδ]; linarith
  have hσmB : σm ∈ ball (t₀ : ℂ) r₁ := by
    rw [mem_ball, dist_eq_norm, hσm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show t₀ - δ - t₀ = -δ by ring, abs_neg, abs_of_pos hδ]; linarith
  set A : ℂ → ℂ := fun w => log (σp - w) - log (σm - w) with hA
  set B : ℂ → ℂ := fun w => log (dquot φ σp w / a) - log (dquot φ σm w / a) with hB
  set C : ℂ → ℂ := fun w => pincr g₂ (φ w) with hC
  set K : ℝ → ℂ := fun _ => φ σm with hK
  have hg₂ne : ∀ w : ℂ, ‖φ w - φ t₀‖ < ρ → ∀ t, g₂ t ≠ φ w := by
    intro w hw t h
    have := hg₂ρ t
    rw [h] at this
    linarith
  have hdecomp : ∀ w : ℂ, w ∈ ball (t₀ : ℂ) r₁ → w.im ≠ 0 → ‖φ w - φ t₀‖ < ρ →
      chain (arcPath φ t₀ δ) g₂ K (φ w) = A w + B w + C w := by
    intro w hw hwim hwρ
    unfold chain
    have hKne : φ σm ≠ φ w := by
      intro h
      have := hφi₁ hσmB hw h
      apply hwim
      rw [← this, hσm]
      simp
    rw [pincr_arc_eq hφd₁ hφi₁ ha hder hδ (by linarith) hw hwim, pincr_const hKne]
    simp only [hA, hB, hC, hσp, hσm]
    ring
  -- integrality
  have hint : ∀ w : ℂ, w ∈ ball (t₀ : ℂ) r₁ → w.im ≠ 0 → ‖φ w - φ t₀‖ < ρ →
      ∃ n : ℤ, chain (arcPath φ t₀ δ) g₂ K (φ w) = n * (2 * π * I) := by
    intro w hw hwim hwρ
    have harcc : Continuous (arcPath φ t₀ δ) := by
      have hσc : Continuous fun s => ((arcParam t₀ δ s : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_arcParam t₀ δ)
      have hσB : ∀ s, ((arcParam t₀ δ s : ℝ) : ℂ) ∈ ball (t₀ : ℂ) r₁ := by
        intro s
        obtain ⟨h1, h2⟩ := arcParam_mem hδ.le (t₀ := t₀) s
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_lt]
        constructor <;> linarith
      exact hφd₁.continuousOn.comp_continuous hσc hσB
    have harcne : ∀ s, arcPath φ t₀ δ s ≠ φ w := by
      intro s h
      have hσB : ((arcParam t₀ δ s : ℝ) : ℂ) ∈ ball (t₀ : ℂ) r₁ := by
        obtain ⟨h1, h2⟩ := arcParam_mem hδ.le (t₀ := t₀) s
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_lt]
        constructor <;> linarith
      have := hφi₁ hσB hw h
      apply hwim
      rw [← this]
      simp
    have hKne : ∀ t, K t ≠ φ w := fun t h => harcne 0 (by
      rw [show arcPath φ t₀ δ 0 = φ σm by simp [arcPath, arcParam_zero, hσm]]; exact h)
    refine chain_mem_int harcc hg₂ continuous_const ?_ ?_ ?_ harcne (hg₂ne w hwρ) hKne
    · show φ ((arcParam t₀ δ 1 : ℝ) : ℂ) = g₂ 0
      rw [arcParam_one, hg₂0]
    · rw [hg₂1]
    · show φ σm = φ ((arcParam t₀ δ 0 : ℝ) : ℂ)
      rw [arcParam_zero]
  -- the limits
  have hAlim := tendsto_log_jump (t₀ := t₀) hδ
  have hBc : ContinuousAt B t₀ := by
    have hdq : ∀ σ : ℂ, σ ∈ ball (t₀ : ℂ) r₁ → σ ≠ t₀ →
        ContinuousAt (fun w => log (dquot φ σ w / a)) t₀ := by
      intro σ hσ hσt
      have h1 : ContinuousAt (fun w => dquot φ σ w) t₀ := by
        unfold dquot
        exact (continuousAt_const.sub hφc).div (continuousAt_const.sub continuousAt_id)
          (sub_ne_zero.mpr hσt)
      have h2 : dquot φ σ t₀ / a ∈ slitPlane := by
        apply mem_slitPlane_of_norm_sub_one_lt
        have h3 := norm_dquot_sub_le (convex_ball _ _) isOpen_ball hφd₁ hder hσ
          (mem_ball_self hr₁pos) hσt
        have e : dquot φ σ t₀ / a - 1 = (dquot φ σ t₀ - a) / a := by field_simp
        rw [e, norm_div, div_lt_one (norm_pos_iff.mpr ha)]
        have : 0 < ‖a‖ := norm_pos_iff.mpr ha
        linarith
      exact ContinuousAt.comp (f := fun w => dquot φ σ w / a) (continuousAt_clog h2)
        (h1.div_const a)
    have hp : σp ≠ t₀ := by
      intro h; rw [hσp] at h; have := Complex.ofReal_injective h; linarith
    have hm : σm ≠ t₀ := by
      intro h; rw [hσm] at h; have := Complex.ofReal_injective h; linarith
    exact (hdq σp hσpB hp).sub (hdq σm hσmB hm)
  have hCc : ∀ᶠ w in 𝓝 (t₀ : ℂ), C w = C t₀ + log ((g₂ 1 - φ w) / (g₂ 1 - φ t₀)) -
      log ((g₂ 0 - φ w) / (g₂ 0 - φ t₀)) := by
    have hev : ∀ᶠ w in 𝓝 (t₀ : ℂ), ‖φ w - φ t₀‖ < ρ := by
      filter_upwards [hφc (ball_mem_nhds _ hρ)] with w hw
      rw [← dist_eq_norm]; exact hw
    filter_upwards [hev] with w hw
    have hx : ∀ t, g₂ t ≠ φ t₀ := by
      intro t h
      have := hg₂ρ t
      rw [h, sub_self, norm_zero] at this
      linarith
    have hcl : ∀ t, ‖(g₂ t - φ w) - (g₂ t - φ t₀)‖ < ‖g₂ t - φ t₀‖ := by
      intro t
      rw [show (g₂ t - φ w) - (g₂ t - φ t₀) = -(φ w - φ t₀) by ring, norm_neg]
      exact lt_of_lt_of_le hw (hg₂ρ t)
    exact pincr_eq_of_close hg₂ hg₂ hx hcl
  have hCcont : ContinuousAt C t₀ := by
    have hx0 : g₂ 1 - φ t₀ ≠ 0 := by
      intro h; have := hg₂ρ 1; rw [h, norm_zero] at this; linarith
    have hx0' : g₂ 0 - φ t₀ ≠ 0 := by
      intro h; have := hg₂ρ 0; rw [h, norm_zero] at this; linarith
    have hR : ContinuousAt (fun w => C t₀ + log ((g₂ 1 - φ w) / (g₂ 1 - φ t₀)) -
        log ((g₂ 0 - φ w) / (g₂ 0 - φ t₀))) t₀ := by
      have h1 : (g₂ 1 - φ t₀) / (g₂ 1 - φ t₀) ∈ slitPlane := by
        rw [div_self hx0]; exact Complex.one_mem_slitPlane
      have h2 : (g₂ 0 - φ t₀) / (g₂ 0 - φ t₀) ∈ slitPlane := by
        rw [div_self hx0']; exact Complex.one_mem_slitPlane
      have k1 : ContinuousAt (fun w => (g₂ 1 - φ w) / (g₂ 1 - φ t₀)) t₀ :=
        (continuousAt_const.sub hφc).div_const _
      have k2 : ContinuousAt (fun w => (g₂ 0 - φ w) / (g₂ 0 - φ t₀)) t₀ :=
        (continuousAt_const.sub hφc).div_const _
      have l1 : ContinuousAt (fun w => log ((g₂ 1 - φ w) / (g₂ 1 - φ t₀))) t₀ :=
        ContinuousAt.comp (f := fun w => (g₂ 1 - φ w) / (g₂ 1 - φ t₀)) (continuousAt_clog h1) k1
      have l2 : ContinuousAt (fun w => log ((g₂ 0 - φ w) / (g₂ 0 - φ t₀))) t₀ :=
        ContinuousAt.comp (f := fun w => (g₂ 0 - φ w) / (g₂ 0 - φ t₀)) (continuousAt_clog h2) k2
      exact (continuousAt_const.add l1).sub l2
    exact hR.congr (hCc.mono fun w hw => hw.symm)
  -- assemble the limit of the difference
  have hD : Tendsto (fun ε : ℝ => (A ((t₀ : ℂ) + (ε : ℂ) * I) + B ((t₀ : ℂ) + (ε : ℂ) * I) +
      C ((t₀ : ℂ) + (ε : ℂ) * I)) - (A ((t₀ : ℂ) - (ε : ℂ) * I) + B ((t₀ : ℂ) - (ε : ℂ) * I) +
      C ((t₀ : ℂ) - (ε : ℂ) * I))) (𝓝[>] 0) (𝓝 (2 * π * I)) := by
    have hB1 := hBc.tendsto.comp hwp
    have hB2 := hBc.tendsto.comp hwm
    have hC1 := hCcont.tendsto.comp hwp
    have hC2 := hCcont.tendsto.comp hwm
    have := (hAlim.add (hB1.sub hB2)).add (hC1.sub hC2)
    rw [show 2 * π * I + (B t₀ - B t₀) + (C t₀ - C t₀) = 2 * π * I by ring] at this
    refine this.congr (fun ε => ?_)
    simp only [Function.comp, hA, hσp, hσm]
    ring
  -- conclude by integrality
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖(A ((t₀ : ℂ) + (ε : ℂ) * I) + B ((t₀ : ℂ) + (ε : ℂ) * I) +
      C ((t₀ : ℂ) + (ε : ℂ) * I)) - (A ((t₀ : ℂ) - (ε : ℂ) * I) + B ((t₀ : ℂ) - (ε : ℂ) * I) +
      C ((t₀ : ℂ) - (ε : ℂ) * I)) - 2 * π * I‖ < π := by
    have := (Metric.tendsto_nhds.mp hD) π Real.pi_pos
    filter_upwards [this] with ε hε
    rwa [dist_eq_norm] at hε
  filter_upwards [hballp, hballm, hφρp, hφρm, hnear, self_mem_nhdsWithin] with ε h1 h2 h3 h4 h5 h6
  have hεpos : (0 : ℝ) < ε := h6
  have him1 : ((t₀ : ℂ) + (ε : ℂ) * I).im ≠ 0 := by simp; exact hεpos.ne'
  have him2 : ((t₀ : ℂ) - (ε : ℂ) * I).im ≠ 0 := by simp; exact hεpos.ne'
  rw [hdecomp _ h1 him1 h3, hdecomp _ h2 him2 h4]
  obtain ⟨n₁, hn₁⟩ := hint _ h1 him1 h3
  obtain ⟨n₂, hn₂⟩ := hint _ h2 him2 h4
  rw [hdecomp _ h1 him1 h3] at hn₁
  rw [hdecomp _ h2 him2 h4] at hn₂
  rw [hn₁, hn₂] at h5 ⊢
  -- `‖(n₁ - n₂ - 1) 2πi‖ < π` forces `n₁ - n₂ = 1`
  have hk : n₁ - n₂ = 1 := by
    have e : (n₁ : ℂ) * (2 * π * I) - n₂ * (2 * π * I) - 2 * π * I =
        (((n₁ - n₂ - 1 : ℤ) : ℝ) * (2 * π) : ℝ) * I := by push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h5
    have h7 : |((n₁ - n₂ - 1 : ℤ) : ℝ)| < 1 / 2 := by
      have hpi := Real.pi_pos
      nlinarith [abs_nonneg ((n₁ - n₂ - 1 : ℤ) : ℝ)]
    have h8 : |n₁ - n₂ - 1| < 1 := by
      rw [← Int.cast_abs] at h7
      have : ((|n₁ - n₂ - 1| : ℤ) : ℝ) < 1 := by linarith
      exact_mod_cast this
    rw [abs_lt] at h8
    omega
  have e : (n₁ : ℂ) * (2 * π * I) - n₂ * (2 * π * I) = ((n₁ - n₂ : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [e, hk]
  simp

end Submission.Obl.attachment_periodic_access_height
