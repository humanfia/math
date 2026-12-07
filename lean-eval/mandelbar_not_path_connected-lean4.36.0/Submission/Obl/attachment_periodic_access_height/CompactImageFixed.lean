import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.Vitali

/-!
# Holomorphic maps with relatively compact image have at most one fixed point

Let `D` be a bounded connected open set and `g : D → K` holomorphic with `K ⊆ D` compact.

* Every fixed point `q` is attracting (`norm_deriv_lt_one_of_compact_image`): the map
  `φ = g + ε (g - q)` still sends `D` into `D` for small `ε > 0`, its iterates are bounded, and the
  Cauchy estimate bounds `(φ^n)'(q) = ((1 + ε) g'(q))^n`.
* Hence the iterates converge to `q` near `q`, and by Vitali's theorem on all of `D`; a second
  fixed point must therefore equal `q` (`fixed_point_unique_of_compact_image`).

This is the contraction step behind "two points of a Cantor Julia set with the same itinerary
coincide": compositions of inverse branches on `{G < 2 G(c, 0)}` are such maps.
-/

open Complex Filter Topology Set Function Metric

namespace Submission.Obl.attachment_periodic_access_height

/-- A fixed point of a holomorphic map of a bounded open set into a compact subset of itself is
attracting. -/
theorem norm_deriv_lt_one_of_compact_image {D : Set ℂ} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ D) (hgK : MapsTo g D K) {q : ℂ} (hq : q ∈ D)
    (hgq : g q = q) : ‖deriv g q‖ < 1 := by
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hD hKD
  obtain ⟨R, hR⟩ := hDb.subset_closedBall q
  have hR0 : 0 ≤ R := by
    have := hR hq
    rw [mem_closedBall, dist_self] at this
    exact this
  set ε : ℝ := δ / (2 * (R + 1)) with hεdef
  have hε : 0 < ε := by positivity
  set φ : ℂ → ℂ := fun w => g w + (ε : ℂ) * (g w - q) with hφdef
  have hdist : ∀ w ∈ D, ‖g w - q‖ ≤ R := by
    intro w hw
    have := hR (hKD (hgK hw))
    rwa [mem_closedBall, dist_eq_norm] at this
  have hφD : MapsTo φ D D := by
    intro w hw
    apply hthick
    rw [mem_thickening_iff]
    refine ⟨g w, hgK hw, ?_⟩
    rw [dist_eq_norm]
    simp only [hφdef, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε]
    calc ε * ‖g w - q‖ ≤ ε * R := by gcongr; exact hdist w hw
      _ < δ := by
        rw [hεdef]
        have : δ / (2 * (R + 1)) * R < δ / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
  have hφq : φ q = q := by simp [hφdef, hgq]
  have hφd : DifferentiableOn ℂ φ D := by
    simp only [hφdef]
    exact hg.add (hg.sub_const q |>.const_mul _)
  have hgd : DifferentiableAt ℂ g q := hg.differentiableAt (hD.mem_nhds hq)
  have hφder : HasDerivAt φ ((1 + ε) * deriv g q) q := by
    have h1 := hgd.hasDerivAt
    have h2 := (h1.sub_const q).const_mul (ε : ℂ)
    have h3 := h1.add h2
    convert h3 using 1
    ring
  -- iterates of `φ` stay in `D`
  have hiter : ∀ n : ℕ, MapsTo (φ^[n]) D D := fun n => hφD.iterate n
  have hiterd : ∀ n : ℕ, DifferentiableOn ℂ (φ^[n]) D := by
    intro n
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact hφd.comp ih (hiter n)
  -- the Cauchy estimate on a small circle around `q`
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hD q hq
  have hbound : ∀ n : ℕ, ‖((1 + ε) * deriv g q) ^ n‖ ≤ R / (ρ / 2) := by
    intro n
    have hder := (HasDerivAt.iterate q hφder hφq n).deriv
    rw [← hder]
    have hcl : closedBall q (ρ / 2) ⊆ D :=
      (closedBall_subset_ball (by linarith)).trans hball
    have hdc : DiffContOnCl ℂ (fun z => φ^[n] z - q) (ball q (ρ / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball q (show ρ / 2 ≠ 0 by positivity)]
      exact ((hiterd n).sub_const q).mono hcl
    have h := norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < ρ / 2) hdc
      (C := R) (fun z hz => by
        have hzD : z ∈ D := hcl (sphere_subset_closedBall hz)
        have := hR (hiter n hzD)
        rwa [mem_closedBall, dist_eq_norm] at this)
    simpa [deriv_sub_const] using h
  -- hence `‖(1 + ε) g'(q)‖ ≤ 1`
  have hle : ‖(1 + ε) * deriv g q‖ ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have ht := tendsto_pow_atTop_atTop_of_one_lt hcon
    obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop (R / (ρ / 2))).exists
    have := hbound n
    rw [norm_pow] at this
    linarith
  rw [norm_mul, show ‖(1 + (ε : ℂ))‖ = 1 + ε by
    rw [show (1 + (ε : ℂ)) = ((1 + ε : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]] at hle
  have h1 : (1 + ε) * ‖deriv g q‖ ≤ 1 := hle
  nlinarith [norm_nonneg (deriv g q)]

/-- **At most one fixed point.** A holomorphic map of a bounded connected open set into a compact
subset of itself has at most one fixed point. -/
theorem fixed_point_unique_of_compact_image {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D)
    (hDb : Bornology.IsBounded D) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ D) (hgK : MapsTo g D K) {q₁ q₂ : ℂ} (h₁ : q₁ ∈ D)
    (h₂ : q₂ ∈ D) (hq₁ : g q₁ = q₁) (hq₂ : g q₂ = q₂) : q₁ = q₂ := by
  have hlt := norm_deriv_lt_one_of_compact_image hD hDb hg hK hKD hgK h₁ hq₁
  set lam : ℝ := (1 + ‖deriv g q₁‖) / 2 with hlam
  have hlam1 : lam < 1 := by rw [hlam]; linarith
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  -- the derivative is small near `q₁`
  have hcont : ContinuousAt (deriv g) q₁ :=
    ((hg.analyticOnNhd hD) q₁ h₁).deriv.continuousAt
  obtain ⟨r, hr, hr'⟩ := Metric.continuousAt_iff.mp hcont (lam - ‖deriv g q₁‖)
    (by rw [hlam]; linarith)
  obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.mp hD q₁ h₁
  set r₀ := min r r₂ with hr₀
  have hr₀pos : 0 < r₀ := lt_min hr hr₂
  have hsub : ball q₁ r₀ ⊆ D := (ball_subset_ball (min_le_right _ _)).trans hball
  have hderiv_le : ∀ w ∈ ball q₁ r₀, ‖deriv g w‖ ≤ lam := by
    intro w hw
    have h1 := hr' (lt_of_lt_of_le (mem_ball.mp hw) (min_le_left _ _))
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (deriv g w) (deriv g q₁)
    linarith
  have hcontract : ∀ w ∈ ball q₁ r₀, ‖g w - q₁‖ ≤ lam * ‖w - q₁‖ := by
    intro w hw
    have := (convex_ball q₁ r₀).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => hg.differentiableAt (hD.mem_nhds (hsub hx))) hderiv_le
      (mem_ball_self hr₀pos) hw
    rwa [hq₁] at this
  -- iterates converge to `q₁` on the small ball
  have hmapsB : MapsTo g (ball q₁ r₀) (ball q₁ r₀) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have := hcontract w (by rw [mem_ball, dist_eq_norm]; exact hw)
    nlinarith [norm_nonneg (w - q₁)]
  have hconv : ∀ w ∈ ball q₁ r₀, Tendsto (fun n => g^[n] w) atTop (𝓝 q₁) := by
    intro w hw
    have hb : ∀ n : ℕ, ‖g^[n] w - q₁‖ ≤ lam ^ n * ‖w - q₁‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have h1 := hcontract (g^[n] w) (hmapsB.iterate n hw)
        rw [pow_succ]
        calc ‖g (g^[n] w) - q₁‖ ≤ lam * ‖g^[n] w - q₁‖ := h1
          _ ≤ lam * (lam ^ n * ‖w - q₁‖) := by gcongr
          _ = lam ^ n * lam * ‖w - q₁‖ := by ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _) hb
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).mul_const ‖w - q₁‖
  -- rescale the iterates into the unit disc and apply Vitali
  obtain ⟨B, hB⟩ := hDb.subset_closedBall 0
  set B' : ℝ := max B 1 with hB'
  have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set F : ℕ → ℂ → ℂ := fun n w => g^[n] w / (B' : ℂ) with hFdef
  have hgD : MapsTo g D D := fun w hw => hKD (hgK hw)
  have hiterD : ∀ n : ℕ, MapsTo (g^[n]) D D := fun n => hgD.iterate n
  have hiterd : ∀ n : ℕ, DifferentiableOn ℂ (g^[n]) D := by
    intro n
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact hg.comp ih (hiterD n)
  have hF : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) D ∧ MapsTo (F n) D (closedBall 0 1) := by
    refine Eventually.of_forall fun n => ⟨(hiterd n).div_const _, fun w hw => ?_⟩
    rw [mem_closedBall, dist_zero_right]
    simp only [hFdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB'pos]
    rw [div_le_one hB'pos]
    have := hB (hiterD n hw)
    rw [mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hnear : ∀ᶠ u in 𝓝 q₁, Tendsto (fun n => F n u) atTop (𝓝 ((fun _ => q₁ / (B' : ℂ)) u)) := by
    filter_upwards [Metric.ball_mem_nhds q₁ hr₀pos] with u hu
    exact (hconv u hu).div_const _
  have hlim := tendstoLocallyUniformlyOn_of_bounded hD hDc h₁
    (differentiableOn_const (q₁ / (B' : ℂ))) hF hnear
  have hq₂lim := hlim.tendsto_at h₂
  have hconst : (fun n => F n q₂) = fun _ => q₂ / (B' : ℂ) := by
    funext n
    simp only [hFdef]
    rw [Function.iterate_fixed hq₂]
  rw [hconst] at hq₂lim
  have heq := tendsto_nhds_unique tendsto_const_nhds hq₂lim
  have hB0 : (B' : ℂ) ≠ 0 := by exact_mod_cast hB'pos.ne'
  field_simp at heq
  exact heq.symm

end Submission.Obl.attachment_periodic_access_height
