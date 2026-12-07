import Mathlib

open Set Nat Polynomial Filter Topology

private lemma putnam_1974_b2_eventually_abs_lt {f : ℝ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, |f x| < ε := by
  have hball := hf.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
  filter_upwards [hball] with x hx
  simpa [Metric.mem_ball, Real.dist_eq] using hx

private lemma putnam_1974_b2_eventually_lt
    (y : ℝ → ℝ)
    (limy : Tendsto (fun x : ℝ => (deriv y x)^2 + (y x)^3) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in atTop, y x < ε := by
  have hε3 : 0 < ε ^ 3 := by positivity
  have hsmall := putnam_1974_b2_eventually_abs_lt limy hε3
  filter_upwards [hsmall] with x hx
  have hg_lt : (deriv y x)^2 + (y x)^3 < ε ^ 3 := (abs_lt.mp hx).2
  by_contra hnot
  have hyge : ε ≤ y x := le_of_not_gt hnot
  have hcube : ε ^ 3 ≤ (y x) ^ 3 := pow_le_pow_left₀ hε.le hyge 3
  nlinarith [sq_nonneg (deriv y x)]

private lemma putnam_1974_b2_hasDerivAt_inv_sqrt_neg
    {y : ℝ → ℝ} {x : ℝ} (hyx : y x < 0)
    (hdy : HasDerivAt y (deriv y x) x) :
    HasDerivAt (fun t : ℝ => (√(-y t))⁻¹)
      (deriv y x / (2 * (√(-y x)) ^ 3)) x := by
  have hnegpos : 0 < -y x := by linarith
  have hne : -y x ≠ 0 := ne_of_gt hnegpos
  have hsqrt_ne : √(-y x) ≠ 0 := by positivity
  have hneg : HasDerivAt (fun t : ℝ => -y t) (-(deriv y x)) x := hdy.neg
  have hsqrt :
      HasDerivAt (fun t : ℝ => √(-y t)) (-(deriv y x) / (2 * √(-y x))) x :=
    hneg.sqrt hne
  convert hsqrt.inv hsqrt_ne using 1
  field_simp [hsqrt_ne]

private lemma putnam_1974_b2_inv_sqrt_deriv_le
    {d y δ : ℝ} (hδ : 0 < δ) (hy : y ≤ -δ)
    (hg : |d ^ 2 + y ^ 3| < δ ^ 3 / 2) (hdneg : d < 0) :
    d / (2 * (√(-y)) ^ 3) ≤ - (1 / 4 : ℝ) := by
  set a : ℝ := -y with ha_def
  have ha_pos : 0 < a := by nlinarith
  have hδ_le_a : δ ≤ a := by nlinarith
  have hδcube_le : δ ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hδ.le hδ_le_a 3
  have hg_low : -(δ ^ 3 / 2) < d ^ 2 + y ^ 3 := (abs_lt.mp hg).1
  have hycube : y ^ 3 = -a ^ 3 := by
    rw [ha_def]
    ring
  have hsq_gt : a ^ 3 / 2 < d ^ 2 := by
    rw [hycube] at hg_low
    nlinarith
  set s : ℝ := √a with hs_def
  have hs_pos : 0 < s := by
    rw [hs_def]
    exact Real.sqrt_pos_of_pos ha_pos
  have hs_sq : s ^ 2 = a := by
    rw [hs_def]
    exact Real.sq_sqrt ha_pos.le
  have hA_sq_eq : (s ^ 3 / 2) ^ 2 = a ^ 3 / 4 := by
    calc
      (s ^ 3 / 2) ^ 2 = (s ^ 2) ^ 3 / 4 := by ring
      _ = a ^ 3 / 4 := by rw [hs_sq]
  have hA_sq_lt : (s ^ 3 / 2) ^ 2 < d ^ 2 := by
    rw [hA_sq_eq]
    nlinarith
  have hA_abs_lt : |s ^ 3 / 2| < |d| := (sq_lt_sq).mp hA_sq_lt
  have hA_nonneg : 0 ≤ s ^ 3 / 2 := by positivity
  have hA_le_negd : s ^ 3 / 2 ≤ -d := by
    have h1 : |s ^ 3 / 2| = s ^ 3 / 2 := abs_of_nonneg hA_nonneg
    have h2 : |d| = -d := abs_of_neg hdneg
    linarith
  have hd_le : d ≤ -(s ^ 3 / 2) := by linarith
  have hden_pos : 0 < 2 * s ^ 3 := by positivity
  have hdiv : d / (2 * s ^ 3) ≤ -(s ^ 3 / 2) / (2 * s ^ 3) :=
    div_le_div_of_nonneg_right hd_le hden_pos.le
  have hright : -(s ^ 3 / 2) / (2 * s ^ 3) = - (1 / 4 : ℝ) := by
    field_simp [ne_of_gt hs_pos]
    ring
  have hdiv_final : d / (2 * (√a) ^ 3) ≤ - (1 / 4 : ℝ) := by
    rw [← hs_def]
    exact hdiv.trans_eq hright
  simpa [ha_def] using hdiv_final

private lemma putnam_1974_b2_not_eventually_le_neg
    (y : ℝ → ℝ)
    (ycontdiff : ContDiff ℝ 1 y)
    (limy : Tendsto (fun x : ℝ => (deriv y x)^2 + (y x)^3) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ (∀ᶠ x in atTop, y x ≤ -δ) := by
  intro htail
  have hApos : 0 < δ ^ 3 / 2 := by positivity
  have hsmall := putnam_1974_b2_eventually_abs_lt limy hApos
  rcases eventually_atTop.1 (htail.and hsmall) with ⟨R, hR⟩
  have hydiff : Differentiable ℝ y := ycontdiff.differentiable (by norm_num)
  have hycont : Continuous y := ycontdiff.continuous
  have hdcont : Continuous (deriv y) := ycontdiff.continuous_deriv (by norm_num)
  have hderiv_sq_gt : ∀ x : ℝ, R ≤ x → δ ^ 3 / 2 < (deriv y x) ^ 2 := by
    intro x hxR
    have hyx : y x ≤ -δ := (hR x hxR).1
    have hgx : |(deriv y x) ^ 2 + (y x) ^ 3| < δ ^ 3 / 2 := (hR x hxR).2
    have hcube : (y x) ^ 3 ≤ (-δ) ^ 3 :=
      ((show Odd (3 : ℕ) by decide).strictMono_pow.monotone hyx)
    have hg_low : -(δ ^ 3 / 2) < (deriv y x) ^ 2 + (y x) ^ 3 :=
      (abs_lt.mp hgx).1
    nlinarith
  have hderiv_ne : ∀ x : ℝ, R ≤ x → deriv y x ≠ 0 := by
    intro x hxR hzero
    have hsq := hderiv_sq_gt x hxR
    rw [hzero] at hsq
    nlinarith [hApos]
  have hneR : deriv y R ≠ 0 := hderiv_ne R le_rfl
  rcases lt_or_gt_of_ne hneR with hRneg | hRpos
  · have hneg_tail : ∀ x : ℝ, R ≤ x → deriv y x < 0 := by
      intro x hxR
      by_contra hnot
      have hxge : 0 ≤ deriv y x := le_of_not_gt hnot
      have hxpos : 0 < deriv y x := lt_of_le_of_ne hxge (Ne.symm (hderiv_ne x hxR))
      have hzero_mem : (0 : ℝ) ∈ Icc (deriv y R) (deriv y x) :=
        ⟨hRneg.le, hxpos.le⟩
      rcases (intermediate_value_Icc hxR hdcont.continuousOn hzero_mem) with
        ⟨z, hz, hz0⟩
      exact hderiv_ne z hz.1 hz0
    let u : ℝ → ℝ := fun t : ℝ => (√(-y t))⁻¹
    have hyR_tail : y R ≤ -δ := (hR R le_rfl).1
    have hyR_neg : y R < 0 := by linarith
    have huR_pos : 0 < u R := by
      dsimp [u]
      exact inv_pos.mpr (Real.sqrt_pos_of_pos (by linarith : 0 < -y R))
    let xend : ℝ := R + 4 * u R + 1
    have hRxend : R ≤ xend := by
      dsimp [xend]
      nlinarith
    have hucont : ContinuousOn u (Icc R xend) := by
      dsimp [u]
      have hcont_neg : ContinuousOn (fun t : ℝ => -y t) (Icc R xend) :=
        hycont.continuousOn.neg
      have hsqrt : ContinuousOn (fun t : ℝ => √(-y t)) (Icc R xend) :=
        hcont_neg.sqrt
      exact hsqrt.inv₀ (by
        intro t ht
        have hyt : y t ≤ -δ := (hR t ht.1).1
        have hneg : 0 < -y t := by linarith
        exact ne_of_gt (Real.sqrt_pos_of_pos hneg))
    have hudiff : DifferentiableOn ℝ u (interior (Icc R xend)) := by
      intro t ht
      have htIcc : t ∈ Icc R xend := interior_subset ht
      have hyt : y t ≤ -δ := (hR t htIcc.1).1
      have hyneg : y t < 0 := by linarith
      exact (putnam_1974_b2_hasDerivAt_inv_sqrt_neg hyneg
        ((hydiff t).hasDerivAt)).differentiableAt.differentiableWithinAt
    have huderiv_le : ∀ t ∈ interior (Icc R xend), deriv u t ≤ - (1 / 4 : ℝ) := by
      intro t ht
      have htIcc : t ∈ Icc R xend := interior_subset ht
      have hyt : y t ≤ -δ := (hR t htIcc.1).1
      have hgx : |(deriv y t) ^ 2 + (y t) ^ 3| < δ ^ 3 / 2 :=
        (hR t htIcc.1).2
      have hyneg : y t < 0 := by linarith
      have hdu : deriv u t = deriv y t / (2 * (√(-y t)) ^ 3) :=
        (putnam_1974_b2_hasDerivAt_inv_sqrt_neg hyneg ((hydiff t).hasDerivAt)).deriv
      rw [hdu]
      exact putnam_1974_b2_inv_sqrt_deriv_le hδ hyt hgx (hneg_tail t htIcc.1)
    have hmv := (convex_Icc R xend).image_sub_le_mul_sub_of_deriv_le
      hucont hudiff huderiv_le R ⟨le_rfl, hRxend⟩ xend ⟨hRxend, le_rfl⟩ hRxend
    have hxsub : xend - R = 4 * u R + 1 := by
      dsimp [xend]
      ring
    rw [hxsub] at hmv
    have huX_pos : 0 < u xend := by
      dsimp [u]
      have hyX : y xend ≤ -δ := (hR xend hRxend).1
      exact inv_pos.mpr (Real.sqrt_pos_of_pos (by linarith : 0 < -y xend))
    nlinarith
  · have hpos_tail : ∀ x : ℝ, R ≤ x → 0 < deriv y x := by
      intro x hxR
      by_contra hnot
      have hxle : deriv y x ≤ 0 := le_of_not_gt hnot
      have hxneg : deriv y x < 0 := lt_of_le_of_ne hxle (hderiv_ne x hxR)
      have hzero_mem : (0 : ℝ) ∈ Icc (deriv y x) (deriv y R) :=
        ⟨hxneg.le, hRpos.le⟩
      rcases (intermediate_value_Icc' hxR hdcont.continuousOn hzero_mem) with
        ⟨z, hz, hz0⟩
      exact hderiv_ne z hz.1 hz0
    let c : ℝ := √(δ ^ 3 / 2)
    have hc_pos : 0 < c := by
      dsimp [c]
      positivity
    have hderiv_ge_c : ∀ x : ℝ, R ≤ x → c ≤ deriv y x := by
      intro x hxR
      have hsq := hderiv_sq_gt x hxR
      have hpos := hpos_tail x hxR
      have hc_sq : c ^ 2 = δ ^ 3 / 2 := by
        dsimp [c]
        exact Real.sq_sqrt hApos.le
      have hsqc : c ^ 2 < (deriv y x) ^ 2 := by simpa [hc_sq] using hsq
      have habs : |c| < |deriv y x| := (sq_lt_sq).mp hsqc
      have hc_abs : |c| = c := abs_of_nonneg hc_pos.le
      have hd_abs : |deriv y x| = deriv y x := abs_of_pos hpos
      exact le_of_lt (by simpa [hc_abs, hd_abs] using habs)
    have hyR_tail : y R ≤ -δ := (hR R le_rfl).1
    let xend : ℝ := R + ((-δ - y R) / c + 1)
    have hRxend : R ≤ xend := by
      have hnum : 0 ≤ -δ - y R := by linarith
      have hfrac : 0 ≤ (-δ - y R) / c := div_nonneg hnum hc_pos.le
      dsimp [xend]
      linarith
    have hmv := (convex_Icc R xend).mul_sub_le_image_sub_of_le_deriv
      hycont.continuousOn hydiff.differentiableOn
      (by intro t ht; exact hderiv_ge_c t (interior_subset ht).1)
      R ⟨le_rfl, hRxend⟩ xend ⟨hRxend, le_rfl⟩ hRxend
    have hxsub : xend - R = (-δ - y R) / c + 1 := by
      dsimp [xend]
      ring
    rw [hxsub] at hmv
    have hyX_gt : -δ < y xend := by
      have hcalc : -δ + c ≤ y xend := by
        have htmp := hmv
        field_simp [ne_of_gt hc_pos] at htmp
        linarith
      linarith
    have hyX_tail : y xend ≤ -δ := (hR xend hRxend).1
    linarith

private lemma putnam_1974_b2_eventually_gt_neg
    (y : ℝ → ℝ)
    (ycontdiff : ContDiff ℝ 1 y)
    (limy : Tendsto (fun x : ℝ => (deriv y x)^2 + (y x)^3) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, -ε < y x := by
  by_contra hnot
  have hlow : ∀ R : ℝ, ∃ x : ℝ, R ≤ x ∧ y x ≤ -ε := by
    intro R
    by_contra hnone
    apply hnot
    refine eventually_atTop.2 ⟨R, ?_⟩
    intro x hxR
    have hxnot : ¬ y x ≤ -ε := by
      intro hxle
      exact hnone ⟨x, hxR, hxle⟩
    linarith
  have hhalf_pos : 0 < ε / 2 := by positivity
  have hnottail_half := putnam_1974_b2_not_eventually_le_neg y ycontdiff limy hhalf_pos
  have hhigh : ∀ R : ℝ, ∃ x : ℝ, R ≤ x ∧ -ε / 2 < y x := by
    intro R
    by_contra hnone
    apply hnottail_half
    refine eventually_atTop.2 ⟨R, ?_⟩
    intro x hxR
    have hxnot : ¬ -ε / 2 < y x := by
      intro hxgt
      exact hnone ⟨x, hxR, hxgt⟩
    linarith
  have hsmall_pos : 0 < (ε / 2) ^ 3 := by positivity
  have hsmall := putnam_1974_b2_eventually_abs_lt limy hsmall_pos
  rcases eventually_atTop.1 hsmall with ⟨R0, hR0⟩
  rcases hhigh R0 with ⟨a, haR, hya⟩
  rcases hlow a with ⟨b, hab, hyb⟩
  rcases hhigh b with ⟨c, hbc, hyc⟩
  have hab_lt : a < b := by
    refine lt_of_le_of_ne hab ?_
    intro h
    subst b
    nlinarith
  have hbc_lt : b < c := by
    refine lt_of_le_of_ne hbc ?_
    intro h
    subst c
    nlinarith
  have hac_lt : a < c := hab_lt.trans hbc_lt
  have hbIcc : b ∈ Icc a c := ⟨hab, hbc⟩
  rcases isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hac_lt.le⟩⟩
      ycontdiff.continuous.continuousOn with
    ⟨m, hmIcc, hmmin⟩
  have hym_le_b : y m ≤ y b := hmmin hbIcc
  have hym_le_neg : y m ≤ -ε := le_trans hym_le_b hyb
  have hma_ne : m ≠ a := by
    intro h
    subst m
    nlinarith
  have hmc_ne : m ≠ c := by
    intro h
    subst m
    nlinarith
  have ham : a < m := lt_of_le_of_ne hmIcc.1 (Ne.symm hma_ne)
  have hmc : m < c := lt_of_le_of_ne hmIcc.2 hmc_ne
  have hlocal : IsLocalMin y m := hmmin.isLocalMin (Icc_mem_nhds ham hmc)
  have hderiv0 : deriv y m = 0 := hlocal.deriv_eq_zero
  have hmR0 : R0 ≤ m := le_trans haR hmIcc.1
  have hgm : |(deriv y m) ^ 2 + (y m) ^ 3| < (ε / 2) ^ 3 := hR0 m hmR0
  have hg_low : -((ε / 2) ^ 3) < (deriv y m) ^ 2 + (y m) ^ 3 :=
    (abs_lt.mp hgm).1
  have hcube : (y m) ^ 3 ≤ (-ε) ^ 3 :=
    ((show Odd (3 : ℕ) by decide).strictMono_pow.monotone hym_le_neg)
  rw [hderiv0] at hg_low
  nlinarith

/--
Let $y(x)$ be a continuously differentiable real-valued function of a real vairable $x$. Show that if $(y')^2 + y^3 \to 0$ as $x \to +\infty$, then $y(x)$ and $y'(x) \to 0$ as $x \to +\infty$.
-/
theorem putnam_1974_b2
(y : ℝ → ℝ)
(ycontdiff : ContDiff ℝ 1 y)
(limy : Tendsto (fun x : ℝ => (deriv y x)^2 + (y x)^3) atTop (𝓝 0))
: Tendsto y atTop (𝓝 0) ∧ Tendsto (deriv y) atTop (𝓝 0) :=
by
  have hy_tendsto : Tendsto y atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hupper := putnam_1974_b2_eventually_lt y limy hε
    have hlower := putnam_1974_b2_eventually_gt_neg y ycontdiff limy hε
    filter_upwards [hlower, hupper] with x hlow hup
    simpa [Real.dist_eq] using (abs_lt.mpr ⟨hlow, hup⟩)
  have hy_cube : Tendsto (fun x : ℝ => (y x) ^ 3) atTop (𝓝 0) := by
    simpa using hy_tendsto.pow 3
  have hderiv_sq : Tendsto (fun x : ℝ => (deriv y x) ^ 2) atTop (𝓝 0) := by
    have hsub := limy.sub hy_cube
    convert hsub using 1
    · ext x
      ring
    · norm_num
  have hderiv_tendsto : Tendsto (deriv y) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε.ne'
    have hsmall := putnam_1974_b2_eventually_abs_lt hderiv_sq hε2
    filter_upwards [hsmall] with x hx
    have hsquare_lt : (deriv y x) ^ 2 < ε ^ 2 := by
      simpa [abs_of_nonneg (sq_nonneg (deriv y x))] using hx
    have habs : |deriv y x| < |ε| := (sq_lt_sq).mp hsquare_lt
    simpa [Real.dist_eq, abs_of_pos hε] using habs
  exact ⟨hy_tendsto, hderiv_tendsto⟩
