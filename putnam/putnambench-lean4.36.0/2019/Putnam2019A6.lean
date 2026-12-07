import Mathlib

open Topology Filter

private lemma putnam_2019_a6_local_bound_of_not_limsup (φ : ℝ → ℝ)
    (hnot : ¬ Tendsto
      (fun x : ℝ => sSup {((φ y : ℝ) : WithTop ℝ) | y ∈ Set.Ioc (0 : ℝ) x})
      (𝓝[>] (0 : ℝ)) atTop) :
    ∃ M δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ y ∈ Set.Ioc (0 : ℝ) δ, φ y ≤ M := by
  rw [tendsto_atTop] at hnot
  push_neg at hnot
  rcases hnot with ⟨B, hB⟩
  have hlt1_nhds : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := isOpen_Iio.mem_nhds (by simp)
  have hlt1 : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < 1 := by
    exact nhdsWithin_le_nhds hlt1_nhds
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [eventually_mem_nhdsWithin, hlt1] with x hx0 hx1
    exact ⟨hx0, hx1⟩
  rcases (hB.and_eventually hsmall).exists with ⟨δ, hFδ, hδ⟩
  have hF_top : sSup {((φ y : ℝ) : WithTop ℝ) | y ∈ Set.Ioc (0 : ℝ) δ} < ⊤ :=
    lt_of_lt_of_le hFδ le_top
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.1 (lt_top_iff_ne_top.mp hF_top)
  refine ⟨M, δ, hδ.1, hδ.2, ?_⟩
  intro y hy
  let S : Set (WithTop ℝ) := {((φ z : ℝ) : WithTop ℝ) | z ∈ Set.Ioc (0 : ℝ) δ}
  have hy_mem : ((φ y : ℝ) : WithTop ℝ) ∈ S := by
    exact ⟨y, hy, rfl⟩
  have hle : ((φ y : ℝ) : WithTop ℝ) ≤ sSup S := by
    exact le_csSup (OrderTop.bddAbove S) hy_mem
  dsimp [S] at hle
  rw [← hM] at hle
  exact WithTop.coe_le_coe.1 hle

private lemma putnam_2019_a6_deriv_tendsto_zero_of_local_bound
    (g : ℝ → ℝ) (r M δ : ℝ)
    (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hdiff : ContDiffOn ℝ 1 g (Set.Ioo (0 : ℝ) 1) ∧
      DifferentiableOn ℝ (deriv g) (Set.Ioo (0 : ℝ) 1))
    (hr : r > 1)
    (hlim : Tendsto (fun x => g x / x ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hδpos : 0 < δ) (hδlt : δ < 1)
    (hbound : ∀ y ∈ Set.Ioc (0 : ℝ) δ, y ^ r * |iteratedDeriv 2 g y| ≤ M) :
    Tendsto (deriv g) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  let A : ℝ := max M 0 + 1
  have hApos : 0 < A := by
    dsimp [A]
    have h0 : (0 : ℝ) ≤ max M 0 := le_max_right M 0
    linarith
  have hMleA : M ≤ A := by
    dsimp [A]
    have hM : M ≤ max M 0 := le_max_left M 0
    linarith
  let η : ℝ := min 1 (ε / (4 * A))
  have hηpos : 0 < η := by
    dsimp [η]
    exact lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) hApos))
  have hηle1 : η ≤ 1 := by
    dsimp [η]
    exact min_le_left _ _
  have hηle_eps : η ≤ ε / (4 * A) := by
    dsimp [η]
    exact min_le_right _ _
  have hAη_le : A * η ≤ ε / 4 := by
    have h := mul_le_mul_of_nonneg_left hηle_eps hApos.le
    have hAne : A ≠ 0 := ne_of_gt hApos
    field_simp [hAne] at h
    linarith
  let K : ℝ := 1 + (2 : ℝ) ^ r
  have hKpos : 0 < K := by
    dsimp [K]
    have h2r : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
    linarith
  let α : ℝ := ε * η / (4 * K)
  have hαpos : 0 < α := by
    dsimp [α]
    exact div_pos (mul_pos hε hηpos) (mul_pos (by norm_num) hKpos)
  have hrpos : 0 < r := lt_trans zero_lt_one hr
  have hpow_tend : Tendsto (fun x : ℝ => x ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    convert hx.rpow_const (p := r) (Or.inr hrpos.le) using 1
    simp [Real.zero_rpow (ne_of_gt hrpos)]
  have hb_tend :
      Tendsto (fun x : ℝ => x + η * x ^ r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using hx.add (hpow_tend.const_mul η)
    · filter_upwards [eventually_mem_nhdsWithin] with x hx
      have hxpow_pos : 0 < x ^ r := Real.rpow_pos_of_pos hx r
      have : 0 < η * x ^ r := mul_pos hηpos hxpow_pos
      exact add_pos (show (0:ℝ) < x from hx) this
  have hg_small : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), |g y / y ^ r| < α := by
    have hdist := (Metric.tendsto_nhds.mp hlim) α hαpos
    filter_upwards [hdist] with y hy
    simpa [Real.dist_eq, abs_div] using hy
  have hgb_small :
      ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
        |g (x + η * x ^ r) / (x + η * x ^ r) ^ r| < α :=
    hb_tend.eventually hg_small
  have hlt_delta2_nhds : Set.Iio (δ / 2) ∈ 𝓝 (0 : ℝ) := by
    exact isOpen_Iio.mem_nhds (by simp [hδpos])
  have hlt_delta2 : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < δ / 2 := by
    exact nhdsWithin_le_nhds hlt_delta2_nhds
  have hlt_one_nhds : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := isOpen_Iio.mem_nhds (by simp)
  have hlt_one : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < 1 := by
    exact nhdsWithin_le_nhds hlt_one_nhds
  filter_upwards [eventually_mem_nhdsWithin, hlt_delta2, hlt_one, hg_small, hgb_small]
    with x hxpos hxδ2 hx1 hgx hgb
  let b : ℝ := x + η * x ^ r
  have hxpow_pos : 0 < x ^ r := Real.rpow_pos_of_pos hxpos r
  have hxpow_nonneg : 0 ≤ x ^ r := hxpow_pos.le
  have hxpow_le_x : x ^ r ≤ x := by
    exact Real.rpow_le_self_of_le_one hxpos.le (le_of_lt hx1) hr.le
  have hxb : x < b := by
    dsimp [b]
    nlinarith [mul_pos hηpos hxpow_pos]
  have hbpos : 0 < b := lt_trans hxpos hxb
  have hηxpow_le_x : η * x ^ r ≤ x := by
    calc
      η * x ^ r ≤ 1 * x ^ r := mul_le_mul_of_nonneg_right hηle1 hxpow_nonneg
      _ = x ^ r := by ring
      _ ≤ x := hxpow_le_x
  have hb_le_two_x : b ≤ 2 * x := by
    dsimp [b]
    linarith
  have hbδ : b < δ := by
    have h2xδ : 2 * x < δ := by linarith
    exact lt_of_le_of_lt hb_le_two_x h2xδ
  have hb1 : b < 1 := lt_trans hbδ hδlt
  have hbpow_pos : 0 < b ^ r := Real.rpow_pos_of_pos hbpos r
  have hbpow_le : b ^ r ≤ (2 : ℝ) ^ r * x ^ r := by
    calc
      b ^ r ≤ (2 * x) ^ r := Real.rpow_le_rpow hbpos.le hb_le_two_x hrpos.le
      _ = (2 : ℝ) ^ r * x ^ r := by rw [Real.mul_rpow (by norm_num) hxpos.le]
  have hgx_abs_lt : |g x| < α * x ^ r := by
    have hmul := mul_lt_mul_of_pos_right hgx hxpow_pos
    rwa [abs_div, abs_of_pos hxpow_pos, div_mul_cancel₀ _ (ne_of_gt hxpow_pos)] at hmul
  have hgb_abs_lt : |g b| < α * b ^ r := by
    have hmul := mul_lt_mul_of_pos_right hgb hbpow_pos
    rwa [abs_div, abs_of_pos hbpow_pos, div_mul_cancel₀ _ (ne_of_gt hbpow_pos)] at hmul
  have hgb_abs_lt' : |g b| < α * ((2 : ℝ) ^ r * x ^ r) :=
    lt_of_lt_of_le hgb_abs_lt (mul_le_mul_of_nonneg_left hbpow_le hαpos.le)
  have hnum_abs_lt : |g b - g x| < α * (K * x ^ r) := by
    calc
      |g b - g x| ≤ |g b| + |g x| := by
        simpa [sub_eq_add_neg] using abs_add_le (g b) (-g x)
      _ < α * ((2 : ℝ) ^ r * x ^ r) + α * x ^ r :=
        add_lt_add hgb_abs_lt' hgx_abs_lt
      _ = α * (K * x ^ r) := by
        dsimp [K]
        ring
  have hcont_seg : ContinuousOn g (Set.Icc x b) := by
    refine hcont.mono ?_
    intro y hy
    exact ⟨le_trans hxpos.le hy.1, le_trans hy.2 (le_of_lt hb1)⟩
  have hgdiff_open : DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) 1) :=
    hdiff.1.differentiableOn (by norm_num)
  have hdiff_seg : DifferentiableOn ℝ g (Set.Ioo x b) := by
    refine hgdiff_open.mono ?_
    intro y hy
    exact ⟨lt_trans hxpos hy.1, lt_trans hy.2 hb1⟩
  obtain ⟨c, hc, hcderiv⟩ := exists_deriv_eq_slope g hxb hcont_seg hdiff_seg
  have hxc : x < c := hc.1
  have hc_le_b : c ≤ b := le_of_lt hc.2
  have hcδ : c < δ := lt_of_le_of_lt hc_le_b hbδ
  have hderiv_cont_open : ContinuousOn (deriv g) (Set.Ioo (0 : ℝ) 1) :=
    hdiff.1.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hderiv_cont_seg : ContinuousOn (deriv g) (Set.Icc x c) := by
    refine hderiv_cont_open.mono ?_
    intro y hy
    exact ⟨lt_of_lt_of_le hxpos hy.1, lt_of_le_of_lt hy.2 (lt_trans hcδ hδlt)⟩
  have hderiv_diff_seg : DifferentiableOn ℝ (deriv g) (Set.Ioo x c) := by
    refine hdiff.2.mono ?_
    intro y hy
    exact ⟨lt_trans hxpos hy.1, lt_trans hy.2 (lt_trans hcδ hδlt)⟩
  obtain ⟨d, hd, hdderiv⟩ :=
    exists_deriv_eq_slope (deriv g) hxc hderiv_cont_seg hderiv_diff_seg
  have hdpos : 0 < d := lt_trans hxpos hd.1
  have hd_le_c : d ≤ c := le_of_lt hd.2
  have hdδ : d < δ := lt_of_le_of_lt hd_le_c hcδ
  have hd_mem_bound : d ∈ Set.Ioc (0 : ℝ) δ := ⟨hdpos, le_of_lt hdδ⟩
  have hbound_d_M : d ^ r * |iteratedDeriv 2 g d| ≤ M := hbound d hd_mem_bound
  have hbound_d_A : d ^ r * |iteratedDeriv 2 g d| ≤ A :=
    le_trans hbound_d_M hMleA
  have hxd_le : x ≤ d := le_of_lt hd.1
  have hxpow_le_dpow : x ^ r ≤ d ^ r := Real.rpow_le_rpow hxpos.le hxd_le hrpos.le
  have hxpow_mul_abs_le : x ^ r * |iteratedDeriv 2 g d| ≤ A := by
    exact (mul_le_mul_of_nonneg_right hxpow_le_dpow (abs_nonneg _)).trans hbound_d_A
  have hiter_abs_le : |iteratedDeriv 2 g d| ≤ A / x ^ r := by
    rw [le_div_iff₀ hxpow_pos]
    nlinarith [hxpow_mul_abs_le]
  have hiter_eq : iteratedDeriv 2 g d = deriv (deriv g) d := by
    simp [iteratedDeriv_succ]
  have htrans_eq : deriv g c - deriv g x = deriv (deriv g) d * (c - x) := by
    rw [hdderiv]
    field_simp [sub_ne_zero.mpr hxc.ne']
  have hcx_sub_nonneg : 0 ≤ c - x := sub_nonneg.mpr (le_of_lt hxc)
  have hcx_sub_le : c - x ≤ η * x ^ r := by
    dsimp [b] at hc_le_b
    linarith
  have htrans_abs_le : |deriv g x - deriv g c| ≤ A * η := by
    calc
      |deriv g x - deriv g c| = |deriv g c - deriv g x| := abs_sub_comm _ _
      _ = |deriv (deriv g) d * (c - x)| := by rw [htrans_eq]
      _ = |deriv (deriv g) d| * |c - x| := abs_mul _ _
      _ = |iteratedDeriv 2 g d| * |c - x| := by rw [hiter_eq]
      _ ≤ (A / x ^ r) * (η * x ^ r) := by
        refine mul_le_mul hiter_abs_le ?_ (abs_nonneg _) ?_
        · rwa [abs_of_nonneg hcx_sub_nonneg]
        · exact div_nonneg hApos.le hxpow_pos.le
      _ = A * η := by
        field_simp [ne_of_gt hxpow_pos]
  have hden_eq : b - x = η * x ^ r := by
    dsimp [b]
    ring
  have hden_pos : 0 < b - x := sub_pos.mpr hxb
  have hden_pos' : 0 < η * x ^ r := by simpa [hden_eq] using hden_pos
  have hslope_abs_lt : |deriv g c| < ε / 4 := by
    rw [hcderiv]
    calc
      |(g b - g x) / (b - x)| = |g b - g x| / (η * x ^ r) := by
        rw [abs_div, hden_eq, abs_of_pos hden_pos']
      _ < (α * (K * x ^ r)) / (η * x ^ r) :=
        div_lt_div_of_pos_right hnum_abs_lt hden_pos'
      _ = ε / 4 := by
        dsimp [α]
        field_simp [ne_of_gt hηpos, ne_of_gt hxpow_pos, ne_of_gt hKpos]
  have hderiv_abs_lt : |deriv g x| < ε := by
    calc
      |deriv g x| = |(deriv g x - deriv g c) + deriv g c| := by ring_nf
      _ ≤ |deriv g x - deriv g c| + |deriv g c| := abs_add_le _ _
      _ < A * η + ε / 4 := add_lt_add_of_le_of_lt htrans_abs_le hslope_abs_lt
      _ ≤ ε / 4 + ε / 4 := add_le_add hAη_le le_rfl
      _ < ε := by linarith
  simpa [Real.dist_eq] using hderiv_abs_lt

/--
Let \( g \) be a real-valued function that is continuous on the closed interval \([0,1]\) and twice differentiable on the open interval \((0,1)\). Suppose that for some real number $\( r > 1 \),\lim_{{x \to 0^+}} \frac{g(x)}{x^r} = 0.$ Prove that either $\lim_{{x \to 0^+}} g'(x) = 0$ or $\limsup_{{x \to 0^+}} x^r |g''(x)| = \infty.$
-/
theorem putnam_2019_a6
(g : ℝ → ℝ)
(r : ℝ)
(hcont : ContinuousOn g (Set.Icc 0 1))
(hdiff : ContDiffOn ℝ 1 g (Set.Ioo 0 1) ∧ DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1))
(hr : r > 1)
(hlim : Tendsto (fun x => g x / x ^ r) (𝓝[>] 0) (𝓝 0))
: (Tendsto (deriv g) (𝓝[>] 0) (𝓝 0)) ∨ (Tendsto (fun x : ℝ => sSup {((x' ^ r * abs (iteratedDeriv 2 g x') : ℝ) : WithTop ℝ) | x' ∈ Set.Ioc 0 x}) (𝓝[>] 0) atTop) :=
by
  classical
  by_cases hderiv : Tendsto (deriv g) (𝓝[>] (0 : ℝ)) (𝓝 0)
  · exact Or.inl hderiv
  · refine Or.inr ?_
    by_contra hlimsup
    rcases putnam_2019_a6_local_bound_of_not_limsup
        (fun y : ℝ => y ^ r * |iteratedDeriv 2 g y|) hlimsup with
      ⟨M, δ, hδpos, hδlt, hbound⟩
    exact hderiv (putnam_2019_a6_deriv_tendsto_zero_of_local_bound
      g r M δ hcont hdiff hr hlim hδpos hδlt hbound)
