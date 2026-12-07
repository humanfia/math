import Submission.Port.RealIrreducible
import Mathlib

/-!
# Koenigs linearization at a repelling fixed point with real multiplier

For a polynomial `p` with a fixed point `q` of real multiplier `μ > 1`, the local inverse `h`
of `p` at `q` is contracting, and `φ = lim μⁿ (hⁿ - q)` is a univalent coordinate near `q` with
`φ ∘ h = φ / μ`. Any holomorphic germ `χ` at `0` with `χ 0 = 0` and `χ (ζ / μ) = χ ζ / μ` is
linear.
-/

open Set Filter Topology Metric

namespace Submission.Obl.equator_fatou_free_points_accumulate

/-- Second-order Taylor bound for a polynomial near a point. -/
private lemma ko_poly_quad (p : Polynomial ℂ) (q : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z - q‖ ≤ 1 →
      ‖p.eval z - p.eval q - p.derivative.eval q * (z - q)‖ ≤ C * ‖z - q‖ ^ 2 := by
  set T := Polynomial.taylor q p with hT
  set R := T.divX.divX with hR
  have key : ∀ y : ℂ, T.eval y = (R.eval y * y + T.coeff 1) * y + T.coeff 0 := by
    intro y
    have h1 := Polynomial.divX_mul_X_add T
    have h2 := Polynomial.divX_mul_X_add T.divX
    rw [Polynomial.coeff_divX] at h2
    conv_lhs => rw [← h1, ← h2]
    simp [hR]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (R.continuous.continuousOn)
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  have e1 : p.eval z = T.eval (z - q) := by rw [hT, Polynomial.taylor_eval, sub_add_cancel]
  have e0 : T.coeff 0 = p.eval q := Polynomial.taylor_coeff_zero ..
  have e1' : T.coeff 1 = p.derivative.eval q := Polynomial.taylor_coeff_one ..
  rw [e1, key, e0, e1']
  have : (R.eval (z - q) * (z - q) + p.derivative.eval q) * (z - q) + p.eval q - p.eval q
      - p.derivative.eval q * (z - q) = R.eval (z - q) * (z - q) ^ 2 := by ring
  rw [this, norm_mul, norm_pow]
  have hb : ‖R.eval (z - q)‖ ≤ max M 0 :=
    (hM (z - q) (by simpa using hz)).trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- Local injectivity of a holomorphic function with nonzero derivative. -/
private lemma ko_injOn_ball {φ : ℂ → ℂ} {q : ℂ} {r : ℝ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (ball q r)) (hd : deriv φ q ≠ 0) :
    ∃ r' > (0:ℝ), r' ≤ r ∧ InjOn φ (ball q r') := by
  have hs : HasStrictDerivAt φ (deriv φ q) q :=
    (hφ.analyticAt (ball_mem_nhds q hr)).hasStrictDerivAt
  set e := (hs.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph φ with he
  have hqs : q ∈ e.source := (hs.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hqs)
  refine ⟨min r ε, lt_min hr hε, min_le_left _ _, ?_⟩
  have hinj : InjOn e e.source := e.injOn
  exact (hinj.mono ((ball_subset_ball (min_le_right _ _)).trans hεs))

/-- The Koenigs series `φ = lim μⁿ (hⁿ - q)` for a contracting `h` with `h'(q) = 1/μ`. -/
private lemma ko_koenigs_series {h : ℂ → ℂ} {q : ℂ} {μ κ C r : ℝ} (hμ : 1 < μ) (hr : 0 < r)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hμκ : μ * κ ^ 2 < 1) (hC : 0 ≤ C)
    (hdiff : DifferentiableOn ℂ h (ball q r)) (hhq : h q = q) (hder : HasDerivAt h (μ:ℂ)⁻¹ q)
    (hcontr : ∀ w ∈ ball q r, ‖h w - q‖ ≤ κ * ‖w - q‖)
    (hquad : ∀ w ∈ ball q r, ‖(w - q) - μ * (h w - q)‖ ≤ C * ‖h w - q‖ ^ 2) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball q r) ∧ φ q = 0 ∧ deriv φ q = 1 ∧
      ∀ w ∈ ball q r, φ (h w) = φ w / μ := by
  have hμpos : 0 < μ := by linarith
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  set U := ball q r with hU
  have hUo : IsOpen U := isOpen_ball
  have hqU : q ∈ U := mem_ball_self hr
  have hmaps : MapsTo h U U := by
    intro w hw
    have hc := hcontr w hw
    rw [hU, mem_ball, dist_eq_norm] at hw ⊢
    calc ‖h w - q‖ ≤ κ * ‖w - q‖ := hc
      _ ≤ 1 * ‖w - q‖ := by gcongr
      _ < r := by simpa using hw
  have hit_maps : ∀ n, MapsTo h^[n] U U := fun n => hmaps.iterate n
  have hit_diff : ∀ n, DifferentiableOn ℂ h^[n] U := by
    intro n
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih => rw [Function.iterate_succ]; exact ih.comp hdiff hmaps
  have hit_bound : ∀ n, ∀ w ∈ U, ‖h^[n] w - q‖ ≤ κ ^ n * ‖w - q‖ := by
    intro n
    induction n with
    | zero => intro w hw; simp
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply']
      calc ‖h (h^[n] w) - q‖ ≤ κ * ‖h^[n] w - q‖ := hcontr _ (hit_maps n hw)
        _ ≤ κ * (κ ^ n * ‖w - q‖) := by gcongr; exact ih w hw
        _ = κ ^ (n+1) * ‖w - q‖ := by ring
  have hit_q : ∀ n, h^[n] q = q := fun n => Function.iterate_fixed hhq n
  set ψ : ℕ → ℂ → ℂ := fun n w => (μ:ℂ) ^ n * (h^[n] w - q) with hψ
  set f : ℕ → ℂ → ℂ := fun n w => ψ (n+1) w - ψ n w with hf
  set u : ℕ → ℝ := fun n => C * r ^ 2 * κ ^ 2 * (μ * κ ^ 2) ^ n with hu
  have hu_sum : Summable u :=
    (summable_geometric_of_lt_one (by positivity) hμκ).mul_left _
  have hf_bound : ∀ n, ∀ w ∈ U, ‖f n w‖ ≤ u n := by
    intro n w hw
    have hz := hit_maps n hw
    have hf_eq : f n w = -((μ:ℂ) ^ n * ((h^[n] w - q) - μ * (h (h^[n] w) - q))) := by
      simp only [hf, hψ, Function.iterate_succ_apply']; ring
    rw [hf_eq, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hμpos]
    have h1 := hquad _ hz
    have h2 : ‖h (h^[n] w) - q‖ ≤ κ ^ (n+1) * r := by
      rw [← Function.iterate_succ_apply' h n w]
      calc ‖h^[n+1] w - q‖ ≤ κ ^ (n+1) * ‖w - q‖ := hit_bound (n+1) w hw
        _ ≤ κ ^ (n+1) * r := by
          gcongr; rw [hU, mem_ball, dist_eq_norm] at hw; exact hw.le
    calc μ ^ n * ‖(h^[n] w - q) - μ * (h (h^[n] w) - q)‖
        ≤ μ ^ n * (C * (κ ^ (n+1) * r) ^ 2) := by
          gcongr
          calc _ ≤ C * ‖h (h^[n] w) - q‖ ^ 2 := h1
            _ ≤ C * (κ ^ (n+1) * r) ^ 2 := by gcongr
      _ = u n := by simp only [hu]; ring
  have hψ_diff : ∀ m, DifferentiableOn ℂ (ψ m) U := fun m =>
    ((hit_diff m).sub_const q).const_mul _
  have hf_diff : ∀ n, DifferentiableOn ℂ (f n) U := fun n => (hψ_diff (n+1)).sub (hψ_diff n)
  set S : ℂ → ℂ := fun w => ∑' n, f n w with hS
  have hS_diff : DifferentiableOn ℂ S U :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum hf_diff hUo hf_bound
  refine ⟨fun w => (w - q) + S w, ?_, ?_, ?_, ?_⟩
  · exact (differentiableOn_id.sub_const q).add hS_diff
  · have : ∀ n, f n q = 0 := by intro n; simp [hf, hψ, hit_q, hhq]
    simp [hS, this]
  · have hψ_der : ∀ n, HasDerivAt (ψ n) 1 q := by
      intro n
      have h1 := HasDerivAt.iterate q hder hhq n
      have h2 := (h1.sub_const q).const_mul ((μ:ℂ) ^ n)
      convert h2 using 1
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hμ0)]
    have hf_der : ∀ n, deriv (f n) q = 0 := by
      intro n
      have := (hψ_der (n+1)).sub (hψ_der n)
      rw [sub_self] at this
      exact this.deriv
    have hS_der : deriv S q = 0 := by
      have := Complex.hasSum_deriv_of_summable_norm hu_sum hf_diff hUo hf_bound hqU
      simp only [hf_der] at this
      exact (hasSum_zero.unique this).symm
    have hSd : HasDerivAt S 0 q := by
      have := (hS_diff.differentiableAt (hUo.mem_nhds hqU)).hasDerivAt
      rwa [hS_der] at this
    have := ((hasDerivAt_id q).sub_const q).add hSd
    rw [add_zero] at this
    exact this.deriv
  · intro w hw
    have hsum : Summable (fun n => f n w) :=
      Summable.of_norm_bounded hu_sum (fun n => hf_bound n w hw)
    have hshift : ∀ n, f n (h w) = f (n+1) w / μ := by
      intro n
      simp only [hf, hψ, ← Function.iterate_succ_apply]
      field_simp
      ring
    have h1 : S (h w) = (S w - f 0 w) / μ := by
      simp only [hS, hshift]
      rw [tsum_div_const, hsum.tsum_eq_zero_add]
      ring
    have hf0 : f 0 w = μ * (h w - q) - (w - q) := by simp [hf, hψ]
    simp only [h1, hf0]
    field_simp
    ring

theorem polynomial_koenigs {p : Polynomial ℂ} {q : ℂ} {μ : ℝ} (hμ : 1 < μ)
    (hq : p.eval q = q) (hd : p.derivative.eval q = (μ : ℂ)) :
    ∃ r > (0:ℝ), ∃ φ h : ℂ → ℂ,
      DifferentiableOn ℂ φ (ball q r) ∧ InjOn φ (ball q r) ∧ φ q = 0 ∧ deriv φ q = 1 ∧
      DifferentiableOn ℂ h (ball q r) ∧ h q = q ∧ MapsTo h (ball q r) (ball q r) ∧
      InjOn p.eval (ball q r) ∧
      (∀ w ∈ ball q r, p.eval (h w) = w) ∧
      (∀ w ∈ ball q r, φ (h w) = φ w / μ) ∧
      (∀ w ∈ ball q r, ‖h w - q‖ ≤ 2 / (μ + 1) * ‖w - q‖) := by
  have hμpos : 0 < μ := by linarith
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  obtain ⟨C₁, hC₁0, hC₁⟩ := ko_poly_quad p q
  rw [hq, hd] at hC₁
  have hpd : HasStrictDerivAt (fun x => p.eval x) (μ : ℂ) q := by
    simpa [hd] using Polynomial.hasStrictDerivAt p q
  set e := (hpd.hasStrictFDerivAt_equiv hμ0).toOpenPartialHomeomorph (fun x => p.eval x) with he
  have he_coe : ∀ z, e z = p.eval z := fun z => rfl
  have hq_src : q ∈ e.source :=
    (hpd.hasStrictFDerivAt_equiv hμ0).mem_toOpenPartialHomeomorph_source
  have hq_tgt : q ∈ e.target := by
    have := e.map_source hq_src
    rwa [he_coe, hq] at this
  have hhq : e.symm q = q := by
    have := e.left_inv hq_src
    rwa [he_coe, hq] at this
  have hcont : ContinuousAt e.symm q := e.continuousAt_symm hq_tgt
  set κ : ℝ := 2 / (μ + 1) with hκ
  set δ : ℝ := min 1 ((μ - 1) / (2 * (C₁ + 1))) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hCδ : C₁ * δ ≤ (μ - 1) / 2 := by
    have h1 : δ ≤ (μ - 1) / (2 * (C₁ + 1)) := min_le_right _ _
    have h2 : (C₁ + 1) * δ ≤ (μ - 1) / 2 := by
      calc (C₁ + 1) * δ ≤ (C₁ + 1) * ((μ - 1) / (2 * (C₁ + 1))) := by gcongr
        _ = (μ - 1) / 2 := by field_simp
    nlinarith
  have hev : ∀ᶠ w in 𝓝 q, w ∈ e.target ∧ w ∈ e.source ∧
      p.derivative.eval (e.symm w) ≠ 0 ∧ ‖e.symm w - q‖ < δ := by
    have h1 : ∀ᶠ w in 𝓝 q, w ∈ e.target := e.open_target.mem_nhds hq_tgt
    have h2 : ∀ᶠ w in 𝓝 q, w ∈ e.source := e.open_source.mem_nhds hq_src
    have h3 : ∀ᶠ z in 𝓝 q, p.derivative.eval z ≠ 0 ∧ ‖z - q‖ < δ := by
      refine ((Polynomial.continuous _).continuousAt.eventually_ne
        (by rw [hd]; exact hμ0)).and ?_
      filter_upwards [ball_mem_nhds q hδpos] with z hz
      rwa [mem_ball, dist_eq_norm] at hz
    have h3' : ∀ᶠ w in 𝓝 q, p.derivative.eval (e.symm w) ≠ 0 ∧ ‖e.symm w - q‖ < δ := by
      have := hcont.tendsto
      rw [hhq] at this
      exact this.eventually h3
    filter_upwards [h1, h2, h3'] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hright : ∀ w ∈ ball q r₀, p.eval (e.symm w) = w :=
    fun w hw => e.right_inv (hball w hw).1
  have hderw : ∀ w ∈ ball q r₀, HasDerivAt e.symm (p.derivative.eval (e.symm w))⁻¹ w :=
    fun w hw => e.hasDerivAt_symm (hball w hw).1 (hball w hw).2.2.1
      (Polynomial.hasDerivAt p (e.symm w))
  have hdiff : DifferentiableOn ℂ e.symm (ball q r₀) :=
    fun w hw => (hderw w hw).differentiableAt.differentiableWithinAt
  have hder : HasDerivAt e.symm (μ : ℂ)⁻¹ q := by
    have := hderw q (mem_ball_self hr₀)
    rwa [hhq, hd] at this
  have hquad : ∀ w ∈ ball q r₀,
      ‖(w - q) - μ * (e.symm w - q)‖ ≤ C₁ * ‖e.symm w - q‖ ^ 2 := by
    intro w hw
    have h1 := hC₁ (e.symm w) ((hball w hw).2.2.2.le.trans hδ1)
    rwa [hright w hw] at h1
  have hcontr : ∀ w ∈ ball q r₀, ‖e.symm w - q‖ ≤ κ * ‖w - q‖ := by
    intro w hw
    have h1 := hquad w hw
    have h2 := (hball w hw).2.2.2
    set z := e.symm w
    have h3 : μ * ‖z - q‖ ≤ ‖w - q‖ + C₁ * ‖z - q‖ ^ 2 := by
      have e1 : (μ:ℂ) * (z - q) = (w - q) - ((w - q) - μ * (z - q)) := by ring
      have := norm_sub_le (w - q) ((w - q) - μ * (z - q))
      rw [← e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμpos] at this
      linarith
    have h4 : C₁ * ‖z - q‖ ^ 2 ≤ (μ - 1) / 2 * ‖z - q‖ := by
      have : C₁ * ‖z - q‖ ≤ C₁ * δ := by gcongr
      nlinarith [norm_nonneg (z - q)]
    rw [hκ, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by linarith)]; linarith
  have hμκ : μ * κ ^ 2 < 1 := by
    rw [hκ, div_pow, mul_div_assoc', div_lt_one (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hμ) (sub_pos.mpr hμ)]
  obtain ⟨φ, hφdiff, hφq, hφder, hφfun⟩ :=
    ko_koenigs_series hμ hr₀ hκ0 hκ1 hμκ hC₁0 hdiff hhq hder hcontr hquad
  obtain ⟨r, hr, hrr₀, hinj⟩ := ko_injOn_ball hr₀ hφdiff (by rw [hφder]; exact one_ne_zero)
  have hsub : ball q r ⊆ ball q r₀ := ball_subset_ball hrr₀
  refine ⟨r, hr, φ, e.symm, hφdiff.mono hsub, hinj, hφq, hφder, hdiff.mono hsub, hhq, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have h1 := hcontr w (hsub hw)
    rw [mem_ball, dist_eq_norm] at hw ⊢
    calc ‖e.symm w - q‖ ≤ κ * ‖w - q‖ := h1
      _ ≤ 1 * ‖w - q‖ := by gcongr
      _ < r := by simpa using hw
  · have : InjOn e e.source := e.injOn
    exact this.mono (fun w hw => (hball w (hsub hw)).2.1)
  · exact fun w hw => hright w (hsub hw)
  · exact fun w hw => hφfun w (hsub hw)
  · intro w hw
    exact hcontr w (hsub hw)

/-- A holomorphic germ commuting with division by `μ > 1` is linear. -/
theorem koenigs_linear_of_scaling {χ : ℂ → ℂ} {μ : ℝ} (hμ : 1 < μ) {r : ℝ} (hr : 0 < r)
    (hχ : DifferentiableOn ℂ χ (ball (0:ℂ) r)) (h0 : χ 0 = 0)
    (heq : ∀ ζ ∈ ball (0:ℂ) r, χ (ζ / μ) = χ ζ / μ) :
    ∀ ζ ∈ ball (0:ℂ) r, χ ζ = deriv χ 0 * ζ := by
  intro ζ hζ
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · simp [h0]
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : μ ≠ 0)
  set c : ℂ := (μ : ℂ)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero hμ0
  have hcn : ‖c‖ < 1 := by
    rw [hc, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact inv_lt_one_of_one_lt₀ hμ
  have hiter : ∀ n : ℕ, ζ * c ^ n ∈ ball (0:ℂ) r ∧ χ (ζ * c ^ n) = χ ζ * c ^ n := by
    intro n
    induction n with
    | zero => simp [hζ]
    | succ n ih =>
      obtain ⟨hmem, heqn⟩ := ih
      have h1 : ζ * c ^ (n+1) = (ζ * c ^ n) / μ := by
        rw [pow_succ, hc]; field_simp
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff] at hmem hζ ⊢
        rw [norm_mul, norm_pow]
        calc ‖ζ‖ * ‖c‖ ^ (n+1) ≤ ‖ζ‖ * 1 := by
              gcongr; exact pow_le_one₀ (norm_nonneg _) hcn.le
          _ < r := by simpa using hζ
      · rw [h1, heq _ hmem, heqn, pow_succ, hc]; field_simp
  have hd : HasDerivAt χ (deriv χ 0) 0 :=
    (hχ.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have htend : Tendsto (fun n : ℕ => ζ * c ^ n) atTop (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hcn).const_mul ζ
      simpa using this
    · simp only [mem_compl_iff, mem_singleton_iff]
      exact mul_ne_zero hζ0 (pow_ne_zero _ hc0)
  have h2 := hslope.comp htend
  have hconst : (slope χ 0 ∘ fun n : ℕ => ζ * c ^ n) = fun _ => χ ζ / ζ := by
    funext n
    simp only [Function.comp, slope_def_field, h0, sub_zero, (hiter n).2]
    have : c ^ n ≠ 0 := pow_ne_zero _ hc0
    field_simp
  rw [hconst] at h2
  have := tendsto_nhds_unique tendsto_const_nhds h2
  exact (div_eq_iff hζ0).mp this

end Submission.Obl.equator_fatou_free_points_accumulate
