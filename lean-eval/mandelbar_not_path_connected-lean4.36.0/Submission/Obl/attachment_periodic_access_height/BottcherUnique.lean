import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.BottcherChart

/-!
# Uniqueness of the Böttcher coordinate, and the parameter map

Any holomorphic `b` on `bdom c` with `b (f_c w) = conj (b w) ^ 2` and `b w / w → 1` is
`bott c` (`eqOn_bott_of_boettcher`); in particular the coordinate of o067 is `bott c`.
`ppar c = bott c c` is continuous off the Mandelbar set, has modulus `exp (2 * green c 0)`
there, and the critical orbit is asymptotic to the squaring orbit of `ppar c`.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma norm_le_norm_tantibar {c w : ℂ} (hw : escR c ≤ ‖w‖) : ‖w‖ ≤ ‖Tantibar c w‖ := by
  have h2 : 2 ≤ ‖w‖ := (two_le_escR c).trans hw
  have := norm_tantibar_ge_of_escR_le hw
  nlinarith

/-- A solution of `q ∘ f_c = conj q ^ 2` close to `1` near infinity is `1`. -/
lemma eq_one_of_conj_sq {c : ℂ} {R : ℝ} (hR : escR c ≤ R) {q : ℂ → ℂ}
    (hq : ∀ w, R ≤ ‖w‖ → q (Tantibar c w) = conj (q w) ^ 2)
    (hq1 : ∀ w, R ≤ ‖w‖ → ‖q w - 1‖ ≤ 1 / 2) : ∀ w, R ≤ ‖w‖ → q w = 1 := by
  intro w hw
  have hit : ∀ n, R ≤ ‖(Tantibar c)^[n] w‖ := by
    intro n
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ih.trans (norm_le_norm_tantibar (hR.trans ih))
  have hgrow : ∀ n, (3 / 2 : ℝ) ^ n * ‖q w - 1‖ ≤ ‖q ((Tantibar c)^[n] w) - 1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', hq _ (hit n)]
      have hx : ‖q ((Tantibar c)^[n] w) - 1‖ ≤ 1 / 2 := hq1 _ (hit n)
      set x := q ((Tantibar c)^[n] w)
      have h1 : ‖conj x ^ 2 - 1‖ = ‖x - 1‖ * ‖x + 1‖ := by
        rw [show conj x ^ 2 - 1 = conj ((x - 1) * (x + 1)) by simp; ring, Complex.norm_conj,
          norm_mul]
      have h2 : 3 / 2 ≤ ‖x + 1‖ := by
        have := norm_sub_le (x + 1) (x - 1)
        rw [show x + 1 - (x - 1) = 2 by ring, Complex.norm_two] at this
        linarith
      rw [h1, pow_succ]
      have := norm_nonneg (x - 1)
      nlinarith
  by_contra hne
  have hpos : 0 < ‖q w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖q w - 1‖) (by norm_num : (1 : ℝ) < 3 / 2)
  have h1 := hgrow n
  have h2 := hq1 _ (hit n)
  rw [div_lt_iff₀ hpos] at hn
  linarith

lemma isConnected_norm_gt {r : ℝ} (hr : 0 ≤ r) : IsConnected {z : ℂ | r < ‖z‖} := by
  have himg : {z : ℂ | r < ‖z‖} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi r ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      refine ⟨(‖z‖, z.arg), ⟨hz, trivial⟩, ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I z
    · rintro ⟨⟨ρ, t⟩, ⟨hρ, -⟩, rfl⟩
      show r < ‖(ρ : ℂ) * Complex.exp (t * Complex.I)‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_of_le_of_lt hr hρ)]
      exact hρ
  rw [himg]
  refine (isConnected_Ioi.prod isConnected_univ).image _ (Continuous.continuousOn ?_)
  exact (continuous_ofReal.comp continuous_fst).mul
    ((continuous_ofReal.comp continuous_snd).mul continuous_const).cexp

lemma isConnected_bdom (c : ℂ) : IsConnected (bdom c) := by
  obtain ⟨hs, ht, -, -, -⟩ := bchart_spec c
  rw [← hs, ← (bchart c).symm_image_target_eq_source]
  have hconn : IsConnected (bchart c).target := ht ▸ isConnected_norm_gt (Real.exp_pos _).le
  exact hconn.image _ (bchart c).continuousOn_symm

lemma mem_bdom_of_large {c w : ℂ} (hw : max (escR c) (Real.exp (green c 0 + 2)) ≤ ‖w‖) :
    w ∈ bdom c := by
  have h1 : escR c ≤ ‖w‖ := (le_max_left _ _).trans hw
  have h2 : Real.exp (green c 0 + 2) ≤ ‖w‖ := (le_max_right _ _).trans hw
  have habs := abs_green_sub_log_le h1
  rw [abs_le] at habs
  have hpos : 0 < ‖w‖ := by linarith [escR_pos c]
  have : green c 0 + 2 ≤ Real.log ‖w‖ := by
    rw [Real.le_log_iff_exp_le hpos]; exact h2
  show green c 0 < green c w
  linarith [habs.1]

/-- Uniqueness of the Böttcher coordinate. -/
theorem eqOn_bott_of_boettcher {c : ℂ} {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b (bdom c))
    (hfe : ∀ w ∈ bdom c, b (Tantibar c w) = conj (b w) ^ 2)
    (hnorm : Tendsto (fun w => b w / w) (cocompact ℂ) (𝓝 1)) : EqOn b (bott c) (bdom c) := by
  set q : ℂ → ℂ := fun w => b w / bott c w
  have hq : Tendsto q (cocompact ℂ) (𝓝 1) := by
    have h := hnorm.div (tendsto_bott_div c) one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with w hw
    have hw0 : w ≠ 0 := hw
    simp only [q, Pi.div_apply]
    by_cases hb0 : bott c w = 0
    · simp [hb0]
    · field_simp
  -- a radius where everything holds
  have hev : ∀ᶠ w in cocompact ℂ, ‖q w - 1‖ ≤ 1 / 2 := by
    have := hq.eventually (Metric.closedBall_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    exact this.mono fun w hw => by rwa [dist_eq_norm] at hw
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hev
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R := max (max (escR c) (Real.exp (green c 0 + 2))) (R₀ + 1)
  have hRbig : ∀ w, R ≤ ‖w‖ → w ∈ bdom c ∧ ‖q w - 1‖ ≤ 1 / 2 := by
    intro w hw
    refine ⟨mem_bdom_of_large ((le_max_left _ _).trans hw), hKs ?_⟩
    intro hwK
    have := hR₀ hwK
    rw [mem_closedBall_zero_iff] at this
    linarith [le_max_right (max (escR c) (Real.exp (green c 0 + 2))) (R₀ + 1)]
  have hRe : escR c ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hq1 : ∀ w, R ≤ ‖w‖ → q w = 1 := by
    refine eq_one_of_conj_sq hRe (fun w hw => ?_) (fun w hw => (hRbig w hw).2)
    have hwd := (hRbig w hw).1
    simp only [q]
    rw [hfe w hwd, bott_tantibar hwd, map_div₀, div_pow]
  -- identity theorem
  have han1 : AnalyticOnNhd ℂ b (bdom c) := hb.analyticOnNhd (isOpen_bdom c)
  have han2 : AnalyticOnNhd ℂ (bott c) (bdom c) :=
    (differentiableOn_bott c).analyticOnNhd (isOpen_bdom c)
  set w₀ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hw₀ : ‖w₀‖ = R + 1 := by
    simp only [w₀, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by linarith [escR_pos c])
  have hw₀d : w₀ ∈ bdom c := (hRbig w₀ (by linarith)).1
  have hevq : b =ᶠ[𝓝 w₀] bott c := by
    have hopen : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds (show R < ‖w₀‖ by rw [hw₀]; linarith)] with w hw
    have hw' : R ≤ ‖w‖ := le_of_lt hw
    have h1 := hq1 w hw'
    have hne := bott_ne_zero (hRbig w hw').1
    simp only [q] at h1
    rwa [div_eq_one_iff_eq hne] at h1
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 (isConnected_bdom c).isPreconnected
    hw₀d hevq

/-- For a Mandelbar parameter, an o067-type coordinate on the escaping set is `bott c`. -/
theorem eqOn_bott_of_escaping_boettcher {c : ℂ} (hc : c ∈ Mandelbar) {b : ℂ → ℂ}
    (hb : AnalyticOnNhd ℂ b {w | ¬ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M})
    (hfe : ∀ w, (¬ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M) →
      b (Tantibar c w) = conj (b w) ^ 2)
    (hnorm : Tendsto (fun w => b w / w) (cocompact ℂ) (𝓝 1)) :
    ∀ w, (¬ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M) → b w = bott c w := by
  have hset : {w | ¬ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} = bdom c := by
    ext w; exact (mem_bdom_iff_escapes hc).symm
  intro w hw
  refine eqOn_bott_of_boettcher ?_ (fun v hv => hfe v ((mem_bdom_iff_escapes hc).mp hv)) hnorm
    ((mem_bdom_iff_escapes hc).mpr hw)
  rw [← hset]
  exact hb.differentiableOn

/-! ### The parameter map -/

/-- The parameter Böttcher map `c ↦ φ_c(c)`. -/
noncomputable def ppar (c : ℂ) : ℂ := bott c c

lemma green_zero_pos {c : ℂ} (hc : c ∉ Mandelbar) : 0 < green c 0 := by
  rw [mem_mandelbar_iff_green] at hc
  exact lt_of_le_of_ne (green_nonneg c 0) (Ne.symm hc)

lemma green_param {c : ℂ} : green c c = 2 * green c 0 := by
  have := green_tantibar c 0
  simpa [Tantibar] using this

lemma param_mem_bdom {c : ℂ} (hc : c ∉ Mandelbar) : c ∈ bdom c := by
  show green c 0 < green c c
  rw [green_param]
  linarith [green_zero_pos hc]

lemma norm_ppar {c : ℂ} (hc : c ∉ Mandelbar) : ‖ppar c‖ = Real.exp (2 * green c 0) := by
  rw [ppar, norm_bott (param_mem_bdom hc), green_param]

lemma one_lt_norm_ppar {c : ℂ} (hc : c ∉ Mandelbar) : 1 < ‖ppar c‖ := by
  rw [norm_ppar hc, Real.one_lt_exp_iff]
  linarith [green_zero_pos hc]

theorem continuousOn_ppar : ContinuousOn ppar Mandelbarᶜ := by
  intro c hc
  have hd : (c, c) ∈ {p : ℂ × ℂ | p.2 ∈ bdom p.1} := param_mem_bdom hc
  have h1 : ContinuousAt (fun p : ℂ × ℂ => bott p.1 p.2) (c, c) :=
    continuousOn_bott_joint.continuousAt (isOpen_bdomSet.mem_nhds hd)
  have h2 : ContinuousAt (fun x : ℂ => (x, x)) c := continuous_id.prodMk continuous_id |>.continuousAt
  exact (ContinuousAt.comp (g := fun p : ℂ × ℂ => bott p.1 p.2) (f := fun x : ℂ => (x, x))
    h1 h2).continuousWithinAt

lemma iterate_mem_bdom {c w : ℂ} (hw : w ∈ bdom c) (n : ℕ) : (Tantibar c)^[n] w ∈ bdom c := by
  induction n with
  | zero => exact hw
  | succ n ih => rw [iterate_succ_apply']; exact tantibar_mem_bdom ih

lemma bott_iterate {c w : ℂ} (hw : w ∈ bdom c) (n : ℕ) :
    bott c ((Tantibar c)^[n] w) = (fun z : ℂ => conj z ^ 2)^[n] (bott c w) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', bott_tantibar (iterate_mem_bdom hw n), ih,
      iterate_succ_apply']

lemma tendsto_cocompact_iterate {c w : ℂ} (hw : w ∈ bdom c) :
    Tendsto (fun n => (Tantibar c)^[n] w) atTop (cocompact ℂ) := by
  have hg : 0 < green c w := lt_of_le_of_lt (green_nonneg c 0) hw
  rw [← Metric.cobounded_eq_cocompact, tendsto_norm_atTop_iff_cobounded.symm]
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt
    ((max (Real.log (max M 1) + 1) (T0 c)) / green c w) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hg] at hN
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hgn : green c ((Tantibar c)^[n] w) = 2 ^ n * green c w := green_iterate c w n
  have hpow : (2 : ℝ) ^ N * green c w ≤ 2 ^ n * green c w :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hg.le
  by_cases hv : escR c ≤ ‖(Tantibar c)^[n] w‖
  · have habs := abs_green_sub_log_le hv
    rw [abs_le] at habs
    have hvpos : 0 < ‖(Tantibar c)^[n] w‖ := by linarith [escR_pos c]
    have hlog : Real.log (max M 1) < Real.log ‖(Tantibar c)^[n] w‖ := by
      have := le_max_left (Real.log (max M 1) + 1) (T0 c)
      linarith [habs.1]
    have := (Real.log_lt_log_iff (by positivity) hvpos).mp hlog
    linarith [le_max_left M 1]
  · push Not at hv
    have h1 := green_le_of_norm_lt hv
    have h2 := le_max_right (Real.log (max M 1) + 1) (T0 c)
    have hT0 : T0 c = Real.log (escR c) + greenConst c + 2 := rfl
    linarith

/-- The critical orbit is asymptotic to the squaring orbit of `ppar c`. -/
theorem tendsto_orbit_div_ppar {c : ℂ} (hc : c ∉ Mandelbar) :
    Tendsto (fun n : ℕ => (Tantibar c)^[n] c / (fun z : ℂ => conj z ^ 2)^[n] (ppar c))
      atTop (𝓝 1) := by
  have hcd := param_mem_bdom hc
  have h1 := (tendsto_bott_div c).comp (tendsto_cocompact_iterate hcd)
  have h2 := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp, ppar]
  rw [← bott_iterate hcd n, inv_div]

end Submission.Obl.attachment_periodic_access_height
