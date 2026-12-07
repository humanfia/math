import Submission.Port.RealIrreducible
import ChallengeDeps
import Submission.Obl.equator_fatou_free_points_accumulate.Koenigs

/-!
# Koenigs coordinates for `f(w) = conj w ^ 2 + c` at a repelling fixed point

At a fixed point `q` of `f = Tantibar c` with `μ = 4‖q‖² > 1` (the multiplier of the holomorphic
map `f ∘ f = p`, `p w = (w² + conj c)² + c`), the local inverse branch `g = f ∘ h` of `f` (with `h`
the local inverse of `p` from `polynomial_koenigs`) is, in the Koenigs coordinate `φ` of `h`, the
antilinear map `ζ ↦ B * conj ζ` with `‖B‖² = 1/μ`.
-/

open Set Filter Topology Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

/-- `f ∘ f` is the polynomial `(X² + conj c)² + c`. -/
private lemma kf_poly_eval (c w : ℂ) :
    ((Polynomial.X ^ 2 + Polynomial.C (starRingEnd ℂ c)) ^ 2 + Polynomial.C c).eval w =
      Tantibar c (Tantibar c w) := by
  simp [Tantibar, map_add, map_pow]

/-- The derivative of `(X² + conj c)² + c`. -/
private lemma kf_poly_deriv (c w : ℂ) :
    ((Polynomial.X ^ 2 + Polynomial.C (starRingEnd ℂ c)) ^ 2 +
      Polynomial.C c).derivative.eval w = 4 * w * (w ^ 2 + starRingEnd ℂ c) := by
  simp [Polynomial.derivative_pow]
  ring

/-- **Koenigs coordinates for the inverse branch of `f` at a repelling fixed point.** -/
theorem tantibar_koenigs {c q : ℂ} (hq : Tantibar c q = q) (hμ : 1 < 4 * ‖q‖ ^ 2) :
    ∃ N : Set ℂ, ∃ φ g : ℂ → ℂ, ∃ B : ℂ,
      IsOpen N ∧ q ∈ N ∧
      ContinuousOn φ N ∧ InjOn φ N ∧ φ q = 0 ∧ (∀ w ∈ N, ‖w - q‖ ≤ 2 * ‖φ w‖) ∧
      ContinuousOn g N ∧ MapsTo g N N ∧ g q = q ∧
      (∀ w ∈ N, Tantibar c (g w) = w) ∧
      (∀ w ∈ N, φ (g w) = B * starRingEnd ℂ (φ w)) ∧
      0 < ‖B‖ ∧ ‖B‖ < 1 := by
  set μ : ℝ := 4 * ‖q‖ ^ 2 with hμdef
  have hμpos : 0 < μ := by linarith
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  set p : Polynomial ℂ :=
    (Polynomial.X ^ 2 + Polynomial.C (starRingEnd ℂ c)) ^ 2 + Polynomial.C c with hpdef
  have hpf : ∀ w, p.eval w = Tantibar c (Tantibar c w) := fun w => kf_poly_eval c w
  have hq' : q ^ 2 + starRingEnd ℂ c = starRingEnd ℂ q := by
    have := congrArg (starRingEnd ℂ) hq
    simpa [Tantibar, map_add, map_pow] using this
  have hpq : p.eval q = q := by rw [hpf, hq, hq]
  have hpd : p.derivative.eval q = (μ : ℂ) := by
    rw [hpdef, kf_poly_deriv, hq', hμdef, mul_assoc, Complex.mul_conj']
    push_cast
    ring
  obtain ⟨r, hr, φ, h, hφd, hφinj, hφq, hφder, hhd, hhq, hhmaps, hpinj, hph, hφh, hhcontr⟩ :=
    polynomial_koenigs hμ hpq hpd
  set f : ℂ → ℂ := Tantibar c with hfdef
  have hfcont : Continuous f := by
    show Continuous (fun z => (starRingEnd ℂ z) ^ 2 + c)
    exact (Complex.continuous_conj.pow 2).add continuous_const
  obtain ⟨ρ₀, hρ₀, hρ₀f⟩ := Metric.continuousAt_iff.mp hfcont.continuousAt r hr
  set ρ := min ρ₀ r with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ hr
  have hρr : ρ ≤ r := min_le_right _ _
  have hfball : ∀ u ∈ ball q ρ, f u ∈ ball q r := by
    intro u hu
    have := hρ₀f (lt_of_lt_of_le hu (min_le_left _ _))
    rw [hq] at this
    exact this
  have hκ0 : 0 ≤ 2 / (μ + 1) := by positivity
  have hκ1 : 2 / (μ + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hhball : ∀ s ≤ r, ∀ w ∈ ball q s, h w ∈ ball q s := by
    intro s hs w hw
    have hwr : w ∈ ball q r := ball_subset_ball hs hw
    have := hhcontr w hwr
    rw [mem_ball, dist_eq_norm] at hw ⊢
    calc ‖h w - q‖ ≤ 2 / (μ + 1) * ‖w - q‖ := this
      _ ≤ 1 * ‖w - q‖ := by gcongr
      _ < s := by simpa using hw
  have hpf_comm : ∀ v, p.eval (f v) = f (p.eval v) := by intro v; rw [hpf, hpf]
  have hcomm : ∀ u ∈ ball q ρ, h (f u) = f (h u) := by
    intro u hu
    have hur : u ∈ ball q r := ball_subset_ball hρr hu
    have hfu : f u ∈ ball q r := hfball u hu
    have hhu : h u ∈ ball q ρ := hhball ρ hρr u hu
    have hfhu : f (h u) ∈ ball q r := hfball _ hhu
    apply hpinj (hhmaps hfu) hfhu
    show p.eval (h (f u)) = p.eval (f (h u))
    rw [hph _ hfu, hpf_comm, hph _ hur]
  set g : ℂ → ℂ := fun w => f (h w) with hgdef
  have hgq : g q = q := by simp only [hgdef, hhq, hq]
  have hfg : ∀ w ∈ ball q r, f (g w) = w := by
    intro w hw
    show f (f (h w)) = w
    rw [← hpf]
    exact hph w hw
  have hhg : ∀ w ∈ ball q ρ, h (g w) = g (h w) := fun w hw =>
    hcomm (h w) (hhball ρ hρr w hw)
  have hgg : ∀ w ∈ ball q ρ, g (g w) = h w := by
    intro w hw
    have hhw : h w ∈ ball q r := hhmaps (ball_subset_ball hρr hw)
    show f (h (g w)) = h w
    rw [hhg w hw]
    show f (f (h (h w))) = h w
    rw [← hpf, hph _ hhw]
  set Θ : ℂ → ℂ := fun w => starRingEnd ℂ (φ (g w)) with hΘdef
  have hΘq : Θ q = 0 := by simp only [hΘdef, hgq, hφq, map_zero]
  have hgball : ∀ w ∈ ball q ρ, g w ∈ ball q r := fun w hw => hfball _ (hhball ρ hρr w hw)
  have hΘh : ∀ w ∈ ball q ρ, Θ (h w) = Θ w / μ := by
    intro w hw
    simp only [hΘdef]
    rw [← hhg w hw, hφh _ (hgball w hw), map_div₀, Complex.conj_ofReal]
  have hΘdiff : DifferentiableAt ℂ Θ q := by
    have hkey : Θ = (starRingEnd ℂ ∘ φ ∘ starRingEnd ℂ) ∘
        (fun w => h w ^ 2 + starRingEnd ℂ c) := by
      funext w
      simp [hΘdef, hgdef, hfdef, Tantibar, map_add, map_pow]
    rw [hkey]
    have hhq_d : DifferentiableAt ℂ h q := hhd.differentiableAt (ball_mem_nhds q hr)
    have hφq_d : DifferentiableAt ℂ φ q := hφd.differentiableAt (ball_mem_nhds q hr)
    have h1 : DifferentiableAt ℂ (starRingEnd ℂ ∘ φ ∘ starRingEnd ℂ) (starRingEnd ℂ q) :=
      hφq_d.conj_conj
    have h2 : DifferentiableAt ℂ (fun w => h w ^ 2 + starRingEnd ℂ c) q :=
      (hhq_d.pow 2).add_const _
    have h3 : (fun w => h w ^ 2 + starRingEnd ℂ c) q = starRingEnd ℂ q := by
      simp only [hhq]; exact hq'
    rw [← h3] at h1
    exact h1.comp q h2
  set a := deriv Θ q with hadef
  have hΘa : HasDerivAt Θ a q := hΘdiff.hasDerivAt
  have hφ1 : HasDerivAt φ 1 q := by
    have := (hφd.differentiableAt (ball_mem_nhds q hr)).hasDerivAt
    rwa [hφder] at this
  have hlin : ∀ w ∈ ball q ρ, Θ w = a * φ w := by
    intro w hw
    rcases eq_or_ne w q with rfl | hwq
    · rw [hΘq, hφq, mul_zero]
    have hit : ∀ n : ℕ, h^[n] w ∈ ball q ρ ∧ h^[n] w ≠ q ∧
        ‖h^[n] w - q‖ ≤ (2 / (μ + 1)) ^ n * ‖w - q‖ ∧
        Θ (h^[n] w) = Θ w / (μ:ℂ) ^ n ∧ φ (h^[n] w) = φ w / (μ:ℂ) ^ n := by
      intro n
      induction n with
      | zero => simp [hw, hwq]
      | succ n ih =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih
        rw [Function.iterate_succ_apply']
        have h1r : h^[n] w ∈ ball q r := ball_subset_ball hρr h1
        refine ⟨hhball ρ hρr _ h1, ?_, ?_, ?_, ?_⟩
        · intro heq
          apply h2
          have := hph _ h1r
          rw [heq, hpq] at this
          exact this.symm
        · calc ‖h (h^[n] w) - q‖ ≤ 2 / (μ + 1) * ‖h^[n] w - q‖ := hhcontr _ h1r
            _ ≤ 2 / (μ + 1) * ((2 / (μ + 1)) ^ n * ‖w - q‖) := by gcongr
            _ = (2 / (μ + 1)) ^ (n + 1) * ‖w - q‖ := by ring
        · rw [hΘh _ h1, h4, pow_succ, div_div]
        · rw [hφh _ h1r, h5, pow_succ, div_div]
    have htend : Tendsto (fun n : ℕ => h^[n] w) atTop (𝓝[≠] q) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => (hit n).2.1⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hit n).2.2.1) ?_
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const ‖w - q‖
      simpa using this
    have hs1 := (hasDerivAt_iff_tendsto_slope.mp hΘa).comp htend
    have hs2 := (hasDerivAt_iff_tendsto_slope.mp hφ1).comp htend
    have hdivt := hs1.div hs2 one_ne_zero
    have hφw : φ w ≠ 0 := by
      intro h0
      apply hwq
      exact hφinj (ball_subset_ball hρr hw) (mem_ball_self hr) (h0.trans hφq.symm)
    have hconst : ((slope Θ q ∘ fun n => h^[n] w) / (slope φ q ∘ fun n => h^[n] w)) =
        fun _ => Θ w / φ w := by
      funext n
      simp only [Pi.div_apply, Function.comp, slope_def_field, hΘq, hφq, sub_zero,
        (hit n).2.2.2.1, (hit n).2.2.2.2]
      have hn : h^[n] w - q ≠ 0 := sub_ne_zero.mpr (hit n).2.1
      have hμn : (μ:ℂ) ^ n ≠ 0 := pow_ne_zero _ hμ0
      field_simp
    rw [hconst, div_one] at hdivt
    have := tendsto_nhds_unique tendsto_const_nhds hdivt
    rw [div_eq_iff hφw] at this
    exact this
  obtain ⟨B, hBdef⟩ : ∃ B : ℂ, B = starRingEnd ℂ a := ⟨_, rfl⟩
  have hφg : ∀ w ∈ ball q ρ, φ (g w) = B * starRingEnd ℂ (φ w) := by
    intro w hw
    have := congrArg (starRingEnd ℂ) (hlin w hw)
    simp only [hΘdef, Complex.conj_conj, map_mul] at this
    rw [hBdef]
    exact this
  -- the bound `‖w - q‖ ≤ 2 ‖φ w‖` near `q`
  have h2bound : ∀ᶠ w in 𝓝 q, ‖w - q‖ ≤ 2 * ‖φ w‖ := by
    have hlo := (hφ1.isLittleO).def (by norm_num : (0:ℝ) < 1 / 2)
    filter_upwards [hlo] with w hw
    rw [hφq, sub_zero, smul_eq_mul, mul_one] at hw
    have htri : ‖w - q‖ ≤ ‖φ w‖ + ‖φ w - (w - q)‖ := by
      have := norm_sub_le (φ w) (φ w - (w - q))
      rwa [sub_sub_cancel] at this
    linarith
  obtain ⟨ρ₁, hρ₁, hρ₁b⟩ := Metric.eventually_nhds_iff_ball.mp h2bound
  set r₂ := min ρ ρ₁ with hr₂def
  have hr₂ : 0 < r₂ := lt_min hρ hρ₁
  have hr₂ρ : r₂ ≤ ρ := min_le_left _ _
  have hr₂r : r₂ ≤ r := hr₂ρ.trans hρr
  have hgcont : ContinuousAt g q :=
    hfcont.continuousAt.comp (hhd.continuousOn.continuousAt (ball_mem_nhds q hr))
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hgcont r₂ hr₂
  set r₃ := min δ r₂ with hr₃def
  have hr₃ : 0 < r₃ := lt_min hδ hr₂
  have hgr₃ : ∀ w ∈ ball q r₃, g w ∈ ball q r₂ := by
    intro w hw
    have := hδg (lt_of_lt_of_le hw (min_le_left _ _))
    rw [hgq] at this
    exact this
  -- the modulus of `B`
  have hBB : B * starRingEnd ℂ B = ((μ:ℂ))⁻¹ := by
    set w₀ : ℂ := q + ((r₃ / 2 : ℝ) : ℂ) with hw₀def
    have hw₀3 : w₀ ∈ ball q r₃ := by
      rw [mem_ball, dist_eq_norm, hw₀def, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hw₀q : w₀ ≠ q := by
      intro heq
      rw [hw₀def, add_eq_left] at heq
      have : (r₃ / 2 : ℝ) = 0 := by exact_mod_cast heq
      linarith
    have hw₀ρ : w₀ ∈ ball q ρ := ball_subset_ball ((min_le_right _ _).trans hr₂ρ) hw₀3
    have hgw₀ρ : g w₀ ∈ ball q ρ := ball_subset_ball hr₂ρ (hgr₃ w₀ hw₀3)
    have hφw₀ : φ w₀ ≠ 0 := by
      intro h0
      apply hw₀q
      exact hφinj (ball_subset_ball hρr hw₀ρ) (mem_ball_self hr) (h0.trans hφq.symm)
    have e1 : φ (g (g w₀)) = B * starRingEnd ℂ B * φ w₀ := by
      rw [hφg _ hgw₀ρ, hφg _ hw₀ρ, map_mul, Complex.conj_conj]
      ring
    have e2 : φ (g (g w₀)) = φ w₀ / μ := by
      rw [hgg _ hw₀ρ, hφh _ (ball_subset_ball hρr hw₀ρ)]
    rw [e1, div_eq_inv_mul] at e2
    exact mul_right_cancel₀ hφw₀ e2
  have hBn : ‖B‖ ^ 2 = μ⁻¹ := by
    have := hBB
    rw [Complex.mul_conj'] at this
    exact_mod_cast this
  have hBpos : 0 < ‖B‖ := by
    rcases (norm_nonneg B).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at hBn
      have : (0:ℝ) < μ⁻¹ := inv_pos.mpr hμpos
      simp at hBn
      linarith
  have hB1 : ‖B‖ < 1 := by
    have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
    nlinarith
  set N : Set ℂ := ball q r₂ ∩ φ ⁻¹' (ball 0 (r₃ / 2)) with hNdef
  have hNsub : N ⊆ ball q r := fun w hw => ball_subset_ball hr₂r hw.1
  refine ⟨N, φ, g, B, ?_, ?_, ?_, ?_, hφq, ?_, ?_, ?_, hgq, ?_, ?_, hBpos, hB1⟩
  · exact (hφd.continuousOn.mono (ball_subset_ball hr₂r)).isOpen_inter_preimage isOpen_ball
      isOpen_ball
  · refine ⟨mem_ball_self hr₂, ?_⟩
    show φ q ∈ ball 0 (r₃ / 2)
    rw [hφq]
    exact mem_ball_self (by positivity)
  · exact hφd.continuousOn.mono hNsub
  · exact hφinj.mono hNsub
  · intro w hw
    exact hρ₁b w (ball_subset_ball (min_le_right _ _) hw.1)
  · exact (hfcont.comp_continuousOn hhd.continuousOn).mono hNsub
  · intro w hw
    have hb := hρ₁b w (ball_subset_ball (min_le_right _ _) hw.1)
    have hφn : ‖φ w‖ < r₃ / 2 := by
      have := hw.2
      simpa [mem_preimage, mem_ball, dist_zero_right] using this
    have hw3 : w ∈ ball q r₃ := by
      rw [mem_ball, dist_eq_norm]
      linarith
    refine ⟨hgr₃ w hw3, ?_⟩
    show φ (g w) ∈ ball 0 (r₃ / 2)
    rw [hφg w (ball_subset_ball hr₂ρ hw.1), mem_ball, dist_zero_right, norm_mul,
      Complex.norm_conj]
    calc ‖B‖ * ‖φ w‖ ≤ 1 * ‖φ w‖ := by gcongr
      _ < r₃ / 2 := by linarith
  · intro w hw
    exact hfg w (hNsub hw)
  · intro w hw
    exact hφg w (ball_subset_ball hr₂ρ hw.1)

end Submission.Obl.equator_fatou_free_points_accumulate
