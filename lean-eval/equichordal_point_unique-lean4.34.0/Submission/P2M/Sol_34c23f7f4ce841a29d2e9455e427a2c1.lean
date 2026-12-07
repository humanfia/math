import Submission.P2M.Context_e9aab27c15e44c23b4d5bb6504454510
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_principal_gap_comparison
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanSeed_principal_invariance
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_product_bounds
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic
                                                           
                                                                         
                                                                             
                                                                             
                                                
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_34c23f7f4ce841a29d2e9455e427a2c1.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ) (hR : 0 < R) :
    let ψ := boundaryFanSeed D.B
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧ 0 < C ∧
      ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
      ∀ w : ℕ → List Bool, (∀ n, fanWordIndex 0 (w n) = 0) →
        (∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r,
          ‖Ψ (List.replicate (N n) false ++ w n) z -
            ψ ((fanWordCharacteristic cfg.b (w n) : ℂ) * z)‖ ≤
              C * ((1 + D.B.μ) / 2) ^ (N n) * ‖z‖ ^ 2) ∧
        TendstoUniformlyOn
          (fun n z => Ψ (List.replicate (N n) false ++ w n) z -
            ψ ((fanWordCharacteristic cfg.b (w n) : ℂ) * z))
          (fun _ => 0) atTop (ball (0 : ℂ) r) ∧
        ∀ c : ℝ, Tendsto (fun n => fanWordCharacteristic cfg.b (w n)) atTop (𝓝 c) →
          TendstoUniformlyOn (fun n z => Ψ (List.replicate (N n) false ++ w n) z)
            (fun z => ψ ((c : ℂ) * z)) atTop (ball (0 : ℂ) r) := by
  let ψ := boundaryFanSeed D.B
  let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
  change ∃ r C : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧ 0 < C ∧ _
  obtain ⟨r₀, hr₀, _, hfixed⟩ := boundaryFanSeed_principal_invariance
    (frontier cfg.K) cfg.b cfg.b_pos cfg.b_lt_half D.B
  have hψd : HasDerivAt ψ (0, 1) 0 := by
    simpa only [D.seed_deriv] using D.seed_analytic.differentiableAt.hasDerivAt
  have hsmall : 0 < min R (min D.r r₀) := lt_min hR (lt_min D.r_pos hr₀)
  obtain ⟨r, C, hr, hrsmall, hC, hcomparison⟩ := fanWord_principal_gap_comparison
    cfg.b cfg.b_pos cfg.b_lt_half ψ D.seed_analytic D.seed_center hψd _ hsmall
  have hrR := hrsmall.trans_le (min_le_left _ _)
  have hrD := hrsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrr₀ := hrsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hscale : ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ (t : ℝ) (z : ℂ),
      z ∈ ball (0 : ℂ) t → (s : ℂ) * z ∈ ball (0 : ℂ) t := by
    intro s hs hs1 t z hz
    simp only [mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs1).trans_lt hz
  have hprincipal : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r₀, Ψ (List.replicate n false) z = ψ z := by
    intro n
    induction n with
    | zero => simp [Ψ, fanWordCurve]
    | succ n ih =>
      intro z hz
      change fanWordCurve (cfg.b : ℂ) D.B.μ ψ (List.replicate (n + 1) false) z = ψ z
      simp only [List.replicate_succ, fanWordCurve]
      rw [show fanWordCurve (cfg.b : ℂ) D.B.μ ψ (List.replicate n false)
          ((D.B.μ : ℂ) * z) = ψ ((D.B.μ : ℂ) * z) from
        ih _ (hscale _ D.B.μ_mem.1.le D.B.μ_mem.2.le r₀ z hz)]
      exact hfixed z hz
  have hcoef : ∀ w : List Bool, 0 < fanWordCharacteristic cfg.b w ∧ fanWordCharacteristic cfg.b w ≤ 1 := by
    obtain ⟨hq, hq1, hh⟩ := fanWordCharacteristic_product_bounds cfg.b cfg.b_pos cfg.b_lt_half
    intro w
    exact ⟨(hh w).2.1, (hh w).2.2.1.trans (pow_le_one₀ hq.le hq1.le)⟩
  refine ⟨r, C, hr, hrR, hrD, hC, ?_⟩
  intro N hN w hw
  have he : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r,
      ‖Ψ (List.replicate (N n) false ++ w n) z -
        Ψ (List.replicate (N n) false) ((fanWordCharacteristic cfg.b (w n) : ℂ) * z)‖ ≤
          C * ((1 + D.B.μ) / 2) ^ (N n) * ‖z‖ ^ 2 := by
    intro n z hz
    have hh := (hcomparison (fun _ => w n) (fun _ => hw n)).1 (N n) z hz
    simpa only [← D.B.μ_eq] using hh
  have hreplace : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r,
      Ψ (List.replicate (N n) false) ((fanWordCharacteristic cfg.b (w n) : ℂ) * z) =
        ψ ((fanWordCharacteristic cfg.b (w n) : ℂ) * z) := by
    intro n z hz
    exact hprincipal (N n) _ (ball_subset_ball hrr₀.le
      (hscale _ (hcoef (w n)).1.le (hcoef (w n)).2 r z hz))
  have he' : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r,
      ‖Ψ (List.replicate (N n) false ++ w n) z -
        ψ ((fanWordCharacteristic cfg.b (w n) : ℂ) * z)‖ ≤
          C * ((1 + D.B.μ) / 2) ^ (N n) * ‖z‖ ^ 2 := by
    intro n z hz
    simpa only [hreplace n z hz] using he n z hz
  have hθ : 0 ≤ (1 + D.B.μ) / 2 := by linarith [D.B.μ_mem.1]
  have hθ1 : (1 + D.B.μ) / 2 < 1 := by linarith [D.B.μ_mem.2]
  have ht' : TendstoUniformlyOn
      (fun n z => Ψ (List.replicate (N n) false ++ w n) z -
        ψ ((fanWordCharacteristic cfg.b (w n) : ℂ) * z))
      (fun _ => 0) atTop (ball (0 : ℂ) r) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ht : Tendsto (fun n => C * ((1 + D.B.μ) / 2) ^ (N n) * r ^ 2) atTop (𝓝 0) := by
      simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1).comp hN).const_mul C).mul_const (r ^ 2)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro z hz
    have hzr : ‖z‖ < r := by simpa using hz
    have hsq : ‖z‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg z]
    have hh := (he' n z hz).trans (mul_le_mul_of_nonneg_left hsq
      (mul_nonneg hC.le (pow_nonneg hθ _)))
    simpa only [dist_zero_left] using hh.trans_lt hn
  refine ⟨he', ht', ?_⟩
  intro c hc
  have hc0 : 0 ≤ c := ge_of_tendsto hc (.of_forall fun n => (hcoef (w n)).1.le)
  have hc1 : c ≤ 1 := le_of_tendsto hc (.of_forall fun n => (hcoef (w n)).2)
  have hψan : AnalyticOnNhd ℂ ψ (ball 0 D.r) := by
    simpa [ψ, fanWordCurve] using (D.all_words []).1
  have huc : UniformContinuousOn ψ (closedBall (0 : ℂ) r) :=
    (isCompact_closedBall (0 : ℂ) r).uniformContinuousOn_of_continuous
      (hψan.continuousOn.mono (closedBall_subset_ball hrD))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδψ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
  have hscalar : Tendsto (fun n => |fanWordCharacteristic cfg.b (w n) - c| * r)
      atTop (𝓝 0) := by simpa using (hc.sub_const c).abs.mul_const r
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht' (ε / 2) (by positivity),
    hscalar.eventually (gt_mem_nhds hδ)] with n hn hnδ
  intro z hz
  have hzr : ‖z‖ < r := by simpa using hz
  have hcz : (c : ℂ) * z ∈ closedBall (0 : ℂ) r :=
    ball_subset_closedBall (hscale c hc0 hc1 r z hz)
  have hnz : (fanWordCharacteristic cfg.b (w n) : ℂ) * z ∈ closedBall (0 : ℂ) r :=
    ball_subset_closedBall (hscale _ (hcoef (w n)).1.le (hcoef (w n)).2 r z hz)
  have hdarg : dist ((c : ℂ) * z) ((fanWordCharacteristic cfg.b (w n) : ℂ) * z) < δ := by
    rw [dist_eq_norm, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hzr.le (abs_nonneg _)).trans_lt hnδ
  have hfirst := hδψ _ hcz _ hnz hdarg
  have hsecond : dist (ψ ((fanWordCharacteristic cfg.b (w n) : ℂ) * z))
      (Ψ (List.replicate (N n) false ++ w n) z) < ε / 2 := by
    simpa only [dist_zero_left, dist_eq_norm,
      norm_sub_rev (ψ ((fanWordCharacteristic cfg.b (w n) : ℂ) * z)), zero_sub, norm_neg]
      using hn z hz
  exact (dist_triangle _ _ _).trans_lt (by linarith [add_lt_add hfirst hsecond])

