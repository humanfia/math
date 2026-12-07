import Submission.P2M.Context_020e14f588894b8397a22ea2980ef3cf
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_outer_word_comparison
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_principal_gap_limit
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCurve_principal_prefix
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_product_bounds
import Mathlib.Tactic
                                                                              
                                                                            
                                                                      
                                                                             
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_41722d1625d94c2696ecfe089383103b.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (u : List Bool)
    (R : ℝ) (hR : 0 < R) :
    let ψ := boundaryFanSeed D.B
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧ 0 < C ∧
      ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
      ∀ w : ℕ → List Bool, (∀ n, fanWordIndex 0 (w n) = 0) →
        (∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r,
          ‖Ψ (u ++ List.replicate (N n) false ++ w n) z -
            Ψ u ((fanWordCharacteristic cfg.b (w n) : ℂ) * z)‖ ≤
              C * ((1 + D.B.μ) / 2) ^ (N n) * ‖z‖ ^ 2) ∧
        TendstoUniformlyOn
          (fun n z => Ψ (u ++ List.replicate (N n) false ++ w n) z -
            Ψ u ((fanWordCharacteristic cfg.b (w n) : ℂ) * z))
          (fun _ => 0) atTop (ball (0 : ℂ) r) ∧
        ∀ c : ℝ, Tendsto (fun n => fanWordCharacteristic cfg.b (w n)) atTop (𝓝 c) →
          TendstoUniformlyOn
            (fun n z => Ψ (u ++ List.replicate (N n) false ++ w n) z)
            (fun z => Ψ u ((c : ℂ) * z)) atTop (ball (0 : ℂ) r) := by
  let ψ := boundaryFanSeed D.B
  let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
  obtain ⟨r₀, L, hr₀, hr₀R, hr₀D, hL, houter⟩ :=
    boundaryFanData_outer_word_comparison cfg D u R hR
  obtain ⟨r, C₀, hr, hrr₀, hrD, hC₀, hgap⟩ :=
    boundaryFanData_principal_gap_limit cfg D r₀ hr₀
  have hcoef : ∀ w : List Bool,
      0 < fanWordCharacteristic cfg.b w ∧ fanWordCharacteristic cfg.b w ≤ 1 := by
    obtain ⟨hq, hq1, hh⟩ := fanWordCharacteristic_product_bounds cfg.b cfg.b_pos cfg.b_lt_half
    intro w
    exact ⟨(hh w).2.1, (hh w).2.2.1.trans (pow_le_one₀ hq.le hq1.le)⟩
  have hnorm : ∀ z : ℂ, ‖(D.B.μ : ℂ) ^ u.length * z‖ ≤ ‖z‖ := by
    intro z
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.B.μ_mem.1]
    exact mul_le_of_le_one_left (norm_nonneg z)
      (pow_le_one₀ D.B.μ_mem.1.le D.B.μ_mem.2.le)
  have hscale : ∀ z ∈ ball (0 : ℂ) r,
      (D.B.μ : ℂ) ^ u.length * z ∈ ball (0 : ℂ) r := by
    intro z hz
    simpa only [mem_ball, dist_zero_right] using
      (hnorm z).trans_lt (show ‖z‖ < r by simpa using hz)
  let θ := (1 + D.B.μ) / 2
  have hθ : 0 ≤ θ := by dsimp [θ]; linarith [D.B.μ_mem.1]
  have hθ1 : θ < 1 := by dsimp [θ]; linarith [D.B.μ_mem.2]
  refine ⟨r, L * C₀, hr, hrr₀.trans hr₀R, hrD, mul_pos hL hC₀, ?_⟩
  intro N hN w hw
  obtain ⟨he, ht, hlimit⟩ := hgap N hN w hw
  have hcenter : ∀ n, fanWordIndex 0 (List.replicate (N n) false ++ w n) = 0 :=
    fun n => (fanWordCurve_principal_prefix (cfg.b : ℂ) D.B.μ ψ (w n) (N n)).2 (hw n)
  have hcomparison : ∀ n : ℕ, ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ z ∈ ball (0 : ℂ) r,
      ‖Ψ (u ++ List.replicate (N n) false ++ w n) z - Ψ u ((c : ℂ) * z)‖ ≤
        L * ‖Ψ (List.replicate (N n) false ++ w n) ((D.B.μ : ℂ) ^ u.length * z) -
          ψ ((c : ℂ) * ((D.B.μ : ℂ) ^ u.length * z))‖ := by
    intro n c hc hc1 z hz
    simpa only [List.append_assoc] using houter _ (hcenter n) c hc hc1 z
      (ball_subset_ball hrr₀.le hz)
  have hbound : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r,
      ‖Ψ (u ++ List.replicate (N n) false ++ w n) z -
        Ψ u ((fanWordCharacteristic cfg.b (w n) : ℂ) * z)‖ ≤
          (L * C₀) * θ ^ (N n) * ‖z‖ ^ 2 := by
    intro n z hz
    have hsq : ‖(D.B.μ : ℂ) ^ u.length * z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      nlinarith [hnorm z, norm_nonneg z, norm_nonneg ((D.B.μ : ℂ) ^ u.length * z)]
    calc
      _ ≤ L * ‖Ψ (List.replicate (N n) false ++ w n) ((D.B.μ : ℂ) ^ u.length * z) -
            ψ ((fanWordCharacteristic cfg.b (w n) : ℂ) * ((D.B.μ : ℂ) ^ u.length * z))‖ :=
        hcomparison n _ (hcoef (w n)).1.le (hcoef (w n)).2 z hz
      _ ≤ L * (C₀ * θ ^ (N n) * ‖(D.B.μ : ℂ) ^ u.length * z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (he n _ (hscale z hz)) hL.le
      _ ≤ L * (C₀ * θ ^ (N n) * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq
          (mul_nonneg hC₀.le (pow_nonneg hθ _))) hL.le
      _ = _ := by ring
  have herror : TendstoUniformlyOn
      (fun n z => Ψ (u ++ List.replicate (N n) false ++ w n) z -
        Ψ u ((fanWordCharacteristic cfg.b (w n) : ℂ) * z))
      (fun _ => 0) atTop (ball (0 : ℂ) r) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hdecay : Tendsto (fun n => (L * C₀) * θ ^ (N n) * r ^ 2) atTop (𝓝 0) := by
      simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1).comp hN).const_mul
        (L * C₀)).mul_const (r ^ 2)
    filter_upwards [hdecay.eventually (gt_mem_nhds hε)] with n hn
    intro z hz
    have hzr : ‖z‖ < r := by simpa using hz
    have hsq : ‖z‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg z]
    have hb := (hbound n z hz).trans (mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (mul_pos hL hC₀).le (pow_nonneg hθ _)))
    simpa only [dist_zero_left] using hb.trans_lt hn
  refine ⟨hbound, herror, ?_⟩
  intro c hc
  have hc0 : 0 ≤ c := ge_of_tendsto hc (.of_forall fun n => (hcoef (w n)).1.le)
  have hc1 : c ≤ 1 := le_of_tendsto hc (.of_forall fun n => (hcoef (w n)).2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlimit c hc) (ε / L)
    (div_pos hε hL)] with n hn
  intro z hz
  have hinner : ‖Ψ (List.replicate (N n) false ++ w n) ((D.B.μ : ℂ) ^ u.length * z) -
      ψ ((c : ℂ) * ((D.B.μ : ℂ) ^ u.length * z))‖ < ε / L := by
    simpa only [dist_eq_norm, norm_sub_rev] using hn _ (hscale z hz)
  have hb := (hcomparison n c hc0 hc1 z hz).trans_lt
    ((mul_lt_mul_of_pos_left hinner hL).trans_eq (mul_div_cancel₀ ε hL.ne'))
  simpa only [dist_eq_norm, norm_sub_rev] using hb

