import Submission.P2M.Context_5d6efc2fb7e9434c81916f3946f9855c
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_bounded_activity_subsequence
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_terminal_principal_invariance
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_outer_principal_gap_limit
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_eq_one_iff_principal
import Submission.Theorems.Thm_Geometry_Equichordal_fanCharacteristicSet_subsequence_dichotomy
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_zero_iff_activeTrace_escape
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_product_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_uniform_convergence_of_local
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCore_principal_append_classification
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic
                                                                             
                                                                                      
                                                                                  
                                                                                   
                                                                                   
                                                                                          
                                                                             
                                                                                     
                                                                                    
                                           
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_fbc8b7d226524b91a3ae0b347d7ed91f.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (r : ℝ) (hr : 0 < r) (hrD : r < D.r)
    (K : ℕ) (w : ℕ → List Bool) (hK : ∀ n, (fanWordActiveTrace (w n)).length ≤ K) :
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
    ∃ (σ : ℕ → ℕ) (u : List Bool) (c : ℝ),
      StrictMono σ ∧ c ∈ fanCharacteristicSet cfg.b ∧ 0 < c ∧ c ≤ 1 ∧
      (c = 1 → ∀ n, fanWordCore (w (σ n)) = fanWordCore u) ∧
      TendstoUniformlyOn (fun n z => Ψ (w (σ n)) z)
        (fun z => Ψ u ((c : ℂ) * z)) atTop (closedBall (0 : ℂ) r) := by
  let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
  have hlocal : ∃ (σ : ℕ → ℕ) (u : List Bool) (c s : ℝ),
      StrictMono σ ∧ c ∈ fanCharacteristicSet cfg.b ∧ 0 < c ∧ c ≤ 1 ∧ 0 < s ∧
      (c = 1 → ∀ n, fanWordCore (w (σ n)) = fanWordCore u) ∧
      TendstoUniformlyOn (fun n z => Ψ (w (σ n)) z)
        (fun z => Ψ u ((c : ℂ) * z)) atTop (ball (0 : ℂ) s) := by
    obtain ⟨σ, hσ, hcases⟩ := fanWord_bounded_activity_subsequence K w hK
    rcases hcases with ⟨u, N, hword⟩ | ⟨u, N, v, hN, hword⟩
    · obtain ⟨s, hs, _, _, hterminal⟩ :=
        boundaryFanData_terminal_principal_invariance cfg D D.r D.r_pos
      have h1 : (1 : ℝ) ∈ fanCharacteristicSet cfg.b :=
        ⟨[], by simp [fanWordIndex], by simp [fanWordCharacteristic, fanWordTrace]⟩
      refine ⟨σ, u, 1, s, hσ, h1, by norm_num, le_rfl, hs, ?_, ?_⟩
      · intro _ n
        rw [hword n]
        exact fanWordCore_principal_append_classification.2.1 u (N n)
      · rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        apply Eventually.of_forall
        intro n z hz
        have hp := (fanWordCharacteristic_eq_one_iff_principal cfg.b cfg.b_pos cfg.b_lt_half
          (List.replicate (N n) false)).mpr (by simp)
        have heq := hterminal u _ hp.1 hp.2 z hz
        change Ψ (u ++ List.replicate (N n) false) z = Ψ u z at heq
        rw [hword n, heq]
        simpa using hε
    · let inner : ℕ → List Bool := fun n => true :: v n
      have hcenter : ∀ n, fanWordIndex 0 (inner n) = 0 := fun n => (hword n).2.1
      have hbudget : ∀ n, (fanWordActiveTrace (inner n)).length ≤ K := fun n => (hword n).2.2
      obtain ⟨τ, hτ, hchar⟩ := fanCharacteristicSet_subsequence_dichotomy
        cfg.b cfg.b_pos cfg.b_lt_half
        (fun n => fanWordCharacteristic cfg.b (inner n)) (fun n => ⟨inner n, hcenter n, rfl⟩)
      rcases hchar with hzero | ⟨c, hcset, heqc⟩
      · have hescape : Tendsto (fun n => (fanWordActiveTrace (inner (τ n))).length) atTop atTop :=
          ((fanWordCharacteristic_zero_iff_activeTrace_escape cfg.b cfg.b_pos cfg.b_lt_half).2
            (inner ∘ τ)).1.mp hzero
        obtain ⟨n, hn⟩ := (hescape.eventually (eventually_gt_atTop K)).exists
        exact False.elim (not_lt_of_ge (hbudget (τ n)) hn)
      · have hc : 0 < c := by
          rw [← heqc 0]
          exact (fanWordCharacteristic_product_bounds cfg.b cfg.b_pos cfg.b_lt_half).2.2
            (inner (τ 0)) |>.2.1
        have hc1 : c ≤ 1 := by
          rw [← heqc 0]
          obtain ⟨hq, hq1, hh⟩ := fanWordCharacteristic_product_bounds cfg.b cfg.b_pos cfg.b_lt_half
          exact (hh (inner (τ 0))).2.2.1.trans (pow_le_one₀ hq.le hq1.le)
        have hne : c ≠ 1 := by
          intro hc1
          have hp := (fanWordCharacteristic_eq_one_iff_principal cfg.b cfg.b_pos cfg.b_lt_half
            (inner (τ 0))).mp ⟨hcenter (τ 0), (heqc 0).trans hc1⟩
          simp [inner, List.replicate_succ] at hp
        obtain ⟨s, C, hs, _, _, _, hgap⟩ :=
          boundaryFanData_outer_principal_gap_limit cfg D u D.r D.r_pos
        have ht : Tendsto (fun n => fanWordCharacteristic cfg.b (inner (τ n))) atTop (𝓝 c) := by
          simpa only [heqc] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c))
        have hlimit := (hgap (N ∘ τ) (hN.comp hτ.tendsto_atTop) (inner ∘ τ)
          (fun n => hcenter (τ n))).2.2 c ht
        refine ⟨σ ∘ τ, u, c, s, hσ.comp hτ, hcset, hc, hc1, hs, ?_, ?_⟩
        · exact fun h => (hne h).elim
        · simpa only [Function.comp_apply, (hword _).1] using hlimit
  obtain ⟨σ, u, c, s, hσ, hcset, hc, hc1, hs, hcore, hlimit⟩ := hlocal
  refine ⟨σ, u, c, hσ, hcset, hc, hc1, hcore, ?_⟩
  have hanalytic : AnalyticOnNhd ℂ (fun z => Ψ u ((c : ℂ) * z)) (ball 0 D.r) := by
    apply (D.all_words u).1.comp
      (show AnalyticOnNhd ℂ (fun z : ℂ => (c : ℂ) * z) (ball 0 D.r) from
        fun z _ => by fun_prop)
    intro z hz
    have hz' : ‖z‖ < D.r := by simpa using hz
    have hnorm : ‖(c : ℂ) * z‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      exact mul_le_of_le_one_left (norm_nonneg z) hc1
    simpa only [mem_ball, dist_zero_right] using hnorm.trans_lt hz'
  exact boundaryFanData_uniform_convergence_of_local cfg D (fun n => w (σ n))
    (fun z => Ψ u ((c : ℂ) * z)) r s hr hrD hs hanalytic hlimit

