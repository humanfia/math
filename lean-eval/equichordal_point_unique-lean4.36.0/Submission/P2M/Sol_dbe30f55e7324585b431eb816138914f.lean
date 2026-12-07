import Submission.P2M.Context_463aa1cf699e48b68dad895967aa1ba3
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_bounded_activity_word_type_limit
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_fixed_history_activity_bound
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_history_compact
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts
import Mathlib.Topology.UniformSpace.UniformApproximation
                                                                                         
                                                                                     
                                                                             
                                                                          
                                                               
                                                         

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_dbe30f55e7324585b431eb816138914f.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ {I : Type*} (S : Set I), S.Nonempty → ∀ (N : ℕ)
        (u v : ℕ → List Bool) (p : ℕ → I → ℂ × ℂ) (q : I → ℂ × ℂ),
        (∀ n, ∀ z ∈ S, ‖(p n z).1‖ ≤ r ∧ ‖(p n z).2‖ ≤ r) →
        (∀ z ∈ S, Tendsto (fun n => p n z) atTop (𝓝 (q z))) →
        (∀ n, ∀ z ∈ S, ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
          H.val 0 = affineToCP2 (-boundaryFanPhase D (u n) (p n z).1) ∧
          H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D (v n) (p n z).2)) →
        ∃ (u₀ v₀ : List Bool) (cu cv : ℝ),
          cu ∈ fanCharacteristicSet cfg.b ∧ cv ∈ fanCharacteristicSet cfg.b ∧
          0 < cu ∧ cu ≤ 1 ∧ 0 < cv ∧ cv ≤ 1 ∧
          ∀ z ∈ S, ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
            H.val 0 = affineToCP2 (-boundaryFanPhase D u₀ ((cu : ℂ) * (q z).1)) ∧
            H.val (Fin.last N) =
              affineToCP2 (boundaryFanPhase D v₀ ((cv : ℂ) * (q z).2)) := by
  let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
  obtain ⟨r, hr, hrR, hrD, hactivity⟩ :=
    boundaryFanData_fixed_history_activity_bound cfg D R hR
  refine ⟨r, hr, hrR, hrD, ?_⟩
  intro I S hS N u v p q hsmall hlim hhistory
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨K, hK⟩ := hactivity N
  have hbudget (n : ℕ) :
      (fanWordActiveTrace (u n)).length ≤ K ∧
        (fanWordActiveTrace (v n)).length ≤ K := by
    obtain ⟨H, hs, he⟩ := hhistory n z₀ hz₀
    have hh := hK (u n) (v n) (p n z₀).1 (p n z₀).2 H
      (hsmall n z₀ hz₀).1 (hsmall n z₀ hz₀).2 hs he
    exact ⟨hh.1.le, hh.2.le⟩
  obtain ⟨σu, u₀, cu, hσu, hcu, hcu0, hcu1, _, hlu⟩ :=
    boundaryFanData_bounded_activity_word_type_limit cfg D r hr hrD K u
      (fun n => (hbudget n).1)
  obtain ⟨σv, v₀, cv, hσv, hcv, hcv0, hcv1, _, hlv⟩ :=
    boundaryFanData_bounded_activity_word_type_limit cfg D r hr hrD K (v ∘ σu)
      (fun n => (hbudget (σu n)).2)
  let σ := σu ∘ σv
  have hσ : StrictMono σ := hσu.comp hσv
  have hlu : TendstoUniformlyOn (fun n z => Ψ (u (σ n)) z)
      (fun z => Ψ u₀ ((cu : ℂ) * z)) atTop (closedBall (0 : ℂ) r) :=
    fun U hU => hσv.tendsto_atTop (hlu U hU)
  refine ⟨u₀, v₀, cu, cv, hcu, hcv, hcu0, hcu1, hcv0, hcv1, ?_⟩
  have hnorm (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (z : ℂ) :
      ‖(c : ℂ) * z‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_of_le_one_left (norm_nonneg z) hc1
  have hcontinuous (w : List Bool) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
      ContinuousOn (fun z => Ψ w ((c : ℂ) * z)) (closedBall (0 : ℂ) r) := by
    apply (D.all_words w).1.continuousOn.comp
      (show ContinuousOn (fun z : ℂ => (c : ℂ) * z) (closedBall (0 : ℂ) r) from
        (continuous_const.mul continuous_id).continuousOn)
    intro z hz
    have hz' : ‖z‖ ≤ r := by simpa using hz
    simpa only [mem_ball, dist_zero_right] using
      ((hnorm c hc hc1 z).trans hz').trans_lt hrD
  intro z hz
  have hpq := (hlim z hz).comp hσ.tendsto_atTop
  have hpu : Tendsto (fun n => (p (σ n) z).1) atTop
      (𝓝[closedBall (0 : ℂ) r] (q z).1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_fst.tendsto _).comp hpq, Eventually.of_forall ?_⟩
    intro n
    simpa using (hsmall (σ n) z hz).1
  have hpv : Tendsto (fun n => (p (σ n) z).2) atTop
      (𝓝[closedBall (0 : ℂ) r] (q z).2) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_snd.tendsto _).comp hpq, Eventually.of_forall ?_⟩
    intro n
    simpa using (hsmall (σ n) z hz).2
  have hqu : (q z).1 ∈ closedBall (0 : ℂ) r :=
    isClosed_closedBall.mem_of_tendsto ((continuous_fst.tendsto _).comp hpq)
      (Eventually.of_forall (fun n => by simpa using (hsmall (σ n) z hz).1))
  have hqv : (q z).2 ∈ closedBall (0 : ℂ) r :=
    isClosed_closedBall.mem_of_tendsto ((continuous_snd.tendsto _).comp hpq)
      (Eventually.of_forall (fun n => by simpa using (hsmall (σ n) z hz).2))
  have hlu' := hlu.tendsto_comp (hcontinuous u₀ cu hcu0 hcu1 _ hqu) hpu
  have hlv' := hlv.tendsto_comp (hcontinuous v₀ cv hcv0 hcv1 _ hqv) hpv
  have hphase : Continuous (fun q : ℂ × ℂ => semiProjectivePoint (cfg.b : ℂ) q.1 q.2) :=
    continuous_fst.prodMk ((continuous_fst.sub continuous_const).mul continuous_snd)
  have haff := (cartesian_projective_affine_chart (cfg.b : ℂ)).1.continuous
  have hstart := (haff.tendsto _).comp (((hphase.tendsto _).comp hlu').neg)
  have hend := (haff.tendsto _).comp ((hphase.tendsto _).comp hlv')
  have hclosed := (cartesian_projective_history_compact (cfg.b : ℂ) N).2.2.2.2.2
  exact hclosed.mem_of_tendsto (hstart.prodMk_nhds hend)
    (Eventually.of_forall (fun n => hhistory (σ n) z hz))

