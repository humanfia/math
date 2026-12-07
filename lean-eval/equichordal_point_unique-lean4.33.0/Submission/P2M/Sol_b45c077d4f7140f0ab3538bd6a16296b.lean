import Submission.P2M.Context_0d8678b9dcc74ab88382ea30ec970b44
import Submission.Theorems.Thm_Geometry_Equichordal_finite_product_complex_analytic_model
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_holomorphic_iff_local_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_incidence_compact
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
                                                                              
                                                                                      
                                                                            
                                                                               
                                                                          
                                                                     

open Geometry.Equichordal Set Metric Filter Topology Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_b45c077d4f7140f0ab3538bd6a16296b.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E),
      ∃ (A : Type) (_ : TopologicalSpace A) (_ : T2Space A)
        (_ : ChartedSpace E A) (_ : IsManifold 𝓘(ℂ, E) ω A),
        ∃ i : BoundaryAnchoredHistory D n → A,
          IsClosedEmbedding i ∧
          ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
            (p : X → BoundaryAnchoredHistory D n),
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ p) ↔
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
                (fun x => (anchoredHistoryParameter (p x)).val) ∧
              ∀ j : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
                (fun x => anchoredHistoryPhase (p x) j) := by
  classical
  haveI : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  obtain ⟨C, hC, hlifts⟩ := complexProjective_holomorphic_iff_local_lifts 2
  letI := C
  letI := hC
  let B := ball (0 : ℂ) D.r
  have hB : IsOpenEmbedding (Subtype.val : B → ℂ) := isOpen_ball.isOpenEmbedding_subtypeVal
  haveI : Nonempty B := ⟨⟨0, mem_ball_self D.r_pos⟩⟩
  letI : ChartedSpace ℂ B := hB.singletonChartedSpace
  haveI : IsManifold 𝓘(ℂ, ℂ) ω B := hB.isManifold_singleton
  have hanalytic : AnalyticOnNhd ℂ D.B.Φs (ball 0 D.r) :=
    D.B.Φs_analytic.mono (ball_subset_ball D.r_lt_pair.le)
  have hanchor : Continuous (boundaryHistoryAnchor D) :=
    (cartesian_projective_affine_chart (cfg.b : ℂ)).1.continuous.comp
      (continuousOn_iff_continuous_restrict.mp hanalytic.continuousOn)
  have hrelation : IsClosed {z : CP2 × CP2 |
      CartesianProjectiveRelation (cfg.b : ℂ) z.1 z.2} :=
    (cartesian_projective_incidence_compact (cfg.b : ℂ)).2.1
  have hhist : IsClosed {z : Fin (n + 1) → CP2 |
      ∀ j : Fin n, CartesianProjectiveRelation (cfg.b : ℂ) (z j.castSucc) (z j.succ)} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro j
    have hc : Continuous (fun z : Fin (n + 1) → CP2 => (z j.castSucc, z j.succ)) :=
      (continuous_apply j.castSucc).prodMk (continuous_apply j.succ)
    exact hrelation.preimage hc
  have heq : IsClosed {z : B × CartesianProjectiveHistory (cfg.b : ℂ) n |
      z.2.val (Fin.last n) = boundaryHistoryAnchor D z.1} :=
    isClosed_eq ((continuous_apply (Fin.last n)).comp
      (continuous_subtype_val.comp continuous_snd)) (hanchor.comp continuous_fst)
  let j : BoundaryAnchoredHistory D n → B × (Fin (n + 1) → CP2) :=
    fun H => (anchoredHistoryParameter H, anchoredHistoryPhase H)
  have hj : IsClosedEmbedding j := by
    have h1 : IsClosedEmbedding (Subtype.val :
        CartesianProjectiveHistory (cfg.b : ℂ) n → (Fin (n + 1) → CP2)) :=
      hhist.isClosedEmbedding_subtypeVal
    have h2 : IsClosedEmbedding (Subtype.val : BoundaryAnchoredHistory D n →
        B × CartesianProjectiveHistory (cfg.b : ℂ) n) := heq.isClosedEmbedding_subtypeVal
    exact (IsClosedEmbedding.id.prodMap h1).comp h2
  obtain ⟨E, inst1, inst2, inst3, A, inst4, inst5, inst6, inst7, e, he⟩ :=
    finite_product_complex_analytic_model (B := B) (Y := CP2) (F := ℂ)
      (G := Fin 2 → ℂ) (n + 1)
  letI := inst1
  letI := inst2
  letI := inst3
  letI := inst4
  letI := inst5
  letI := inst6
  letI := inst7
  refine ⟨E, inst1, inst2, inst3, A, inst4, inst5, inst6, inst7,
    e ∘ j, e.isClosedEmbedding.comp hj, ?_⟩
  intro X instX instChart p
  have hpiff := he X (j ∘ p)
  change ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (e ∘ (j ∘ p)) ↔ _
  rw [hpiff]
  apply and_congr
  · constructor
    · intro hp
      exact (contMDiff_isOpenEmbedding hB).comp hp
    · intro hp
      exact hp.of_comp_isOpenEmbedding hB
  · apply forall_congr'
    intro k
    exact hlifts (fun x => anchoredHistoryPhase (p x) k)

