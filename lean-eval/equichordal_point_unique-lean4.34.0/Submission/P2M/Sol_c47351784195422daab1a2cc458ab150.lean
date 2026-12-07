import Submission.P2M.Context_741798acf2b54909bdae952f27424566
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnchoredHistories
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_open_append_of_finite_predecessors
import Submission.Theorems.Thm_Geometry_Equichordal_complexDiskScale_open_precompact
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_projective_complete_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_complexCenteredEndpointMap_analytic_signed_lift
import Submission.Theorems.Thm_Geometry_Equichordal_affine_parameter_inverse
                                                                     
                                                                                                       
                                                                         
                                                                                 
                                                                          
                                                                                        
                                                                 

open Geometry.Equichordal LeanEval.Geometry.Equichordal Metric Set Topology

theorem _root_.P2M_Sol_c47351784195422daab1a2cc458ab150.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    Continuous (boundaryHistoryAnchor D) ∧
    ∃ h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
        (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z)),
      (∀ n, IsOpenEmbedding (anchoredHistoryAppend (boundaryHistoryScale D) h n)) ∧
      (∀ n, IsCompact (closure (range (anchoredHistoryAppend (boundaryHistoryScale D) h n)))) := by
  let B := ball (0 : ℂ) D.r
  let b : ℂ := cfg.b
  let φ := boundaryHistoryAnchor D
  let s := boundaryHistoryScale D
  have hchart := cartesian_projective_affine_chart b
  have hz (z : B) : ‖z.val‖ < D.r := by
    simpa only [B, mem_ball, dist_zero_right] using z.property
  have hzpair (z : B) : z.val ∈ ball (0 : ℂ) D.B.ε := by
    simpa only [mem_ball, dist_zero_right] using (hz z).trans D.r_lt_pair
  have hcontΦ : Continuous (fun z : B => D.B.Φs z.val) :=
    continuousOn_iff_continuous_domRestrict.mp
      (D.B.Φs_analytic.continuousOn.mono (ball_subset_ball D.r_lt_pair.le))
  have hφ : Continuous φ := hchart.1.continuous.comp hcontΦ
  have harrow (z : B) : CartesianProjectiveRelation b (φ z) (φ (s z)) := by
    apply (hchart.2.2 _ _).mpr
    have hlift := (complexCenteredEndpointMap_analytic_signed_lift (axisPoint cfg.b)
      (by simp [axisPoint])).2 (D.B.Φs z.val) (D.B.Φs_maps_source (hzpair z))
    have hm := hlift.2.2.2.2
    have hrel := ((affine_parameter_inverse b).1 _ hlift.1).1
    have hb : (axisPoint cfg.b) 0 = cfg.b := by simp [axisPoint]
    rw [hb] at hm hrel
    rw [hm] at hrel
    change CartesianAffineRelation b (D.B.Φs z.val)
      (complexCenteredEndpointMap (axisPoint cfg.b) (D.B.Φs z.val)) at hrel
    rw [D.B.stable_equation _ (hzpair z)] at hrel
    exact hrel
  let f : Bool → B → CP2 := fun i z => affineToCP2
    (semiProjectivePoint b
      (fanWordCurve b D.B.μ (boundaryFanSeed D.B) [i] z.val).1
      (fanWordCurve b D.B.μ (boundaryFanSeed D.B) [i] z.val).2)
  have hf (i : Bool) : Continuous (f i) := by
    have hc : Continuous (fun z : B => fanWordCurve b D.B.μ (boundaryFanSeed D.B) [i] z.val) :=
      continuousOn_iff_continuous_domRestrict.mp (D.all_words [i]).1.continuousOn
    exact hchart.1.continuous.comp
      (hc.fst.prodMk ((hc.fst.sub continuous_const).mul hc.snd))
  have hdom (z : B) : boundaryFanSeed D.B ((D.B.μ : ℂ) * z.val) ∈
      fanPredecessorDomain b := ((D.all_words []).2.2.2 false z.val (hz z)).1
  have hphase (z : B) : semiProjectivePoint b
      (boundaryFanSeed D.B ((D.B.μ : ℂ) * z.val)).1
      (boundaryFanSeed D.B ((D.B.μ : ℂ) * z.val)).2 =
        D.B.Φs ((D.B.μ : ℂ) * z.val) := D.seed_phase _ (s z).property
  have hinj (z : B) : Function.Injective (fun i => f i z) :=
    (fanPredecessor_projective_complete_fiber b _ (hdom z)).2.1
  have hfull (z : B) (p : CP2) :
      CartesianProjectiveRelation b p (φ (s z)) ↔ ∃ i, f i z = p := by
    have H := (fanPredecessor_projective_complete_fiber b _ (hdom z)).2.2 p
    rw [hphase z] at H
    constructor
    · intro hp
      obtain ⟨i, hi, _⟩ := H.mp hp
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, hi⟩
      apply H.mpr
      refine ⟨i, hi.symm, ?_⟩
      intro j hj
      exact hinj z (hj.symm.trans hi.symm)
  have hs := complexDiskScale_open_precompact D.r D.B.μ D.r_pos D.B.μ_mem
  have H := anchored_projective_history_open_append_of_finite_predecessors b φ hφ s hs.1
    harrow f hf hinj hfull
  exact ⟨hφ, harrow, H.1, H.2 hs.2.2⟩

