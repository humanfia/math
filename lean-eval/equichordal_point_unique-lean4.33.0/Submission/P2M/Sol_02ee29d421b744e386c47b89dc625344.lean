import Submission.P2M.Context_cc6c66f84e744f4388afd28477feb774
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_bounded_preconnected_stage
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryHistoryTube_trivialization
import Submission.Theorems.Thm_Geometry_Equichordal_fanHistory_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_fanHistory_phase_jets
import Mathlib.Analysis.Analytic.Constructions
                                                                                         
                                                                           
                                                               
                                                              
                                              

open Geometry.Equichordal Set Topology Filter Metric Function

theorem _root_.P2M_Sol_02ee29d421b744e386c47b89dc625344.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (A : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hA : IsPreconnected A) (hbound : Bornology.IsBounded (T.parameter '' A)) :
    ∃ n : ℕ, ∃ g : (Fin n → Bool) → ℂ → ℂ × ℂ,
      (∀ w, AnalyticOnNhd ℂ (g w) (ball (0 : ℂ) D.r) ∧
        g w 0 = (fanHalfCenter (fanWordIndex 0 (List.ofFn w)), 0) ∧
        ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt (g w) (0, v) 0) ∧
      ∀ x ∈ A, ‖T.parameter x‖ < D.r →
        ∃ w, T.phase x = affineToCP2 (g w (T.parameter x)) := by
  classical
  obtain ⟨n, hstage, _⟩ := rawBoundaryTrajectory_bounded_preconnected_stage cfg D T A hA hbound
  let g : (Fin n → Bool) → ℂ → ℂ × ℂ := fun w z =>
    semiProjectivePoint (cfg.b : ℂ)
      (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) (List.ofFn w) z).1
      (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) (List.ofFn w) z).2
  refine ⟨n, g, ?_, ?_⟩
  · intro w
    constructor
    · intro z hz
      have h := (D.all_words (List.ofFn w)).1 z hz
      have hfst := analyticAt_fst.comp h
      have hsnd := analyticAt_snd.comp h
      exact hfst.prod ((hfst.sub analyticAt_const).mul hsnd)
    · constructor
      · dsimp [g]
        rw [(D.all_words (List.ofFn w)).2.2.1]
        simp [semiProjectivePoint]
      · have hseed : HasDerivAt (boundaryFanSeed D.B) (0, 1) 0 := by
          simpa only [D.seed_deriv] using D.seed_analytic.differentiableAt.hasDerivAt
        have hj := fanHistory_phase_jets cfg.b cfg.b_pos cfg.b_lt_half
          (boundaryFanSeed D.B) D.seed_analytic D.seed_center hseed n w 0
        dsimp only at hj
        rw [← D.B.μ_eq] at hj
        refine ⟨_, hj.2.2, ?_⟩
        have heq : (fun z => fanHistory (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w z 0) =
            g w := by
          funext z
          simpa only [Fin.val_zero, List.drop_zero, pow_zero, one_mul] using
            (fanHistory_coordinates (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) n w z).2 0
        simpa only [heq] using hj.2.1
  · intro x hx hxr
    obtain ⟨H, hH⟩ := hstage hx
    have hparam : T.parameter x = boundaryHistoryCoordinate D n H := by
      rw [← hH, T.parameter_formula]
      rfl
    let H' : BoundaryHistoryTube D n := ⟨H, by rwa [← hparam]⟩
    obtain ⟨⟨e, he, hephase⟩, _, _⟩ := boundaryHistoryTube_trivialization cfg D n
    obtain ⟨⟨w, z⟩, hwz⟩ := e.surjective H'
    have hz : T.parameter x = z.val := by
      rw [hparam]
      have h := congrArg Subtype.val (he w z)
      rw [hwz] at h
      exact h
    refine ⟨w, ?_⟩
    rw [← hH, T.phase_formula]
    have hval : (e (w, z)).val = H := congrArg Subtype.val hwz
    rw [← hval, hephase]
    rw [(fanHistory_coordinates (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) n w z.val).2 0]
    simp only [Fin.val_zero, List.drop_zero, pow_zero, one_mul]
    change affineToCP2 (g w z.val) = affineToCP2 (g w (T.parameter _))
    rw [hval]
    have hHz : T.parameter (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition) =
        z.val := (congrArg T.parameter hH).trans hz
    rw [hHz]

