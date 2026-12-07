import Submission.P2M.Context_df8bf0a36deb4a2bafa37bed83effa23
import Submission.Theorems.Thm_Geometry_Equichordal_homogeneous_no_zero_germ_of_affine_fiber_avoidance
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_zero_parameter_axial_phases
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic
                                                                                           
                                                                                            
                                                                     
                                                   
                                                      
                                       
                     

open Geometry.Equichordal Filter Set Topology Metric
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_e5bc92fa598f40b0af844534468c974b.solution {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M]
    (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (q : M → ball (0 : ℂ) D.r) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (H : M → BoundaryAnchoredHistory D n) (hH : Continuous H)
    (hparam : ∀ x, anchoredHistoryParameter (H x) = q x)
    (V : Fin (n + 1) → M → Fin 3 → ℂ)
    (hV : ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω (V i))
    (hheight : ∀ i x, ¬ ∀ᶠ y in 𝓝 x, V i y 2 = 0)
    (hphase : ∀ i x (h : V i x ≠ 0),
      anchoredHistoryPhase (H x) i = projectivizeVector 2 (V i x) h) :
    (∀ i x, ¬ ∀ᶠ y in 𝓝 x,
      (V i y 0 - (cfg.b : ℂ) * V i y 2) ^ 2 + V i y 1 ^ 2 = 0) ∧
    (∀ i x, ¬ ∀ᶠ y in 𝓝 x,
      (V i y 0 + (cfg.b : ℂ) * V i y 2) ^ 2 + V i y 1 ^ 2 = 0) := by
  let : PreconnectedSpace (ball (0 : ℂ) D.r) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) D.r).isPreconnected
  have haux (b : ℂ) (hb : b = (cfg.b : ℂ) ∨ b = -(cfg.b : ℂ)) (i : Fin (n + 1)) :
      ∀ x, ¬ ∀ᶠ y in 𝓝 x,
        (V i y 0 - b * V i y 2) ^ 2 + V i y 1 ^ 2 = 0 := by
    have hs : Continuous (fun x => anchoredHistoryPhase (H x) i) := by
      have h1 : Continuous (fun x => (H x).val) := continuous_subtype_val.comp hH
      have h2 : Continuous (fun x => (H x).val.2) := continuous_snd.comp h1
      have h3 : Continuous (fun x => (H x).val.2.val) := continuous_subtype_val.comp h2
      exact (continuous_apply i).comp h3
    have hcoord (j : Fin 3) := contMDiff_pi_space.mp (hV i) j
    have hG : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
        (fun x => (V i x 0 - b * V i x 2) ^ 2 + V i x 1 ^ 2) :=
      (((hcoord 0).sub (contMDiff_const.mul (hcoord 2))).pow 2 |>.add
        ((hcoord 1).pow 2)).mdifferentiable (by simp)
    apply homogeneous_no_zero_germ_of_affine_fiber_avoidance q hclosed hopen
      (V i) (fun x => anchoredHistoryPhase (H x) i) hs (hphase i) (hheight i)
      (fun p => (p.1 - b) ^ 2 + p.2 ^ 2) (by fun_prop)
      (fun v => (v 0 - b * v 2) ^ 2 + v 1 ^ 2) 2 ?_ hG
      (⟨0, by simpa using D.r_pos⟩ : ball (0 : ℂ) D.r) ?_
    · intro v hv
      field_simp
    · intro x hx
      have hzero : (anchoredHistoryParameter (H x)).val = 0 := by
        rw [hparam x, hx]
      obtain ⟨k, hk, hminus, hplus⟩ :=
        boundaryAnchoredHistory_zero_parameter_axial_phases cfg D n (H x) hzero i
      refine ⟨(fanHalfCenter k, 0), hk, ?_⟩
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero, ne_eq, sq_eq_zero_iff]
      intro he
      have hpos : 0 < (1 / 2 : ℝ) - cfg.b := sub_pos.mpr cfg.b_lt_half
      rcases hb with rfl | rfl
      · rw [he, norm_zero] at hminus
        exact (not_le_of_gt hpos) hminus
      · have hh : fanHalfCenter k + (cfg.b : ℂ) = 0 := by simpa using he
        rw [hh, norm_zero] at hplus
        exact (not_le_of_gt hpos) hplus
  exact ⟨haux (cfg.b : ℂ) (Or.inl rfl), by
    simpa using haux (-(cfg.b : ℂ)) (Or.inr rfl)⟩

