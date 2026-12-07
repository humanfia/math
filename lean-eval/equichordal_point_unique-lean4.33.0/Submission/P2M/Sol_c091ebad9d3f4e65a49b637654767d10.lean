import Submission.P2M.Context_3e4f34e9f5234b6eab7ee1d7659828af
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_terminal_principal_invariance
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCore_principal_append_classification
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_eq_one_iff_principal
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_principal_history_extension
import Mathlib.Tactic
                                                                                      
                                                                                    
                                                                                   
                                                                                    
                     

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_c091ebad9d3f4e65a49b637654767d10.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ)
    (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      (∀ (w : List Bool) (z : ℂ), ‖z‖ < r →
        boundaryFanPhase D w z = boundaryFanPhase D (fanWordCore w) z) ∧
      ∀ (N : ℕ) (A B : List Bool) (z t : ℂ)
        (H : CartesianProjectiveHistory (cfg.b : ℂ) N),
        ‖z‖ < r → ‖t‖ < r →
        H.val 0 = affineToCP2 (-boundaryFanPhase D A z) →
        H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D B t) →
        ∀ k : ℕ, (fanWordCore A).length ≤ k → (fanWordCore B).length ≤ k →
          ∃ G : CartesianProjectiveHistory (cfg.b : ℂ) (N + 2 * k),
            G.val 0 = affineToCP2
              (-boundaryFanPhase D [] ((D.B.μ : ℂ) ^ k * z)) ∧
            G.val (Fin.last (N + 2 * k)) = affineToCP2
              (boundaryFanPhase D [] ((D.B.μ : ℂ) ^ k * t)) ∧
            ((D.B.μ : ℂ) ^ k * z) * ((D.B.μ : ℂ) ^ k * t) /
                (D.B.μ : ℂ) ^ (N + 2 * k) = z * t / (D.B.μ : ℂ) ^ N := by
  obtain ⟨s, hs, hsD, hext⟩ := boundaryFanData_principal_history_extension cfg D
  obtain ⟨r, hr, hrmin, hrD, hterminal⟩ :=
    boundaryFanData_terminal_principal_invariance cfg D (min R s) (lt_min hR hs)
  have hrR : r < R := hrmin.trans_le (min_le_left _ _)
  have hrs : r < s := hrmin.trans_le (min_le_right _ _)
  have hcore (w : List Bool) (z : ℂ) (hz : ‖z‖ < r) :
      boundaryFanPhase D w z = boundaryFanPhase D (fanWordCore w) z := by
    obtain ⟨n, hn⟩ := fanWordCore_principal_append_classification.1 w
    have hp := (fanWordCharacteristic_eq_one_iff_principal cfg.b cfg.b_pos cfg.b_lt_half
      (List.replicate n false)).mpr (by simp)
    have heq := hterminal (fanWordCore w) (List.replicate n false) hp.1 hp.2 z
      (by simpa using hz)
    dsimp only [boundaryFanPhase]
    conv_lhs => rw [hn]
    rw [heq]
  refine ⟨r, hr, hrR, hrD, hcore, ?_⟩
  intro N A B z t H hz ht hstart hend k hA hB
  have hstart' : H.val 0 = affineToCP2 (-boundaryFanPhase D (fanWordCore A) z) := by
    rw [← hcore A z hz]
    exact hstart
  have hend' : H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D (fanWordCore B) t) := by
    rw [← hcore B t ht]
    exact hend
  obtain ⟨G, hGs, hGe, hprod⟩ := hext N (fanWordCore A) (fanWordCore B) z t H
    (hz.trans hrs) (ht.trans hrs) hstart' hend' k
  exact ⟨G, by simpa only [List.drop_eq_nil_of_le hA] using hGs,
    by simpa only [List.drop_eq_nil_of_le hB] using hGe, hprod⟩

