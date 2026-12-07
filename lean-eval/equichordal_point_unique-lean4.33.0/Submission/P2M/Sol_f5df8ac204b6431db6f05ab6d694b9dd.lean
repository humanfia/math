import Submission.P2M.Context_f07304b235ef4221bfe1d7d1e2d12f23
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_analytic_ambient
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_normalized_proper_drop
                                                                          
                                                                                 
                                                                                       

open Geometry.Equichordal Set Metric Filter Topology Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_f5df8ac204b6431db6f05ab6d694b9dd.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (M : PrimitiveBoundaryHistoryModel cfg D n)
    (N : PrimitiveBoundaryHistoryModel cfg D (n + 1)) :
    ∃ δ : N.carrier → M.carrier,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω δ ∧ IsOpenMap δ ∧ IsProperMap δ ∧
      (∀ x, (δ ⁻¹' {x}).Finite) ∧ Surjective δ ∧
      (∀ y, M.history (δ y) = anchoredHistoryDrop n (N.history y)) ∧
      (∀ y, anchoredHistoryParameter (M.history (δ y)) =
        anchoredHistoryParameter (N.history y)) ∧
      (∀ y (j : Fin (n + 1)), anchoredHistoryPhase (M.history (δ y)) j =
        anchoredHistoryPhase (N.history y) j.succ) ∧
      (∀ y, pointedImageGerm M.history (δ y) =
        pointedImageGerm (fun z =>
          (anchoredHistoryDrop n (N.history z) : BoundaryAnchoredHistory D n)) y) ∧
      ∀ k : N.carrier → M.carrier, Continuous k →
        (∀ y, M.history (k y) = anchoredHistoryDrop n (N.history y)) → k = δ := by
  obtain ⟨E, inst1, inst2, inst3, A, inst4, inst5, inst6, inst7, i, hi, hhol⟩ :=
    boundaryAnchoredHistory_analytic_ambient cfg D n
  letI := inst1
  letI := inst2
  letI := inst3
  letI := inst4
  letI := inst5
  letI := inst6
  letI := inst7
  have hM : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ M.history) :=
    (hhol M.carrier M.history).mpr ⟨M.parameter_analytic, M.phase_lifts⟩
  have hN : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω
      (fun y => i (anchoredHistoryDrop n (N.history y))) :=
    (hhol N.carrier (fun y => anchoredHistoryDrop n (N.history y))).mpr
      ⟨N.parameter_analytic, fun j => N.phase_lifts j.succ⟩
  exact boundaryAnchoredHistory_normalized_proper_drop cfg D n i hi M.history N.history
    M.history_proper.continuous N.history_proper.continuous
    M.parameter_proper N.parameter_proper M.parameter_finite N.parameter_finite
    (fun x => by
      obtain ⟨W, hW, hx, hinj⟩ := M.history_local x
      exact ⟨W, hW.mem_nhds hx, hinj⟩)
    M.history_germs hM hN M.history_image N.history_image

