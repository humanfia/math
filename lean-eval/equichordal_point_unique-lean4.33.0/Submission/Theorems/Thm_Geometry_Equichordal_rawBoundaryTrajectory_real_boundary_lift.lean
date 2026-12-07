import Submission.P2M.Sol_4a73d1dd315a4f2ab5fcfedd628af347
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories

open Geometry.Equichordal LeanEval.Geometry.Equichordal Metric Set Topology Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_real_boundary_lift (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ S : ℝ → frontier cfg.K,
      ∃ L : ℝ → DirectLimit (BoundaryAnchoredHistory D) T.transition,
        IsOpenEmbedding S ∧ AnalyticOnNhd ℝ (fun t => (S t : Plane)) univ ∧
        range S = {p : frontier cfg.K | (p : Plane) ≠ axisPoint (1 / 2)} ∧
        (S 0 : Plane) = axisPoint (-1 / 2) ∧
        (∀ t, (S (D.B.μ * t) : Plane) = centeredEndpointMap (axisPoint cfg.b) (S t)) ∧
        IsClosedEmbedding L ∧
        (∀ t, T.parameter (L t) = (t : ℂ)) ∧
        (∀ t, T.phase (L t) = affineToCP2 (complexifyPoint (S t))) ∧
        (∀ t, T.shift (L t) = L (D.B.μ * t)) ∧
        (∀ t : ℝ, ∀ ht : ‖(t : ℂ)‖ < D.r,
          L t = ⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D)
            ⟨(t : ℂ), by simpa using ht⟩⟩⟧) ∧
        (∀ G : ℝ → DirectLimit (BoundaryAnchoredHistory D) T.transition,
          (∀ t, T.phase (G t) = affineToCP2 (complexifyPoint (S t))) →
          (∀ t, T.shift (G t) = G (D.B.μ * t)) → G = L) ∧
        ∀ t : ℝ, t ≠ 0 →
          Tendsto (fun n : ℕ => L ((D.B.μ⁻¹)^n * t)) atTop
            (cocompact (DirectLimit (BoundaryAnchoredHistory D) T.transition)) ∧
          Tendsto (fun n : ℕ => T.phase (L ((D.B.μ⁻¹)^n * t))) atTop
            (𝓝 (affineToCP2 (complexifyPoint (axisPoint (1 / 2))))) := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_4a73d1dd315a4f2ab5fcfedd628af347.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_4a73d1dd315a4f2ab5fcfedd628af347.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_4a73d1dd315a4f2ab5fcfedd628af347.solution)
    | (apply _root_.P2M_Sol_4a73d1dd315a4f2ab5fcfedd628af347.solution <;> assumption)
    | exact _root_.P2M_Sol_4a73d1dd315a4f2ab5fcfedd628af347.solution
    | (intros; apply _root_.P2M_Sol_4a73d1dd315a4f2ab5fcfedd628af347.solution <;> assumption)
