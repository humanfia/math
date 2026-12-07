import Submission.P2M.Sol_3c06724624ae4831909c034d448fd6f9
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories

open Geometry.Equichordal Metric Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_real_scaling_curve_lift (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) (H : ℝ → CP2) (hH : Continuous H)
    (hrel : ∀ t, CartesianProjectiveRelation (cfg.b : ℂ) (H t) (H (D.B.μ * t)))
    (hlocal : ∀ t : ℝ, ‖(t : ℂ)‖ < D.r → H t = affineToCP2 (D.B.Φs (t : ℂ))) :
    ∃ L : ℝ → DirectLimit (BoundaryAnchoredHistory D) T.transition,
      IsClosedEmbedding L ∧
      (∀ t, T.parameter (L t) = (t : ℂ)) ∧
      (∀ t, T.phase (L t) = H t) ∧
      (∀ t, T.shift (L t) = L (D.B.μ * t)) ∧
      (∀ t : ℝ, ∀ ht : ‖(t : ℂ)‖ < D.r,
        L t = ⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D)
          ⟨(t : ℂ), by simpa using ht⟩⟩⟧) ∧
      ∀ G : ℝ → DirectLimit (BoundaryAnchoredHistory D) T.transition,
        (∀ t, T.phase (G t) = H t) →
        (∀ t, T.shift (G t) = G (D.B.μ * t)) → G = L := by
  first
    | (revert cfg D T H hH hrel hlocal; exact @_root_.P2M_Sol_3c06724624ae4831909c034d448fd6f9.solution)
    | (revert cfg D T H hH hrel hlocal; exact no_implicit_lambda% _root_.P2M_Sol_3c06724624ae4831909c034d448fd6f9.solution)
    | (revert cfg D T H hH hrel hlocal; exact _root_.P2M_Sol_3c06724624ae4831909c034d448fd6f9.solution)
    | (apply _root_.P2M_Sol_3c06724624ae4831909c034d448fd6f9.solution <;> assumption)
    | exact _root_.P2M_Sol_3c06724624ae4831909c034d448fd6f9.solution
    | (intros; apply _root_.P2M_Sol_3c06724624ae4831909c034d448fd6f9.solution <;> assumption)
