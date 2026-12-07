import Submission.P2M.Sol_e5350d3b09d94a85a3dc653bfbea28f1
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

open Geometry.Equichordal Set Topology Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_regularAffineLocus_phase_charts (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (x : DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hx : x ∈ T.regularAffineLocus) :
    ∃ e : OpenPartialHomeomorph
        (DirectLimit (BoundaryAnchoredHistory D) T.transition) ℂ,
      x ∈ e.source ∧ (e : _ → ℂ) = T.parameter ∧
      e.source ⊆ T.regularAffineLocus ∧ InjOn T.phase e.source ∧
      ∃ P : ℕ → ℂ → ℂ × ℂ,
        (∀ k, AnalyticAt ℂ (P k) (T.parameter x)) ∧
        (∀ k, affineToCP2 (P k (T.parameter x)) = T.phase (T.shift^[k] x)) ∧
        ∀ k, ∀ᶠ z in 𝓝 (T.parameter x),
          affineToCP2 (P k z) = T.phase (T.shift^[k] (e.symm z)) := by
  first
    | (revert cfg D T x hx; exact @_root_.P2M_Sol_e5350d3b09d94a85a3dc653bfbea28f1.solution)
    | (revert cfg D T x hx; exact no_implicit_lambda% _root_.P2M_Sol_e5350d3b09d94a85a3dc653bfbea28f1.solution)
    | (revert cfg D T x hx; exact _root_.P2M_Sol_e5350d3b09d94a85a3dc653bfbea28f1.solution)
    | (apply _root_.P2M_Sol_e5350d3b09d94a85a3dc653bfbea28f1.solution <;> assumption)
    | exact _root_.P2M_Sol_e5350d3b09d94a85a3dc653bfbea28f1.solution
    | (intros; apply _root_.P2M_Sol_e5350d3b09d94a85a3dc653bfbea28f1.solution <;> assumption)
