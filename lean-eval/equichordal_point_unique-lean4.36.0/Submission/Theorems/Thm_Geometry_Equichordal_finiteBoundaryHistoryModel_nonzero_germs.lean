import Submission.P2M.Sol_fa0c3e78aaf04a05a1b4c986ee810ef6
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels

open Geometry.Equichordal Set Metric Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.finiteBoundaryHistoryModel_nonzero_germs (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (M : FiniteBoundaryHistoryModel cfg D n) :
    (∀ x : M.carrier, ¬ ∀ᶠ y in 𝓝 x,
      (anchoredHistoryParameter (M.history y)).val =
        (anchoredHistoryParameter (M.history x)).val) ∧
    ∀ i : Fin (n + 1), ∀ x : M.carrier,
      (¬ ∀ᶠ y in 𝓝 x, M.vector i y 2 = 0) ∧
      (¬ ∀ᶠ y in 𝓝 x,
        (M.vector i y 0 - (cfg.b : ℂ) * M.vector i y 2) ^ 2 + M.vector i y 1 ^ 2 = 0) ∧
      (¬ ∀ᶠ y in 𝓝 x,
        (M.vector i y 0 + (cfg.b : ℂ) * M.vector i y 2) ^ 2 + M.vector i y 1 ^ 2 = 0) := by
  first
    | (revert cfg D n M; exact @_root_.P2M_Sol_fa0c3e78aaf04a05a1b4c986ee810ef6.solution)
    | (revert cfg D n M; exact no_implicit_lambda% _root_.P2M_Sol_fa0c3e78aaf04a05a1b4c986ee810ef6.solution)
    | (revert cfg D n M; exact _root_.P2M_Sol_fa0c3e78aaf04a05a1b4c986ee810ef6.solution)
    | (apply _root_.P2M_Sol_fa0c3e78aaf04a05a1b4c986ee810ef6.solution <;> assumption)
    | exact _root_.P2M_Sol_fa0c3e78aaf04a05a1b4c986ee810ef6.solution
    | (intros; apply _root_.P2M_Sol_fa0c3e78aaf04a05a1b4c986ee810ef6.solution <;> assumption)
