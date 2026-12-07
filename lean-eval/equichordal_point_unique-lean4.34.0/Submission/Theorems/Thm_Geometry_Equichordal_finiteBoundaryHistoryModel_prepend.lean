import Submission.P2M.Sol_86371d52d77d4ca9bd79187daf6d47b7
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels

open Geometry.Equichordal Set Metric Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.finiteBoundaryHistoryModel_prepend (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (M : FiniteBoundaryHistoryModel cfg D n) :
    ∃ N : FiniteBoundaryHistoryModel cfg D (n + 1),
      ∃ q : N.carrier → M.carrier,
        IsProperMap q ∧ Function.Surjective q ∧ IsOpenMap q ∧
        (∀ x : M.carrier, (q ⁻¹' {x}).Finite) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧
        (∀ x, anchoredHistoryDrop n (N.history x) = M.history (q x)) ∧
        ∀ i x, N.vector i.succ x = M.vector i (q x) := by
  first
    | (revert cfg D n M; exact @_root_.P2M_Sol_86371d52d77d4ca9bd79187daf6d47b7.solution)
    | (revert cfg D n M; exact no_implicit_lambda% _root_.P2M_Sol_86371d52d77d4ca9bd79187daf6d47b7.solution)
    | (revert cfg D n M; exact _root_.P2M_Sol_86371d52d77d4ca9bd79187daf6d47b7.solution)
    | (apply _root_.P2M_Sol_86371d52d77d4ca9bd79187daf6d47b7.solution <;> assumption)
    | exact _root_.P2M_Sol_86371d52d77d4ca9bd79187daf6d47b7.solution
    | (intros; apply _root_.P2M_Sol_86371d52d77d4ca9bd79187daf6d47b7.solution <;> assumption)
