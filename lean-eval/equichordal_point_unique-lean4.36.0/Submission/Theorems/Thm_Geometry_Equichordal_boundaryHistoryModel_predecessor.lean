import Submission.P2M.Sol_c90cedaab2b849609e8ed7a1a2804fc1
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryHistoryModel

open Geometry.Equichordal Set Filter Topology Metric Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryHistoryModel_predecessor (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (A : BoundaryHistoryModel cfg D n) :
    ∃ B : BoundaryHistoryModel cfg D (n + 1), ∃ r : B.Carrier → A.Carrier,
      IsProperMap r ∧ Surjective r ∧ IsOpenMap r ∧
      (∀ a, (r ⁻¹' {a}).Finite) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧
      (∀ x, B.parameter x = A.parameter (r x)) ∧
      (∀ x, anchoredHistoryDrop n (B.history x) = A.history (r x)) ∧
      (∀ i x, B.homogeneous i.succ x = A.homogeneous i (r x)) ∧
      ∀ (a : A.Carrier) (p : CP2),
        (∃ v : ℂ × ℂ, anchoredHistoryPhase (A.history a) 0 = affineToCP2 v ∧
          affineDiscriminant (-(cfg.b : ℂ)) v ≠ 0) →
        CartesianProjectiveRelation (cfg.b : ℂ) p (anchoredHistoryPhase (A.history a) 0) →
        ∃ x, r x = a ∧ anchoredHistoryPhase (B.history x) 0 = p := by
  first
    | (revert cfg D n A; exact @_root_.P2M_Sol_c90cedaab2b849609e8ed7a1a2804fc1.solution)
    | (revert cfg D n A; exact no_implicit_lambda% _root_.P2M_Sol_c90cedaab2b849609e8ed7a1a2804fc1.solution)
    | (revert cfg D n A; exact _root_.P2M_Sol_c90cedaab2b849609e8ed7a1a2804fc1.solution)
    | (apply _root_.P2M_Sol_c90cedaab2b849609e8ed7a1a2804fc1.solution <;> assumption)
    | exact _root_.P2M_Sol_c90cedaab2b849609e8ed7a1a2804fc1.solution
    | (intros; apply _root_.P2M_Sol_c90cedaab2b849609e8ed7a1a2804fc1.solution <;> assumption)
