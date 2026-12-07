import Submission.P2M.Sol_d075c47745b342eaa4802757bbc7b6cc
import Submission.Definitions.Def_Geometry_Equichordal_CircleArcCharts
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig

open Geometry.Equichordal LeanEval.Geometry.Equichordal Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.convex_frontier_arc_charts (K : Set Plane) (hK : IsCompact K) (hconv : Convex ℝ K)
    (a : ℝ) (ha : axisPoint a ∈ interior K) (p q : frontier K)
    (hp : p.1 0 < a) (hq : a < q.1 0)
    (haxis : ∀ x : frontier K, x.1 1 = 0 ↔ x = p ∨ x = q) :
    ∃ A : CircleArcCharts p q, ∀ ε (x : frontier K),
      x ∈ A.arc ε ↔ if ε then x.1 1 < 0 else 0 < x.1 1 := by
  first
    | (revert K hK hconv a ha p q hp hq haxis; exact @_root_.P2M_Sol_d075c47745b342eaa4802757bbc7b6cc.solution)
    | (revert K hK hconv a ha p q hp hq haxis; exact no_implicit_lambda% _root_.P2M_Sol_d075c47745b342eaa4802757bbc7b6cc.solution)
    | (revert K hK hconv a ha p q hp hq haxis; exact _root_.P2M_Sol_d075c47745b342eaa4802757bbc7b6cc.solution)
    | (apply _root_.P2M_Sol_d075c47745b342eaa4802757bbc7b6cc.solution <;> assumption)
    | exact _root_.P2M_Sol_d075c47745b342eaa4802757bbc7b6cc.solution
    | (intros; apply _root_.P2M_Sol_d075c47745b342eaa4802757bbc7b6cc.solution <;> assumption)
