import Submission.P2M.Sol_8962b95d5d134b7d80c0508f70b3115e
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnalyticChart_regular {C : Set Plane} (D : BoundaryAnalyticChart C) :
    ∃ e : OpenPartialHomeomorph ℝ C,
      e.source = D.source ∧ e.target = D.target ∧
      (∀ t : ℝ, (e t).1 = D.parametrization t) ∧
      (∀ q : C, e.symm q = D.coordinate q.1) ∧
      Set.InjOn D.parametrization D.source ∧
      (∀ t ∈ D.source, fderiv ℝ D.parametrization t ≠ 0) ∧
      ∀ (B : BoundaryAnalyticChart C) (t : ℝ), t ∈ D.source →
        (⟨D.parametrization t, D.parametrization_mem t⟩ : C) ∈ B.target →
        AnalyticAt ℝ (B.coordinate ∘ D.parametrization) t := by
  first
    | (revert C D; exact @_root_.P2M_Sol_8962b95d5d134b7d80c0508f70b3115e.solution)
    | (revert C D; exact no_implicit_lambda% _root_.P2M_Sol_8962b95d5d134b7d80c0508f70b3115e.solution)
    | (revert C D; exact _root_.P2M_Sol_8962b95d5d134b7d80c0508f70b3115e.solution)
    | (apply _root_.P2M_Sol_8962b95d5d134b7d80c0508f70b3115e.solution <;> assumption)
    | exact _root_.P2M_Sol_8962b95d5d134b7d80c0508f70b3115e.solution
    | (intros; apply _root_.P2M_Sol_8962b95d5d134b7d80c0508f70b3115e.solution <;> assumption)
