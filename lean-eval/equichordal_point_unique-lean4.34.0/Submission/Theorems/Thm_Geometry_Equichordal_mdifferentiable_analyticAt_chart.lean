import Submission.P2M.Sol_ef95370aa3764a50aba3d98f5a928bc6
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Filter Set
open scoped Topology Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.mdifferentiable_analyticAt_chart {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) (x : M) :
    AnalyticAt ℂ
      (fun z => (chartAt ℂ (f x)) (f ((chartAt ℂ x).symm z)))
      ((chartAt ℂ x) x) := by
  first
    | (revert M N f hf x; exact @_root_.P2M_Sol_ef95370aa3764a50aba3d98f5a928bc6.solution)
    | (revert M N f hf x; exact no_implicit_lambda% _root_.P2M_Sol_ef95370aa3764a50aba3d98f5a928bc6.solution)
    | (revert M N f hf x; exact _root_.P2M_Sol_ef95370aa3764a50aba3d98f5a928bc6.solution)
    | (apply _root_.P2M_Sol_ef95370aa3764a50aba3d98f5a928bc6.solution <;> assumption)
    | exact _root_.P2M_Sol_ef95370aa3764a50aba3d98f5a928bc6.solution
    | (intros; apply _root_.P2M_Sol_ef95370aa3764a50aba3d98f5a928bc6.solution <;> assumption)
