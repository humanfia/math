import Submission.P2M.Sol_e45cc0a98cb64c7db4531b163c543244
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_chart_of_open_analytic_parameter {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : OpenPartialHomeomorph ℂ M) (f : ℂ → M) (g : M → E) (a : ℂ)
    (ha : f a ∈ A.target)
    (hopen : Filter.map f (𝓝 a) = 𝓝 (f a))
    (hparam : AnalyticAt ℂ (A.symm ∘ f) a)
    (hcomp : AnalyticAt ℂ (g ∘ f) a) :
    AnalyticAt ℂ (g ∘ A) (A.symm (f a)) := by
  first
    | (revert M E A f g a ha hopen hparam hcomp; exact @_root_.P2M_Sol_e45cc0a98cb64c7db4531b163c543244.solution)
    | (revert M E A f g a ha hopen hparam hcomp; exact no_implicit_lambda% _root_.P2M_Sol_e45cc0a98cb64c7db4531b163c543244.solution)
    | (revert M E A f g a ha hopen hparam hcomp; exact _root_.P2M_Sol_e45cc0a98cb64c7db4531b163c543244.solution)
    | (apply _root_.P2M_Sol_e45cc0a98cb64c7db4531b163c543244.solution <;> assumption)
    | exact _root_.P2M_Sol_e45cc0a98cb64c7db4531b163c543244.solution
    | (intros; apply _root_.P2M_Sol_e45cc0a98cb64c7db4531b163c543244.solution <;> assumption)
