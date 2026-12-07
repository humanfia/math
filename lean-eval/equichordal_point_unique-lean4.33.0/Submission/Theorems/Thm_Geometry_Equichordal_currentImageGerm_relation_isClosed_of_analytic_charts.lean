import Submission.P2M.Sol_7ee05deffbed46faac8d6f755701b852
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.currentImageGerm_relation_isClosed_of_analytic_charts {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : X → Y) (hf : Continuous f)
    (s : X → OpenPartialHomeomorph ℂ X) (hs : ∀ x, x ∈ (s x).target)
    (c : Y → OpenPartialHomeomorph Y E) (hc : ∀ y, y ∈ (c y).source)
    (han : ∀ x, AnalyticAt ℂ
      ((c (f x) : Y → E) ∘ f ∘ (s x : ℂ → X)) ((s x).symm x))
    (hnon : ∀ x, ¬ ∀ᶠ z in 𝓝 ((s x).symm x),
      c (f x) (f (s x z)) = c (f x) (f x)) :
    IsClosed {p : X × X | f p.1 = f p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map f (𝓝 p.2)} := by
  first
    | (revert X Y E f hf s hs c hc han hnon; exact @_root_.P2M_Sol_7ee05deffbed46faac8d6f755701b852.solution)
    | (revert X Y E f hf s hs c hc han hnon; exact no_implicit_lambda% _root_.P2M_Sol_7ee05deffbed46faac8d6f755701b852.solution)
    | (revert X Y E f hf s hs c hc han hnon; exact _root_.P2M_Sol_7ee05deffbed46faac8d6f755701b852.solution)
    | (apply _root_.P2M_Sol_7ee05deffbed46faac8d6f755701b852.solution <;> assumption)
    | exact _root_.P2M_Sol_7ee05deffbed46faac8d6f755701b852.solution
    | (intros; apply _root_.P2M_Sol_7ee05deffbed46faac8d6f755701b852.solution <;> assumption)
