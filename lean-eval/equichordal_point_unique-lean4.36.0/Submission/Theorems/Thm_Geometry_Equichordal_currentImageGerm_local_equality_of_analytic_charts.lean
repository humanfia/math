import Submission.P2M.Sol_2bff7b8d29a14563bd66c692aaee9123
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

open Geometry.Equichordal Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.currentImageGerm_local_equality_of_analytic_charts {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : X → Y) (hf : Continuous f)
    (s : X → OpenPartialHomeomorph ℂ X) (hs : ∀ x, x ∈ (s x).target)
    (c : Y → OpenPartialHomeomorph Y E) (hc : ∀ y, y ∈ (c y).source)
    (han : ∀ x, AnalyticAt ℂ
      ((c (f x) : Y → E) ∘ f ∘ (s x : ℂ → X)) ((s x).symm x))
    (hnon : ∀ x, ¬ ∀ᶠ z in 𝓝 ((s x).symm x),
      c (f x) (f (s x z)) = c (f x) (f x)) :
    ∀ a b, pointedImageGerm f a = pointedImageGerm f b →
      ∃ U V : Set X, IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ b ∈ V ∧
        ∀ x ∈ U, ∀ y ∈ V, f x = f y →
          pointedImageGerm f x = pointedImageGerm f y := by
  first
    | (revert X Y E f hf s hs c hc han hnon; exact @_root_.P2M_Sol_2bff7b8d29a14563bd66c692aaee9123.solution)
    | (revert X Y E f hf s hs c hc han hnon; exact no_implicit_lambda% _root_.P2M_Sol_2bff7b8d29a14563bd66c692aaee9123.solution)
    | (revert X Y E f hf s hs c hc han hnon; exact _root_.P2M_Sol_2bff7b8d29a14563bd66c692aaee9123.solution)
    | (apply _root_.P2M_Sol_2bff7b8d29a14563bd66c692aaee9123.solution <;> assumption)
    | exact _root_.P2M_Sol_2bff7b8d29a14563bd66c692aaee9123.solution
    | (intros; apply _root_.P2M_Sol_2bff7b8d29a14563bd66c692aaee9123.solution <;> assumption)
