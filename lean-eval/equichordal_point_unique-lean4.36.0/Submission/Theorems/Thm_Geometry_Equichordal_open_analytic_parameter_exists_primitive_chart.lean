import Submission.P2M.Sol_7ff7471849a04883bd08add2776b05b9
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.open_analytic_parameter_exists_primitive_chart {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → M) (k : M → E) (a : ℂ)
    (U : Set ℂ) (hU : IsOpen U) (haU : a ∈ U)
    (hopen : ∀ z ∈ U, Filter.map f (𝓝 z) = 𝓝 (f z))
    (W : Set M) (hW : IsOpen W) (haW : f a ∈ W) (hkinj : InjOn k W)
    (han : AnalyticAt ℂ (k ∘ f) a)
    (hnon : ¬ ∀ᶠ z in 𝓝 a, k (f z) = k (f a)) :
    ∃ A : OpenPartialHomeomorph ℂ M,
      0 ∈ A.source ∧ A 0 = f a ∧ A.target ⊆ W ∧
      AnalyticOnNhd ℂ (k ∘ A) A.source ∧ InjOn (k ∘ A) A.source ∧
      ∃ V : Set ℂ, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ f '' V = A.target ∧
        AnalyticOnNhd ℂ (A.symm ∘ f) V := by
  first
    | (revert M E f k a U hU haU hopen W hW haW hkinj han hnon; exact @_root_.P2M_Sol_7ff7471849a04883bd08add2776b05b9.solution)
    | (revert M E f k a U hU haU hopen W hW haW hkinj han hnon; exact no_implicit_lambda% _root_.P2M_Sol_7ff7471849a04883bd08add2776b05b9.solution)
    | (revert M E f k a U hU haU hopen W hW haW hkinj han hnon; exact _root_.P2M_Sol_7ff7471849a04883bd08add2776b05b9.solution)
    | (apply _root_.P2M_Sol_7ff7471849a04883bd08add2776b05b9.solution <;> assumption)
    | exact _root_.P2M_Sol_7ff7471849a04883bd08add2776b05b9.solution
    | (intros; apply _root_.P2M_Sol_7ff7471849a04883bd08add2776b05b9.solution <;> assumption)
