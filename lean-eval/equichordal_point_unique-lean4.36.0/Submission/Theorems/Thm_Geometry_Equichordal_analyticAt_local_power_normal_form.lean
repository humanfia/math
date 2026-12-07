import Submission.P2M.Sol_a637e85923f24d5e8616abbbe0b3730d
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.OpenPartialHomeomorph.Basic

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_local_power_normal_form (f : ℂ → ℂ) (a : ℂ)
    (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (V : Set ℂ) (hV : V ∈ 𝓝 a) :
    ∃ n : ℕ, 0 < n ∧
      analyticOrderAt (fun z => f z - f a) a = (n : ℕ∞) ∧
      ∃ e : OpenPartialHomeomorph ℂ ℂ,
        a ∈ e.source ∧ e.source ⊆ V ∧ e a = 0 ∧
        AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
        ∀ z ∈ e.source, f z = f a + e z ^ n := by
  first
    | (revert f a hf hnonconst V hV; exact @_root_.P2M_Sol_a637e85923f24d5e8616abbbe0b3730d.solution)
    | (revert f a hf hnonconst V hV; exact no_implicit_lambda% _root_.P2M_Sol_a637e85923f24d5e8616abbbe0b3730d.solution)
    | (revert f a hf hnonconst V hV; exact _root_.P2M_Sol_a637e85923f24d5e8616abbbe0b3730d.solution)
    | (apply _root_.P2M_Sol_a637e85923f24d5e8616abbbe0b3730d.solution <;> assumption)
    | exact _root_.P2M_Sol_a637e85923f24d5e8616abbbe0b3730d.solution
    | (intros; apply _root_.P2M_Sol_a637e85923f24d5e8616abbbe0b3730d.solution <;> assumption)
