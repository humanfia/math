import Submission.P2M.Sol_8df09dfe63c346a08a4fd9f3cd4297ad
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_punctured_biholomorphic (f : ℂ → ℂ) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (V : Set ℂ) (hV : V ∈ 𝓝 a) :
    ∃ U : Set ℂ, IsOpen U ∧ a ∈ U ∧ U ⊆ V ∧ AnalyticOnNhd ℂ f U ∧
      ∀ z ∈ U, z ≠ a → deriv f z ≠ 0 ∧
        ∃ e : OpenPartialHomeomorph ℂ ℂ,
          z ∈ e.source ∧ e.source ⊆ U ∧ (e : ℂ → ℂ) = f ∧
          AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target := by
  first
    | (revert f a hf hnonconst V hV; exact @_root_.P2M_Sol_8df09dfe63c346a08a4fd9f3cd4297ad.solution)
    | (revert f a hf hnonconst V hV; exact no_implicit_lambda% _root_.P2M_Sol_8df09dfe63c346a08a4fd9f3cd4297ad.solution)
    | (revert f a hf hnonconst V hV; exact _root_.P2M_Sol_8df09dfe63c346a08a4fd9f3cd4297ad.solution)
    | (apply _root_.P2M_Sol_8df09dfe63c346a08a4fd9f3cd4297ad.solution <;> assumption)
    | exact _root_.P2M_Sol_8df09dfe63c346a08a4fd9f3cd4297ad.solution
    | (intros; apply _root_.P2M_Sol_8df09dfe63c346a08a4fd9f3cd4297ad.solution <;> assumption)
