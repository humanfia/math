import Submission.P2M.Sol_3a03515e588b48859bc68bbb61aa8cfd
import Submission.Definitions.Def_Geometry_Equichordal_CircleArcCharts

open Geometry.Equichordal Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.circle_two_fixed_dynamics_of_attracting_orbits {C : Type} [TopologicalSpace C] [T2Space C]
    {p q : C} (A : CircleArcCharts p q) (T : C ≃ₜ C)
    (hfix : ∀ x, T x = x ↔ x = p ∨ x = q)
    (hinv : ∀ ε, MapsTo T (A.arc ε) (A.arc ε))
    (horbit : ∀ ε, ∃ x ∈ A.arc ε,
      Tendsto (fun n : ℕ ↦ (T^[n]) x) atTop (𝓝 p)) :
    (∀ x, x ≠ q → Tendsto (fun n : ℕ ↦ (T^[n]) x) atTop (𝓝 p)) ∧
    (∀ x, x ≠ p → Tendsto (fun n : ℕ ↦ (T.symm^[n]) x) atTop (𝓝 q)) := by
  first
    | (revert C p q A T hfix hinv horbit; exact @_root_.P2M_Sol_3a03515e588b48859bc68bbb61aa8cfd.solution)
    | (revert C p q A T hfix hinv horbit; exact no_implicit_lambda% _root_.P2M_Sol_3a03515e588b48859bc68bbb61aa8cfd.solution)
    | (revert C p q A T hfix hinv horbit; exact _root_.P2M_Sol_3a03515e588b48859bc68bbb61aa8cfd.solution)
    | (apply _root_.P2M_Sol_3a03515e588b48859bc68bbb61aa8cfd.solution <;> assumption)
    | exact _root_.P2M_Sol_3a03515e588b48859bc68bbb61aa8cfd.solution
    | (intros; apply _root_.P2M_Sol_3a03515e588b48859bc68bbb61aa8cfd.solution <;> assumption)
