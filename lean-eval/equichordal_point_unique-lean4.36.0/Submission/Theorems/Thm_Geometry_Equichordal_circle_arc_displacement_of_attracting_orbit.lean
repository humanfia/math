import Submission.P2M.Sol_d4a77e42fd554356bcecfa716e49f00c
import Submission.Definitions.Def_Geometry_Equichordal_CircleArcCharts

open Geometry.Equichordal Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.circle_arc_displacement_of_attracting_orbit {C : Type} [TopologicalSpace C] [T2Space C]
    {p q : C} (A : CircleArcCharts p q) (T : C ≃ₜ C)
    (hfix : ∀ x, T x = x ↔ x = p ∨ x = q)
    (hinv : ∀ ε, MapsTo T (A.arc ε) (A.arc ε)) (ε : Bool)
    (horbit : ∃ x ∈ A.arc ε,
      Tendsto (fun n : ℕ ↦ (T^[n]) x) atTop (𝓝 p)) :
    ∀ (x : C) (hx : x ∈ A.arc ε),
      ((A.arcEquiv ε).symm ⟨T x, hinv ε hx⟩).1 <
        ((A.arcEquiv ε).symm ⟨x, hx⟩).1 := by
  first
    | (revert C p q A T hfix hinv ε horbit; exact @_root_.P2M_Sol_d4a77e42fd554356bcecfa716e49f00c.solution)
    | (revert C p q A T hfix hinv ε horbit; exact no_implicit_lambda% _root_.P2M_Sol_d4a77e42fd554356bcecfa716e49f00c.solution)
    | (revert C p q A T hfix hinv ε horbit; exact _root_.P2M_Sol_d4a77e42fd554356bcecfa716e49f00c.solution)
    | (apply _root_.P2M_Sol_d4a77e42fd554356bcecfa716e49f00c.solution <;> assumption)
    | exact _root_.P2M_Sol_d4a77e42fd554356bcecfa716e49f00c.solution
    | (intros; apply _root_.P2M_Sol_d4a77e42fd554356bcecfa716e49f00c.solution <;> assumption)
