import Submission.P2M.Sol_070a5c0775c641c1940c5713852369e5
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

open Topology Filter Set Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.real_parameter_map_nhds_eq_of_chart {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph ℝ X) (φ : ℝ → X)
    (hφ : Continuous φ) (hinj : Injective φ) (t : ℝ)
    (ht : φ t ∈ e.target) :
    Filter.map φ (𝓝 t) = 𝓝 (φ t) := by
  first
    | (revert X e φ hφ hinj t ht; exact @_root_.P2M_Sol_070a5c0775c641c1940c5713852369e5.solution)
    | (revert X e φ hφ hinj t ht; exact no_implicit_lambda% _root_.P2M_Sol_070a5c0775c641c1940c5713852369e5.solution)
    | (revert X e φ hφ hinj t ht; exact _root_.P2M_Sol_070a5c0775c641c1940c5713852369e5.solution)
    | (apply _root_.P2M_Sol_070a5c0775c641c1940c5713852369e5.solution <;> assumption)
    | exact _root_.P2M_Sol_070a5c0775c641c1940c5713852369e5.solution
    | (intros; apply _root_.P2M_Sol_070a5c0775c641c1940c5713852369e5.solution <;> assumption)
