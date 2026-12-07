import Submission.P2M.Sol_3c5cb4084f0b496d8692df9dd0ee6c90
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.mem_of_tendsto_iterate_of_fixed_line_fibre (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (p : Plane) (x : ℂ)
    (hpaxis : complexifyPoint p = (x, 0))
    (A : FixedLineFibreData D R x)
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, realifyPoint (A.Γ (t : ℂ)) ∈ C) :
    ∀ᶠ q in 𝓝 p, complexifyPoint q ∈ R.horn →
      Tendsto (fun n : ℕ => (D.T^[n]) (complexifyPoint q)) atTop (𝓝 (x, 0)) →
      q ∈ C := by
  first
    | (revert D R C p x hpaxis A hreal; exact @_root_.P2M_Sol_3c5cb4084f0b496d8692df9dd0ee6c90.solution)
    | (revert D R C p x hpaxis A hreal; exact no_implicit_lambda% _root_.P2M_Sol_3c5cb4084f0b496d8692df9dd0ee6c90.solution)
    | (revert D R C p x hpaxis A hreal; exact _root_.P2M_Sol_3c5cb4084f0b496d8692df9dd0ee6c90.solution)
    | (apply _root_.P2M_Sol_3c5cb4084f0b496d8692df9dd0ee6c90.solution <;> assumption)
    | exact _root_.P2M_Sol_3c5cb4084f0b496d8692df9dd0ee6c90.solution
    | (intros; apply _root_.P2M_Sol_3c5cb4084f0b496d8692df9dd0ee6c90.solution <;> assumption)
