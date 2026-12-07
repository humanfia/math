import Submission.P2M.Sol_c272e55e09c34a4a86b57ea83f22741f
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.OpenPartialHomeomorph.Basic

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Topology Filter Metric Set


set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.strongBoundaryGerm_eventually_mem_fibre
    (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (p : Plane) (x : ℂ)
    (h : StrongBoundaryGermAt D R C p x) :
    ∀ᶠ q in nhdsWithin p C,
      complexifyPoint q ∈ {z | z ∈ R.horn ∧ R.π z = (x, 0)} := by
  first
    | (revert D R C p x h; exact @_root_.P2M_Sol_c272e55e09c34a4a86b57ea83f22741f.solution)
    | (revert D R C p x h; exact no_implicit_lambda% _root_.P2M_Sol_c272e55e09c34a4a86b57ea83f22741f.solution)
    | (revert D R C p x h; exact _root_.P2M_Sol_c272e55e09c34a4a86b57ea83f22741f.solution)
    | (apply _root_.P2M_Sol_c272e55e09c34a4a86b57ea83f22741f.solution <;> assumption)
    | exact _root_.P2M_Sol_c272e55e09c34a4a86b57ea83f22741f.solution
    | (intros; apply _root_.P2M_Sol_c272e55e09c34a4a86b57ea83f22741f.solution <;> assumption)
